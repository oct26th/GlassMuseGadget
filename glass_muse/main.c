/*
 * glass_muse: Standalone BLE Peripheral + Muse Link Setup v5 (xplat/mg_link_setup)
 * for Google Glass Explorer Edition (OMAP4430 + Broadcom BCM4330, /dev/ttyO1).
 *
 * Uses BTstack (posix-h4 + GATT server + SM) directly over /dev/ttyO1,
 * completely bypassing Android 4.4.4's bluedroid limitations — no kernel flash needed.
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/input.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "btstack.h"
#include "btstack_chipset_bcm.h"
#include "btstack_run_loop_posix.h"
#include "btstack_uart.h"
#include "hci_transport_h4.h"
#include "hci_dump.h"
#include "hci_dump_posix_stdout.h"

#include "glass_audio.h"
#include "glass_muse_gatt.h"
#include "glass_video.h"
#include "hud_fb.h"
#include "mg_device_session.h"
#include "mg_link_setup.h"
#include "mg_token_proof.h"
#include "mgc_wire.h"

#define GLASS_UART_DEV     "/dev/ttyO1"
#define GLASS_RFKILL_PATH  "/sys/class/rfkill/rfkill0/state"
#define GLASS_BATT_PATH    "/sys/class/power_supply/bq27520-0/capacity"
#define GLASS_BDADDR_PATH  "/data/misc/bluedroid/bdaddr"
#define GLASS_BTN_PATH     "/dev/input/event5"
#define GLASS_CREDS_PATH   "/data/local/tmp/glass_muse_creds.bin"
#define GLASS_FW_HCD_PATH  "/system/vendor/firmware/bcm4330.hcd"

/* ---- Globals ------------------------------------------------------------ */

static volatile sig_atomic_t g_stop = 0;
static hci_transport_config_uart_t g_uart_cfg;
static btstack_packet_callback_registration_t g_hci_cb;
static btstack_timer_source_t g_poll_timer;

static hci_con_handle_t g_con_handle = HCI_CON_HANDLE_INVALID;
static uint16_t g_setup_tx_cccd = 0;
static uint16_t g_batt_cccd = 0;
static uint16_t g_mg_ctrl_cccd = 0;
static uint16_t g_mg_data_cccd = 0;
static uint16_t g_nus_tx_cccd = 0;
static uint16_t g_att_mtu = 23;
static uint8_t g_proof_k[32];
static bool g_has_proof_k = false;
static char g_access_tok[1025] = { 0 };
static uint16_t g_access_len = 0;
static char g_refresh_tok[1025] = { 0 };
static uint16_t g_refresh_len = 0;
static uint8_t g_ds_borrow_buf[2304];
static bool g_ds_borrowed = false;
static bool g_send_mg_status = false;
static uint8_t g_mg_status_step = 0;
static bool g_hud_enabled = true;
static bool g_ptt_enabled = true;
static uint8_t g_speaker_volume = 80; /* mg_setting_parameter_speaker_volume, percent */
static uint32_t g_last_batt_ms = 0;
static uint32_t g_last_buf_upd_ms = 0;
static uint32_t g_state_since_ms = 0;
static uint32_t g_last_btn_down_ms = 0;
static bool g_tx_can_send_requested = false;
static enum glass_hud_state g_current_hud_state = HUD_STATE_ADVERTISING;
static char g_current_sub[64] = "MuseGadget-XXXXXX";
static int g_udp_fd = -1;
static struct sockaddr_in g_udp_addr;
static uint32_t g_last_udp_ms = 0;

static uint32_t now_ms(void);
static uint8_t read_glass_battery(void);

static void udp_send_state(void) {
    if (g_udp_fd < 0) {
        g_udp_fd = socket(AF_INET, SOCK_DGRAM, 0);
        memset(&g_udp_addr, 0, sizeof(g_udp_addr));
        g_udp_addr.sin_family = AF_INET;
        g_udp_addr.sin_port = htons(49999);
        g_udp_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    }
    if (g_udp_fd >= 0) {
        char msg[160];
        int n = snprintf(msg, sizeof(msg), "%d|%u|%s",
                         (int)g_current_hud_state, read_glass_battery(), g_current_sub);
        if (n > 0) {
            sendto(g_udp_fd, msg, (size_t)n, 0,
                   (struct sockaddr *)&g_udp_addr, sizeof(g_udp_addr));
        }
    }
}

static void set_hud_state(enum glass_hud_state st, const char *sub) {
    g_current_hud_state = st;
    g_state_since_ms = now_ms();
    if (sub) {
        strncpy(g_current_sub, sub, sizeof(g_current_sub) - 1);
        g_current_sub[sizeof(g_current_sub) - 1] = '\0';
    }
    glass_hud_set_state(st, sub);
    udp_send_state();
}

static uint8_t g_bdaddr[6] = { 0xf8, 0x8f, 0xca, 0x26, 0x76, 0xba };
static char g_sdk_token[256] = { 0 };
static int g_btn_fd = -1;
static int g_btn_pressed = 0;
static bool g_is_set_up = false;
static bool g_adv_active = false;
static uint32_t g_prompt_shown = 0;
static uint32_t g_up_sample = 0;

static mgls_t g_setup;
static mgtp_t g_proof;
static mgds_t g_session;
static mgds_data_t g_ds_data;
static uint8_t g_ds_rx_buf[4096];
static mgls_workspace_t g_ws;
static bool g_ws_lent = false;

/* ---- Automatic Muse Avatar Sync (MGDS_DATA=1, /api/gadget/identity) ----- */
#define AVATAR_STREAM_ID      10
#define AVATAR_STREAM_IMG     11
#define AVATAR_STREAM_IDLE    12
#define AVATAR_STREAM_WORK    13
#define AVATAR_OUT_PATH       "/sdcard/muse_avatar.jpg"
#define AVATAR_IDLE_MP4_PATH  "/sdcard/muse_idle.mp4"
#define AVATAR_WORK_MP4_PATH  "/sdcard/muse_working.mp4"

static uint8_t g_av_req_buf[1024];
static char g_av_ident_buf[8192];
static size_t g_av_ident_len = 0;
static char g_av_img_url[512];
static char g_av_last_url[512];
static uint8_t g_av_img_buf[2 * 1024 * 1024]; /* 2 MB for MP4 video clips */
static size_t g_av_img_len = 0;
static uint32_t g_av_img_status = 0;
static bool g_av_pending_img = false;
static bool g_av_synced_once = false;
static bool g_av_tx_inflight = false;
static bool g_av_requested_open = false;
static bool g_av_need_ident = false;
static int g_av_stage = 0; /* 0=jpg, 1=idle.mp4, 2=working.mp4, 3=done */

static const char *avatar_stage_path(int stage) {
    if (stage == 0) return AVATAR_OUT_PATH;
    if (stage == 1) return AVATAR_IDLE_MP4_PATH;
    return AVATAR_WORK_MP4_PATH;
}

static const char *avatar_stage_url(int stage) {
    if (stage == 0) return g_av_img_url;
    if (stage == 1) return "/api/gadget/identity/avatar?variant=idle&media=video&appearance=dark";
    return "/api/gadget/identity/avatar?variant=working&media=video&appearance=dark";
}

static int64_t avatar_stage_stream(int stage) {
    if (stage == 0) return AVATAR_STREAM_IMG;
    if (stage == 1) return AVATAR_STREAM_IDLE;
    return AVATAR_STREAM_WORK;
}

static void udp_send_reload(void) {
    if (g_udp_fd < 0) {
        g_udp_fd = socket(AF_INET, SOCK_DGRAM, 0);
        memset(&g_udp_addr, 0, sizeof(g_udp_addr));
        g_udp_addr.sin_family = AF_INET;
        g_udp_addr.sin_port = htons(49999);
        g_udp_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    }
    if (g_udp_fd >= 0) {
        sendto(g_udp_fd, "RELOAD", 6, 0,
               (struct sockaddr *)&g_udp_addr, sizeof(g_udp_addr));
    }
}

static void save_avatar_file_to(const char *path, const uint8_t *data, size_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        perror("[-] avatar open failed");
        return;
    }
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, data + off, len - off);
        if (n <= 0) {
            close(fd);
            return;
        }
        off += (size_t)n;
    }
    fsync(fd);
    close(fd);
    printf("[+] Avatar Sync: saved %zu bytes to %s -> sending RELOAD!\n", len, path);
    udp_send_reload();
}

static bool json_extract_avatar_url(const char *json, size_t len, char *out, size_t cap) {
    /* Prefer "dark" URL (matches Glass black OLED background), fallback to "light" */
    const char *keys[2] = { "\"dark\":\"", "\"light\":\"" };
    for (int k = 0; k < 2; k++) {
        const char *p = strstr(json, keys[k]);
        if (!p || (size_t)(p - json) >= len) continue;
        p += strlen(keys[k]);
        const char *end = strchr(p, '"');
        if (!end) continue;
        size_t ulen = (size_t)(end - p);
        if (ulen > 28 && strncmp(p, "/api/gadget/identity/avatar?", 28) == 0 && ulen + 32 < cap) {
            memcpy(out, p, ulen);
            out[ulen] = '\0';
            /* Request JPEG rendition so Android 4.4 BitmapFactory decodes natively */
            if (strstr(json, "jpeg") != NULL && strstr(out, "format=") == NULL) {
                strncat(out, "&size=512&format=jpeg", cap - strlen(out) - 1);
            }
            return true;
        }
    }
    return false;
}

static void avatar_send_request(int64_t stream_id, const char *path) {
    if (g_av_tx_inflight) return;
    size_t n = mgc_wire_request(g_av_req_buf, sizeof(g_av_req_buf),
                                MGC_SERVICE_GADGET, stream_id,
                                "GET", path, NULL, 0, NULL, 0, true);
    if (n > 0 && mgds_can_send(&g_session, (uint32_t)n)) {
        if (mgds_send(&g_session, g_av_req_buf, (uint32_t)n) == MGDS_OK) {
            g_av_tx_inflight = true;
            printf("[+] Avatar Sync: sent GET %s (stream=%lld, %zu B)\n",
                   path, (long long)stream_id, n);
        }
    }
}

static void mgds_cb_data_state(void *ctx, uint8_t state, uint16_t epoch) {
    (void)ctx;
    printf("[+] mgds data_state=%u epoch=%u\n", state, epoch);
    if (state == 2 /* mg_session_state_open */ && !g_av_synced_once) {
        g_av_ident_len = 0;
        g_av_pending_img = false;
        g_av_need_ident = true;
    } else if (state == 0 /* closed */) {
        /* Avoid hammering open_request(1) if the phone refuses to open VM data */
        mgds_ask_quiet(&g_session, true);
    }
}

static void mgds_cb_data_sent(void *ctx, bool ok) {
    (void)ctx;
    g_av_tx_inflight = false;
    printf("[*] mgds data_sent ok=%d\n", ok ? 1 : 0);
    if (ok && g_av_pending_img) {
        g_av_pending_img = false;
        g_av_img_len = 0;
        g_av_img_status = 0;
        avatar_send_request(avatar_stage_stream(g_av_stage), avatar_stage_url(g_av_stage));
    }
}

static void mgds_cb_data_message(void *ctx, const uint8_t *msg, uint32_t len) {
    (void)ctx;
    mgc_frame_t f;
    if (mgc_wire_parse(msg, len, &f) != 0) return;

    if (f.stream == AVATAR_STREAM_ID) {
        if (f.data && f.len > 0 && g_av_ident_len + f.len < sizeof(g_av_ident_buf)) {
            memcpy(g_av_ident_buf + g_av_ident_len, f.data, f.len);
            g_av_ident_len += f.len;
            g_av_ident_buf[g_av_ident_len] = '\0';
        }
        if (f.end) {
            printf("[+] Avatar Sync: identity response (%zu B): %.1800s\n", g_av_ident_len, g_av_ident_buf);
            if (json_extract_avatar_url(g_av_ident_buf, g_av_ident_len,
                                        g_av_img_url, sizeof(g_av_img_url))) {
                printf("[+] Avatar Sync: found URL %s\n", g_av_img_url);
                if (strcmp(g_av_img_url, g_av_last_url) != 0) {
                    if (!g_av_tx_inflight) {
                        g_av_img_len = 0;
                        g_av_img_status = 0;
                        avatar_send_request(AVATAR_STREAM_IMG, g_av_img_url);
                    } else {
                        g_av_pending_img = true;
                    }
                }
            } else {
                printf("[*] Avatar Sync: no avatar URL found in identity JSON\n");
            }
        }
    } else if (f.stream == AVATAR_STREAM_IMG || f.stream == AVATAR_STREAM_IDLE || f.stream == AVATAR_STREAM_WORK) {
        if (f.kind == MGC_FRAME_RESPONSE) g_av_img_status = f.status;
        if (f.data && f.len > 0 && g_av_img_len + f.len <= sizeof(g_av_img_buf)) {
            memcpy(g_av_img_buf + g_av_img_len, f.data, f.len);
            g_av_img_len += f.len;
        }
        if (f.end) {
            int stage = (f.stream == AVATAR_STREAM_IMG) ? 0 : (f.stream == AVATAR_STREAM_IDLE ? 1 : 2);
            printf("[+] Avatar Sync: stage %d done status=%u bytes=%zu\n",
                   stage, g_av_img_status, g_av_img_len);
            if ((g_av_img_status == 200 || g_av_img_status == 0) && g_av_img_len > 256) {
                save_avatar_file_to(avatar_stage_path(stage), g_av_img_buf, g_av_img_len);
            }
            if (stage < 2 && strstr(g_av_ident_buf, "video_variants") != NULL) {
                g_av_stage = stage + 1;
                g_av_img_len = 0;
                g_av_img_status = 0;
                avatar_send_request(avatar_stage_stream(g_av_stage), avatar_stage_url(g_av_stage));
            } else {
                strncpy(g_av_last_url, g_av_img_url, sizeof(g_av_last_url) - 1);
                g_av_synced_once = true;
            }
        }
    }
}

static uint8_t g_adv_data[31];
static uint8_t g_adv_len = 0;
static uint8_t g_scan_rsp[31];
static uint8_t g_scan_rsp_len = 0;

/* ---- Helpers ------------------------------------------------------------ */

static uint32_t now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint32_t)(ts.tv_sec * 1000ULL + ts.tv_nsec / 1000000ULL);
}

static uint8_t read_glass_battery(void) {
    int fd = open(GLASS_BATT_PATH, O_RDONLY);
    if (fd < 0) return 100;
    char buf[16] = { 0 };
    ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n <= 0) return 100;
    int val = atoi(buf);
    if (val < 0) val = 0;
    if (val > 100) val = 100;
    return (uint8_t)val;
}

static void load_glass_bdaddr(void) {
    FILE *fp = fopen(GLASS_BDADDR_PATH, "r");
    if (!fp) return;
    unsigned int b[6];
    if (fscanf(fp, "%02x:%02x:%02x:%02x:%02x:%02x",
               &b[0], &b[1], &b[2], &b[3], &b[4], &b[5]) == 6) {
        for (int i = 0; i < 6; i++) g_bdaddr[i] = (uint8_t)b[i];
    }
    fclose(fp);
    snprintf(g_current_sub, sizeof(g_current_sub), "MuseGadget-%02X%02X%02X",
             g_bdaddr[3], g_bdaddr[4], g_bdaddr[5]);
}

static void rfkill_cycle(void) {
    int fd = open(GLASS_RFKILL_PATH, O_WRONLY);
    if (fd < 0) {
        perror("[!] rfkill open");
        return;
    }
    if (write(fd, "0", 1) < 0) perror("[!] rfkill 0");
    close(fd);
    usleep(250000);
    fd = open(GLASS_RFKILL_PATH, O_WRONLY);
    if (fd >= 0) {
        if (write(fd, "1", 1) < 0) perror("[!] rfkill 1");
        close(fd);
    }
    usleep(500000);
}

static bool creds_exist(void) {
    struct stat st;
    return (stat(GLASS_CREDS_PATH, &st) == 0 && st.st_size > 0);
}

static void load_creds_k(void) {
    g_has_proof_k = false;
    FILE *fp = fopen(GLASS_CREDS_PATH, "r");
    if (!fp) return;
    char line[2560];
    char access[1025] = { 0 };
    size_t access_len = 0;
    unsigned int flags = 0;
    while (fgets(line, sizeof(line), fp)) {
        if (strncmp(line, "flags=", 6) == 0) {
            sscanf(line + 6, "0x%x", &flags);
        } else if (strncmp(line, "proof_k=", 8) == 0 && strlen(line + 8) >= 64) {
            for (int i = 0; i < 32; i++) {
                unsigned int byte = 0;
                if (sscanf(line + 8 + i * 2, "%02x", &byte) == 1) {
                    g_proof_k[i] = (uint8_t)byte;
                }
            }
            g_has_proof_k = true;
        } else if (strncmp(line, "access_token=", 13) == 0) {
            char *p = line + 13;
            size_t len = strlen(p);
            while (len > 0 && (p[len - 1] == '\n' || p[len - 1] == '\r')) len--;
            if (len < sizeof(access)) {
                memcpy(access, p, len);
                access[len] = '\0';
                access_len = len;
                memcpy(g_access_tok, p, len);
                g_access_tok[len] = '\0';
                g_access_len = (uint16_t)len;
            }
        } else if (strncmp(line, "refresh_token=", 14) == 0) {
            char *p = line + 14;
            size_t len = strlen(p);
            while (len > 0 && (p[len - 1] == '\n' || p[len - 1] == '\r')) len--;
            if (len < sizeof(g_refresh_tok)) {
                memcpy(g_refresh_tok, p, len);
                g_refresh_tok[len] = '\0';
                g_refresh_len = (uint16_t)len;
            }
        }
    }
    fclose(fp);
    if (!g_has_proof_k && access_len > 0) {
        char node_id[32];
        snprintf(node_id, sizeof(node_id), "gadget-%02x%02x%02x",
                 g_bdaddr[3], g_bdaddr[4], g_bdaddr[5]);
        /* Derive fallback K using bd_addr hex if stored without proof_k */
        if (mgtp_derive_key(access, access_len, node_id, strlen(node_id), g_proof_k) == 0) {
            printf("[*] Derived fallback proof_k from access_token (re-pair if mismatch)\n");
        }
    }
}

static void build_adv_payloads(bool set_up) {
    g_adv_len = (uint8_t)mgls_adv_build(g_adv_data, sizeof(g_adv_data), set_up);

    char name[32];
    snprintf(name, sizeof(name), "MuseGadget-%02X%02X%02X",
             g_bdaddr[3], g_bdaddr[4], g_bdaddr[5]);
    size_t nlen = strlen(name);
    if (nlen > 29) nlen = 29;
    g_scan_rsp[0] = (uint8_t)(nlen + 1);
    g_scan_rsp[1] = 0x09; /* Complete Local Name */
    memcpy(g_scan_rsp + 2, name, nlen);
    g_scan_rsp_len = (uint8_t)(nlen + 2);

    printf("[*] ADV name: %s (set_up=%d, adv_len=%u, sr_len=%u)\n",
           name, set_up ? 1 : 0, g_adv_len, g_scan_rsp_len);
}

static void update_advertising(void) {
    build_adv_payloads(g_is_set_up);
    uint16_t adv_int_min = 0x00A0; /* 100ms */
    uint16_t adv_int_max = 0x00F0; /* 150ms */
    bd_addr_t null_addr;
    memset(null_addr, 0, sizeof(null_addr));
    gap_advertisements_set_params(adv_int_min, adv_int_max, 0, 0, null_addr, 0x07, 0x00);
    gap_advertisements_set_data(g_adv_len, g_adv_data);
    gap_scan_response_set_data(g_scan_rsp_len, g_scan_rsp);
    gap_advertisements_enable(1);
    g_adv_active = true;
}

static void on_signal(int sig) {
    (void)sig;
    g_stop = 1;
}

/* ---- mgls_config_t Callbacks -------------------------------------------- */

static void *cb_borrow(void *ctx, size_t size) {
    (void)ctx;
    if (g_ws_lent || size > sizeof(g_ws)) return NULL;
    g_ws_lent = true;
    memset(&g_ws, 0, sizeof(g_ws));
    return &g_ws;
}

static void cb_release(void *ctx, void *ws) {
    (void)ctx;
    if (ws == &g_ws) {
        memset(&g_ws, 0, sizeof(g_ws));
        g_ws_lent = false;
    }
}

static int cb_notify(void *ctx, const uint8_t *data, size_t len) {
    (void)ctx;
    if (g_con_handle == HCI_CON_HANDLE_INVALID || !g_setup_tx_cccd) {
        return MGLS_AGAIN;
    }
    int err = att_server_notify(g_con_handle,
                                ATT_CHARACTERISTIC_D75DC4CA_7B2B_4E9C_8F0A_1D2E3F4A5B6C_01_VALUE_HANDLE,
                                data, (uint16_t)len);
    if (err == ERROR_CODE_SUCCESS) return MGLS_OK;
    return MGLS_AGAIN;
}

static void cb_disconnect(void *ctx) {
    (void)ctx;
    if (g_con_handle != HCI_CON_HANDLE_INVALID) {
        gap_disconnect(g_con_handle);
    }
}

static int cb_random(void *ctx, uint8_t *out, size_t len) {
    (void)ctx;
    int fd = open("/dev/urandom", O_RDONLY);
    if (fd < 0) return -1;
    size_t got = 0;
    while (got < len) {
        ssize_t n = read(fd, out + got, len - got);
        if (n <= 0) {
            close(fd);
            return -1;
        }
        got += (size_t)n;
    }
    close(fd);
    return 0;
}

static int cb_commit(void *ctx, const mgls_credentials_t *cred) {
    (void)ctx;
    printf("[+] mgls_commit: saving provisioned credentials to %s (flags=0x%02x)\n",
           GLASS_CREDS_PATH, cred->flags);
    int fd = open(GLASS_CREDS_PATH, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (fd < 0) {
        perror("[-] cb_commit open");
        return -1;
    }
    char hdr[128];
    int hlen = snprintf(hdr, sizeof(hdr), "flags=0x%02x\naccess_len=%zu\nrefresh_len=%zu\n",
                        cred->flags, cred->access_len, cred->refresh_len);
    if (hlen < 0 || write(fd, hdr, (size_t)hlen) != hlen) {
        perror("[-] cb_commit write hdr");
        close(fd);
        return -1;
    }
    if (cred->access_token && cred->access_len) {
        const char *p = "access_token=";
        if (write(fd, p, strlen(p)) < 0 ||
            write(fd, cred->access_token, cred->access_len) != (ssize_t)cred->access_len ||
            write(fd, "\n", 1) != 1) {
            perror("[-] cb_commit write access");
            close(fd);
            return -1;
        }
        if (cred->access_len < sizeof(g_access_tok)) {
            memcpy(g_access_tok, cred->access_token, cred->access_len);
            g_access_tok[cred->access_len] = '\0';
            g_access_len = (uint16_t)cred->access_len;
        }
    }
    if (cred->refresh_token && cred->refresh_len) {
        const char *p = "refresh_token=";
        if (write(fd, p, strlen(p)) < 0 ||
            write(fd, cred->refresh_token, cred->refresh_len) != (ssize_t)cred->refresh_len ||
            write(fd, "\n", 1) != 1) {
            perror("[-] cb_commit write refresh");
            close(fd);
            return -1;
        }
        if (cred->refresh_len < sizeof(g_refresh_tok)) {
            memcpy(g_refresh_tok, cred->refresh_token, cred->refresh_len);
            g_refresh_tok[cred->refresh_len] = '\0';
            g_refresh_len = (uint16_t)cred->refresh_len;
        }
    }
    if (cred->k) {
        char kline[80];
        int kpos = snprintf(kline, sizeof(kline), "proof_k=");
        for (int i = 0; i < 32; i++) {
            kpos += snprintf(kline + kpos, sizeof(kline) - (size_t)kpos, "%02x", cred->k[i]);
        }
        kline[kpos++] = '\n';
        if (write(fd, kline, (size_t)kpos) != kpos) {
            perror("[-] cb_commit write proof_k");
            close(fd);
            return -1;
        }
        memcpy(g_proof_k, cred->k, 32);
        g_has_proof_k = true;
    }
    fsync(fd);
    close(fd);
    printf("[+] mgls_commit: SUCCESS! Saved to %s (proof_k=%d)\n",
           GLASS_CREDS_PATH, g_has_proof_k ? 1 : 0);
    g_is_set_up = true;
    return MGLS_OK;
}

static int cb_erase(void *ctx) {
    (void)ctx;
    unlink(GLASS_CREDS_PATH);
    g_is_set_up = false;
    return MGLS_OK;
}

static const char *cb_sdk_token(void *ctx, size_t *len) {
    (void)ctx;
    if (g_sdk_token[0] == '\0') {
        *len = 0;
        return NULL;
    }
    *len = strlen(g_sdk_token);
    return g_sdk_token;
}

static void cb_event(void *ctx, enum mgls_event ev) {
    (void)ctx;
    switch (ev) {
        case MGLS_EV_CONFIRM_ARMED:
            printf("\n[!!!] PAIRING CONFIRM REQUIRED — PRESS THE GLASS CAMERA BUTTON TO CONFIRM!\n\n");
            glass_hud_set_state(HUD_STATE_CONFIRM, "PAIRING REQUEST");
            break;
        case MGLS_EV_CONFIRMED:
            printf("[+] MGLS_EV_CONFIRMED: Physical press accepted!\n");
            glass_hud_set_state(HUD_STATE_CONNECTED_IDLE, "CONFIRMING...");
            break;
        case MGLS_EV_PROVISIONED:
            printf("[+] MGLS_EV_PROVISIONED: Glass is now paired with Muse!\n");
            glass_hud_set_state(HUD_STATE_DONE, "PAIRED WITH MUSE!");
            mgtp_reset(&g_proof);
            update_advertising();
            break;
        case MGLS_EV_STORAGE_FAILED:
            printf("[-] MGLS_EV_STORAGE_FAILED\n");
            glass_hud_set_state(HUD_STATE_ERROR, "STORAGE FAILED");
            break;
        case MGLS_EV_UNPAIRED:
            printf("[*] MGLS_EV_UNPAIRED\n");
            glass_hud_set_state(HUD_STATE_ADVERTISING, "MuseGadget-XXXXXX");
            mgtp_reset(&g_proof);
            update_advertising();
            break;
        case MGLS_EV_SESSION_ENDED:
            printf("[*] MGLS_EV_SESSION_ENDED\n");
            if (g_con_handle == HCI_CON_HANDLE_INVALID) {
                glass_hud_set_state(HUD_STATE_ADVERTISING, "MuseGadget-XXXXXX");
            }
            break;
        default:
            printf("[*] mgls_event=%d\n", (int)ev);
            break;
    }
}

static void cb_log(void *ctx, const char *fmt, long a, long b) {
    (void)ctx;
    printf("[mgls] ");
    printf(fmt, a, b);
    printf("\n");
}

static bool cb_set_up(void *ctx) {
    (void)ctx;
    return g_is_set_up;
}

static bool cb_may_prompt(void *ctx, uint32_t since_ms) {
    (void)ctx;
    return since_ms >= MGLS_RESETUP_PROMPT_MS;
}

static int mgtp_cb_get_k(void *ctx, uint8_t k[32]) {
    (void)ctx;
    if (!g_is_set_up || !g_has_proof_k) return MGTP_NO_TOKEN;
    memcpy(k, g_proof_k, 32);
    return 0;
}

static int mgtp_cb_send(void *ctx, const uint8_t *frame, size_t len) {
    (void)ctx;
    if (g_con_handle == HCI_CON_HANDLE_INVALID || !g_mg_ctrl_cccd) return -1;
    int err = att_server_notify(g_con_handle,
                                ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                                frame, (uint16_t)len);
    printf("[+] MG token_proof notify (%zu bytes), err=%d\n", len, err);
    return (err == ERROR_CODE_SUCCESS) ? 0 : -1;
}

static int mgtp_cb_clear(void *ctx) {
    (void)ctx;
    printf("[*] MG token_proof clear: erasing creds\n");
    unlink(GLASS_CREDS_PATH);
    g_is_set_up = false;
    g_has_proof_k = false;
    memset(g_proof_k, 0, sizeof(g_proof_k));
    update_advertising();
    return 0;
}

static const mgtp_platform_t g_mgtp_plat = {
    .ctx = NULL,
    .get_k = mgtp_cb_get_k,
    .random = cb_random,
    .send = mgtp_cb_send,
    .clear = mgtp_cb_clear,
};

/* ---- mg_device_session (0x89) Port Callbacks ---------------------------- */

static int mgds_cb_send(void *ctx, const uint8_t *frame, size_t len) {
    (void)ctx;
    if (g_con_handle == HCI_CON_HANDLE_INVALID || !g_mg_ctrl_cccd) return -1;
    int err = att_server_notify(g_con_handle,
                                ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                                frame, (uint16_t)len);
    printf("[+] mgds_send (%zu B): b0=0x%02x b1=0x%02x err=%d\n",
           len, len > 0 ? frame[0] : 0, len > 1 ? frame[1] : 0, err);
    if (err == ERROR_CODE_SUCCESS) return MGDS_SENT;
    return MGDS_AGAIN;
}

static uint16_t mgds_cb_mtu(void *ctx) {
    (void)ctx;
    return g_att_mtu;
}

static bool mgds_cb_encrypted(void *ctx) {
    (void)ctx;
    return false; /* Unsealed hello always refused; sealed session required */
}

static bool mgds_cb_recovery(void *ctx) {
    (void)ctx;
    return false;
}

static bool mgds_cb_proven(void *ctx) {
    (void)ctx;
    return mgtp_matched(&g_proof);
}

static bool mgds_cb_take_nonces(void *ctx, uint8_t cn[16], uint8_t dn[16]) {
    (void)ctx;
    return mgtp_take_nonces(&g_proof, cn, dn);
}

static int mgds_cb_get_k(void *ctx, uint8_t k[32]) {
    (void)ctx;
    if (!g_is_set_up || !g_has_proof_k) return MGDS_NONE;
    memcpy(k, g_proof_k, 32);
    return MGDS_OK;
}

static int mgds_cb_node_id(void *ctx, char node[MGDS_NODE_MAX], uint8_t *len) {
    (void)ctx;
    int n = snprintf(node, MGDS_NODE_MAX, "gadget-%02x%02x%02x",
                     g_bdaddr[3], g_bdaddr[4], g_bdaddr[5]);
    if (n <= 0 || n >= (int)MGDS_NODE_MAX) return MGDS_FAIL;
    *len = (uint8_t)n;
    return MGDS_OK;
}

static int mgds_cb_token_len(void *ctx, int which, uint16_t *len) {
    (void)ctx;
    if (which == 0) {
        if (g_access_len == 0) return MGDS_NONE;
        *len = g_access_len;
        return MGDS_OK;
    } else if (which == 1) {
        if (g_refresh_len == 0) return MGDS_NONE;
        *len = g_refresh_len;
        return MGDS_OK;
    }
    return MGDS_FAIL;
}

static int mgds_cb_token_read(void *ctx, int which, uint16_t off, uint8_t *buf, size_t n) {
    (void)ctx;
    const char *src = (which == 0) ? g_access_tok : g_refresh_tok;
    uint16_t total = (which == 0) ? g_access_len : g_refresh_len;
    if ((size_t)off + n > total) return MGDS_FAIL;
    memcpy(buf, src + off, n);
    return MGDS_OK;
}

static bool mgds_cb_busy(void *ctx) {
    (void)ctx;
    return glass_audio_is_capturing() || glass_audio_is_playing();
}

static uint8_t *mgds_cb_borrow(void *ctx, size_t need) {
    (void)ctx;
    if (g_ds_borrowed || need > sizeof(g_ds_borrow_buf)) return NULL;
    g_ds_borrowed = true;
    memset(g_ds_borrow_buf, 0, need);
    return g_ds_borrow_buf;
}

static void mgds_cb_release(void *ctx) {
    (void)ctx;
    memset(g_ds_borrow_buf, 0, sizeof(g_ds_borrow_buf));
    g_ds_borrowed = false;
}

static int mgds_cb_commit(void *ctx, const char *access, uint16_t alen,
                          const char *refresh, uint16_t rlen) {
    (void)ctx;
    mgls_credentials_t cred;
    memset(&cred, 0, sizeof(cred));
    cred.flags = 0x01;
    cred.access_token = access;
    cred.access_len = alen;
    cred.refresh_token = refresh;
    cred.refresh_len = rlen;
    cred.k = g_has_proof_k ? g_proof_k : NULL;
    if (cb_commit(NULL, &cred) != MGLS_OK) return MGDS_FAIL;
    if (alen < sizeof(g_access_tok)) {
        memcpy(g_access_tok, access, alen);
        g_access_tok[alen] = '\0';
        g_access_len = alen;
    }
    if (rlen < sizeof(g_refresh_tok)) {
        memcpy(g_refresh_tok, refresh, rlen);
        g_refresh_tok[rlen] = '\0';
        g_refresh_len = rlen;
    }
    printf("[+] mg_device_session: credentials refreshed and persisted!\n");
    return MGDS_OK;
}

static int mgds_cb_clear(void *ctx) {
    (void)ctx;
    return (mgtp_cb_clear(NULL) == 0) ? MGDS_OK : MGDS_FAIL;
}

static const mgds_port_t g_mgds_port = {
    .ctx = NULL,
    .max_message = 4096, /* MG_SESSION_MIN_MESSAGE */
    .window = 1024,
    .send = mgds_cb_send,
    .mtu = mgds_cb_mtu,
    .encrypted = mgds_cb_encrypted,
    .recovery = mgds_cb_recovery,
    .proven = mgds_cb_proven,
    .take_nonces = mgds_cb_take_nonces,
    .get_k = mgds_cb_get_k,
    .node_id = mgds_cb_node_id,
    .token_len = mgds_cb_token_len,
    .token_read = mgds_cb_token_read,
    .busy = mgds_cb_busy,
    .borrow = mgds_cb_borrow,
    .release = mgds_cb_release,
    .commit = mgds_cb_commit,
    .expires = NULL,
    .commit_expires = NULL,
    .clear = mgds_cb_clear,
    .data_state = mgds_cb_data_state,
    .data = &g_ds_data,
    .data_message = mgds_cb_data_message,
    .data_piece = NULL,
    .data_end = NULL,
    .data_sent = mgds_cb_data_sent,
};

static const mgls_config_t g_mgls_cfg = {
    .bd_addr = g_bdaddr,
    .firmware_version = "XRH35-glass-0.1",
    .mgcommands = 1,
    .borrow = cb_borrow,
    .release = cb_release,
    .notify = cb_notify,
    .disconnect = cb_disconnect,
    .random = cb_random,
    .commit = cb_commit,
    .erase = cb_erase,
    .sdk_token = cb_sdk_token,
    .event = cb_event,
    .log = cb_log,
    .set_up = cb_set_up,
    .may_prompt = cb_may_prompt,
};

/* ---- Reliable Control Notification FIFO (fixes err=87 dropped packets!) - */

#define CTRL_Q_CAP 16
#define CTRL_Q_MAX_LEN 32

typedef struct {
    uint8_t data[CTRL_Q_MAX_LEN];
    uint16_t len;
    const char *label;
} ctrl_q_item_t;

static ctrl_q_item_t g_ctrl_q[CTRL_Q_CAP];
static int g_ctrl_q_head = 0;
static int g_ctrl_q_count = 0;

static void ctrl_q_clear(void) {
    g_ctrl_q_head = 0;
    g_ctrl_q_count = 0;
}

static bool ctrl_q_push(const uint8_t *data, uint16_t len, const char *label) {
    if (len == 0 || len > CTRL_Q_MAX_LEN) return false;
    if (g_ctrl_q_count >= CTRL_Q_CAP) {
        printf("[!] ctrl_q FULL, dropping %s\n", label ? label : "pkt");
        return false;
    }
    int idx = (g_ctrl_q_head + g_ctrl_q_count) % CTRL_Q_CAP;
    memcpy(g_ctrl_q[idx].data, data, len);
    g_ctrl_q[idx].len = len;
    g_ctrl_q[idx].label = label;
    g_ctrl_q_count++;
    if (g_con_handle != HCI_CON_HANDLE_INVALID && !g_tx_can_send_requested) {
        g_tx_can_send_requested = true;
        att_server_request_can_send_now_event(g_con_handle);
    }
    return true;
}

static bool ctrl_q_push_buf_update(uint32_t avail, uint32_t rxb) {
    /* Coalesce: if a buffer_update (29, 5) is already queued, update it in place! */
    for (int i = 0; i < g_ctrl_q_count; i++) {
        int idx = (g_ctrl_q_head + i) % CTRL_Q_CAP;
        if (g_ctrl_q[idx].len == 10 && g_ctrl_q[idx].data[0] == 29 && g_ctrl_q[idx].data[1] == 5) {
            memcpy(g_ctrl_q[idx].data + 2, &avail, 4);
            memcpy(g_ctrl_q[idx].data + 6, &rxb, 4);
            return true;
        }
    }
    uint8_t upd[10];
    upd[0] = 29; upd[1] = 5;
    memcpy(upd + 2, &avail, 4);
    memcpy(upd + 6, &rxb, 4);
    return ctrl_q_push(upd, sizeof(upd), "buffer_update");
}

static void ctrl_q_flush(void) {
    while (g_ctrl_q_count > 0) {
        if (g_con_handle == HCI_CON_HANDLE_INVALID || !g_mg_ctrl_cccd) {
            ctrl_q_clear();
            return;
        }
        ctrl_q_item_t *it = &g_ctrl_q[g_ctrl_q_head];
        int err = att_server_notify(g_con_handle,
                                    ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                                    it->data, it->len);
        if (err == ERROR_CODE_SUCCESS) {
            if (!(it->len == 10 && it->data[0] == 29 && it->data[1] == 5)) {
                printf("[+] ctrl_q sent %s (%u B, err=0)\n", it->label ? it->label : "pkt", it->len);
            }
            g_ctrl_q_head = (g_ctrl_q_head + 1) % CTRL_Q_CAP;
            g_ctrl_q_count--;
        } else {
            if (!g_tx_can_send_requested) {
                g_tx_can_send_requested = true;
                att_server_request_can_send_now_event(g_con_handle);
            }
            return; /* Keep head item and retry on CAN_SEND_NOW / next poll! */
        }
    }
}

/* ---- Audio callbacks (Mic SBC -> BLE Data) ------------------------------ */

static uint32_t g_sbc_ok = 0;
static uint32_t g_sbc_err = 0;
static uint8_t g_sbc_pack[65536];
/* --dump-uplink: a copy of each Data notification, for a check with a reference decoder. */
static bool g_hci_init_log = false; /* --hci-init-log: HCI packets until the stack works */
static int g_uplink_dump_fd = -1;
static void uplink_dump(const uint8_t *data, uint16_t len) {
    if (g_uplink_dump_fd < 0) return;
    uint8_t h[2] = { (uint8_t)(len & 0xff), (uint8_t)(len >> 8) };
    if (write(g_uplink_dump_fd, h, 2) != 2 || (len && write(g_uplink_dump_fd, data, len) != (ssize_t)len)) {
        printf("[!] Uplink dump write failed, dump stopped\n");
        close(g_uplink_dump_fd);
        g_uplink_dump_fd = -1;
    }
}
static size_t g_sbc_pack_len = 0;
static uint32_t g_sbc_pack_last_ms = 0;
static bool g_pending_stop_mic = false;

static void send_stop_and_button_up(void) {
    printf("[*] BLE Data packed notify summary: ok=%u err=%u (remaining=%zu)\n",
           g_sbc_ok, g_sbc_err, g_sbc_pack_len);
    if (g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd) {
        const uint8_t up_pkt[2] = { 11, 1 }; /* mg_command_gesture: button_up */
        const uint8_t stop_pkt[1] = { 2 }; /* mg_command_stop_mic */
        /* Official mgcommands.h order: button_up first, then stop_mic */
        ctrl_q_push(up_pkt, sizeof(up_pkt), "button_up");
        ctrl_q_push(stop_pkt, sizeof(stop_pkt), "stop_mic");
        ctrl_q_flush();
    }
    set_hud_state(HUD_STATE_THINKING, "WAITING FOR MUSE");
    g_pending_stop_mic = false;
}

static void flush_sbc_pack(void) {
    if (g_sbc_pack_len == 0) return;
    /* Wait for CAN_SEND_NOW instead of hammering att_server_notify() into err=87! */
    if (g_tx_can_send_requested) return;
    /* Guarantee button_down + change_data_type leave BEFORE the first audio chunk! */
    if (g_ctrl_q_count > 0) {
        ctrl_q_flush();
        if (g_ctrl_q_count > 0) return;
    }
    if (g_con_handle == HCI_CON_HANDLE_INVALID || !g_mg_data_cccd) {
        g_sbc_pack_len = 0;
        return;
    }
    /* Per mgcommands.h line 158: live audio notifications MUST contain whole codec frames only! */
    const size_t frame_sz = GLASS_SBC_FRAME_BYTES;
    if (g_sbc_pack_len < frame_sz) {
        if (!g_pending_stop_mic) return;
        g_sbc_pack_len = 0;
        return;
    }
    /* A notification holds ATT_MTU - 3 bytes at most. BTstack cuts a longer
     * value with no error, and the cut puts a part of a frame at the end.
     * An iPhone link has MTU 185: 5 frames (180 bytes) for each notification. */
    size_t mtu_payload = (g_att_mtu > 3) ? (size_t)(g_att_mtu - 3) : 0;
    size_t cap = (mtu_payload < 468) ? mtu_payload : 468;
    size_t max_bytes = (g_sbc_pack_len > cap) ? cap : g_sbc_pack_len;
    size_t chunk = (max_bytes / frame_sz) * frame_sz;
    if (chunk == 0) return;
    int err = att_server_notify(g_con_handle,
                                ATT_CHARACTERISTIC_5B84AFDF_3B31_4FEF_89E6_514A4A97ABB3_01_VALUE_HANDLE,
                                g_sbc_pack, (uint16_t)chunk);
    if (err == ERROR_CODE_SUCCESS) {
        g_sbc_ok++;
        uplink_dump(g_sbc_pack, (uint16_t)chunk);
        g_sbc_pack_len -= chunk;
        if (g_sbc_pack_len > 0) {
            memmove(g_sbc_pack, g_sbc_pack + chunk, g_sbc_pack_len);
            if (!g_tx_can_send_requested) {
                g_tx_can_send_requested = true;
                att_server_request_can_send_now_event(g_con_handle);
            }
        }
        g_sbc_pack_last_ms = now_ms();
    } else {
        g_sbc_err++;
        if (!g_tx_can_send_requested) {
            g_tx_can_send_requested = true;
            att_server_request_can_send_now_event(g_con_handle);
        }
    }
}

/* ---- Owner-only gate (mgcommands.h, "Token proof") ----------------------
 * The microphone, audio and video streams to the gadget and settings are
 * taken only from a connection whose token proof matched. A gadget with no
 * stored token cannot match a proof, so these commands stay off until setup
 * is complete and the phone connects again. */
static bool mg_owner_ok(void) {
    return g_con_handle != HCI_CON_HANDLE_INVALID && mgtp_matched(&g_proof);
}

static bool mg_cmd_needs_proof(const uint8_t *b, uint16_t n) {
    if (n < 1) return false;
    switch (b[0]) {
        case 1:    /* mg_command_start_mic */
        case 0x08: /* mg_command_change_data_type (playback format) */
        case 65:   /* mg_command_set_settings */
            return true;
        case 29:   /* mg_command_stream_audio: start_streaming only */
            return n >= 2 && b[1] == 2;
        case 0x84: /* mg_command_stream_video: start and inline frames */
            return n >= 2 && (b[1] == 1 || b[1] == 3);
        default:
            return false;
    }
}

static void mg_refuse(uint8_t cmd) {
    /* [mg_command_error, cmd, mg_error_data_code, proof_required (u16 LE)] */
    const uint8_t err[5] = { 25, cmd, 1, 6, 0 };
    printf("[!] MG cmd=0x%02x refused: token proof not matched\n", cmd);
    if (g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd) {
        ctrl_q_push(err, sizeof(err), "error(proof_required)");
        ctrl_q_flush();
    }
}

static void on_mic_sbc_frame(const uint8_t *frame, size_t len) {
    if (len == 0) return;
    if (g_sbc_ok == 0 && g_sbc_pack_len == 0) {
        printf("[*] First SBC frame: %zu bytes, hdr=%02x %02x %02x\n",
               len, frame[0], len > 1 ? frame[1] : 0, len > 2 ? frame[2] : 0);
    }
    if (g_sbc_pack_len + len <= sizeof(g_sbc_pack)) {
        memcpy(g_sbc_pack + g_sbc_pack_len, frame, len);
        g_sbc_pack_len += len;
    }
    if (g_sbc_pack_len >= 210) {
        flush_sbc_pack();
    }
}

static void ble_request_fast_link(const char *why) {
    if (g_con_handle == HCI_CON_HANDLE_INVALID) return;
    /* Official muse-gadget-sdk streaming profile: 7.5-15ms interval, latency=0! */
    printf("[+] BLE link boost (%s) -> requesting 7.5-15ms, latency=0\n", why);
    gap_request_connection_parameter_update(g_con_handle, 6, 12, 0, 400);
}

static void ble_request_idle_link(void) {
    if (g_con_handle == HCI_CON_HANDLE_INVALID) return;
    /* Power-saving idle profile matching beken/lc_ble_bk.c: 30-50ms, latency=4 */
    printf("[*] BLE link idle -> relaxing to 30-50ms, latency=4\n");
    gap_request_connection_parameter_update(g_con_handle, 24, 40, 4, 500);
}

static void start_mic_streaming(void) {
    if (glass_audio_is_capturing()) return;
    if (!mg_owner_ok()) {
        printf("[!] Mic start refused: token proof not matched\n");
        return;
    }
    ble_request_fast_link("mic_start");
    if (g_pending_stop_mic && g_sbc_pack_len > 0) {
        /* Finish draining the previous turn cleanly before starting a new one */
        send_stop_and_button_up();
    }
    g_sbc_ok = 0;
    g_sbc_err = 0;
    g_sbc_pack_len = 0;
    g_pending_stop_mic = false;
    g_sbc_pack_last_ms = now_ms();
    /* Official 9-byte change_data_type format (zephyr/src/mg_codec.c):
     * cmd=8, type=SBC(1), rate=16000(u16 LE), ch=1, frame_bytes=36(u16 LE), frame_us=8000(u16 LE) */
    const uint8_t dt_sbc[9] = { 8, 1, 0x80, 0x3e, 1, GLASS_SBC_FRAME_BYTES, 0, 0x40, 0x1f };
    uplink_dump(NULL, 0); /* a record of length 0 starts each turn */
    if (g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd) {
        ctrl_q_push(dt_sbc, sizeof(dt_sbc), "change_data_type(SBC)");
        ctrl_q_flush();
    }
    glass_audio_start_capture(on_mic_sbc_frame);
}

static void stop_mic_streaming(void) {
    if (glass_audio_is_capturing()) {
        glass_audio_stop_capture();
        g_pending_stop_mic = true;
        flush_sbc_pack();
        if (g_sbc_pack_len == 0) {
            send_stop_and_button_up();
        }
    }
}

/* ---- Button polling (Camera button on /dev/input/event5) ---------------- */

static void poll_glass_button(void) {
    if (g_btn_fd < 0) return;
    struct input_event ev;
    while (read(g_btn_fd, &ev, sizeof(ev)) == (ssize_t)sizeof(ev)) {
        if (ev.type == EV_KEY) {
            printf("[*] EV_KEY code=%u value=%d\n", ev.code, ev.value);
            if (ev.value == 1) {
                uint32_t press_ms = now_ms();
                if (g_last_btn_down_ms != 0 && (press_ms - g_last_btn_down_ms) < 350) {
                    /* Ignore 2-stage mechanical shutter contact bounce */
                    continue;
                }
                g_last_btn_down_ms = press_ms;
                g_btn_pressed = 1;
                if (mgls_prompt_seq(&g_setup) != 0) {
                    enum mgls_press pr = mgls_press_key(&g_setup, MGLS_KEY_OTHER, g_up_sample);
                    if (pr != MGLS_PRESS_NONE) {
                        printf("[+] Button confirmed pairing (result=%d)!\n", (int)pr);
                    }
                } else if (g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd) {
                    if (glass_audio_is_capturing()) {
                        /* Second tap manually stops listening early */
                        printf("[*] Camera tap -> manual stop listening\n");
                        stop_mic_streaming();
                    } else {
                        /* One-Press Talk + Auto-End VAD! */
                        printf("[+] Camera tap -> START listening (auto-stop on 1.3s silence)\n");
                        set_hud_state(HUD_STATE_LISTENING, "SPEAK NOW...");
                        const uint8_t pkt[2] = { 11, 0 }; /* mg_command_gesture: button_down */
                        ctrl_q_push(pkt, sizeof(pkt), "button_down");
                        ctrl_q_flush();
                        if (g_ptt_enabled) start_mic_streaming();
                    }
                }
            } else if (ev.value == 0) {
                g_btn_pressed = 0;
                /* One-Press Talk mode: release does NOT stop recording (VAD handles auto-stop!) */
            }
        }
    }
}

/* ---- BTstack ATT Callbacks ---------------------------------------------- */

static uint16_t att_read_callback(hci_con_handle_t connection_handle, uint16_t att_handle,
                                  uint16_t offset, uint8_t *buffer, uint16_t buffer_size) {
    (void)connection_handle;
    switch (att_handle) {
        case ATT_CHARACTERISTIC_ORG_BLUETOOTH_CHARACTERISTIC_BATTERY_LEVEL_01_VALUE_HANDLE: {
            uint8_t batt = read_glass_battery();
            return att_read_callback_handle_blob(&batt, 1, offset, buffer, buffer_size);
        }
        case ATT_CHARACTERISTIC_D75DC4CA_7B2B_4E9C_8F0A_1D2E3F4A5B6C_01_VALUE_HANDLE: {
            return att_read_callback_handle_blob((const uint8_t *)"", 0, offset, buffer, buffer_size);
        }
        case ATT_CHARACTERISTIC_ORG_BLUETOOTH_CHARACTERISTIC_BATTERY_LEVEL_01_CLIENT_CONFIGURATION_HANDLE:
            return att_read_callback_handle_little_endian_16(g_batt_cccd, offset, buffer, buffer_size);
        case ATT_CHARACTERISTIC_D75DC4CA_7B2B_4E9C_8F0A_1D2E3F4A5B6C_01_CLIENT_CONFIGURATION_HANDLE:
            return att_read_callback_handle_little_endian_16(g_setup_tx_cccd, offset, buffer, buffer_size);
        case ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_CLIENT_CONFIGURATION_HANDLE:
            return att_read_callback_handle_little_endian_16(g_mg_ctrl_cccd, offset, buffer, buffer_size);
        case ATT_CHARACTERISTIC_5B84AFDF_3B31_4FEF_89E6_514A4A97ABB3_01_CLIENT_CONFIGURATION_HANDLE:
            return att_read_callback_handle_little_endian_16(g_mg_data_cccd, offset, buffer, buffer_size);
        case ATT_CHARACTERISTIC_6E400003_B5A3_F393_E0A9_E50E24DCCA9E_01_CLIENT_CONFIGURATION_HANDLE:
            return att_read_callback_handle_little_endian_16(g_nus_tx_cccd, offset, buffer, buffer_size);
        default:
            break;
    }
    return 0;
}

static int att_write_callback(hci_con_handle_t connection_handle, uint16_t att_handle,
                              uint16_t transaction_mode, uint16_t offset,
                              uint8_t *buffer, uint16_t buffer_size) {
    (void)connection_handle;
    (void)transaction_mode;
    (void)offset;

    switch (att_handle) {
        case ATT_CHARACTERISTIC_ORG_BLUETOOTH_CHARACTERISTIC_BATTERY_LEVEL_01_CLIENT_CONFIGURATION_HANDLE:
            g_batt_cccd = little_endian_read_16(buffer, 0);
            printf("[*] Battery CCCD = 0x%04x\n", g_batt_cccd);
            return 0;

        case ATT_CHARACTERISTIC_D75DC4CA_7B2B_4E9C_8F0A_1D2E3F4A5B6C_01_CLIENT_CONFIGURATION_HANDLE:
            g_setup_tx_cccd = little_endian_read_16(buffer, 0);
            printf("[*] Setup TX CCCD = 0x%04x\n", g_setup_tx_cccd);
            return 0;

        case ATT_CHARACTERISTIC_4D593029_28A2_4A6E_A1F0_3C2D5E8F9B01_01_VALUE_HANDLE:
            printf("[*] Setup RX write (%u bytes)\n", buffer_size);
            mgls_rx(&g_setup, buffer, buffer_size);
            return 0;

        case ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_CLIENT_CONFIGURATION_HANDLE:
            g_mg_ctrl_cccd = little_endian_read_16(buffer, 0);
            printf("[*] MG Control CCCD = 0x%04x\n", g_mg_ctrl_cccd);
            return 0;

        case ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE:
            printf("[*] MG Control write (%u bytes), cmd=0x%02x\n",
                   buffer_size, buffer_size > 0 ? buffer[0] : 0xff);
            /* Debug: the bytes of each write, but not the session (0x89) and
             * not the token proof (34). */
            if (buffer_size > 0 && buffer[0] != 0x89 && buffer[0] != 34) {
                printf("[*] MG Control bytes:");
                for (uint16_t di = 0; di < buffer_size && di < 48; di++) printf(" %02x", buffer[di]);
                printf("\n");
            }
            if (mg_cmd_needs_proof(buffer, buffer_size) && !mg_owner_ok()) {
                mg_refuse(buffer[0]);
                return 0;
            }
            if (buffer_size >= 1 && buffer[0] == 1) { /* mg_command_start_mic */
                printf("[+] MG start_mic requested\n");
                start_mic_streaming();
                set_hud_state(HUD_STATE_LISTENING, "MIC ACTIVE");
            } else if (buffer_size >= 1 && buffer[0] == 2) { /* mg_command_stop_mic */
                printf("[+] MG stop_mic requested\n");
                stop_mic_streaming();
                set_hud_state(HUD_STATE_THINKING, "WAITING FOR MUSE");
            } else if (buffer_size >= 1 && buffer[0] == 10) { /* mg_command_request_status */
                g_send_mg_status = true;
                g_mg_status_step = 0;
            } else if (buffer_size >= 2 && buffer[0] == 29) { /* mg_command_stream_audio */
                uint8_t sub = buffer[1];
                printf("[+] MG stream_audio sub=%u (%u B)\n", sub, buffer_size);
                if (sub == 0) { /* request_capabilities -> LC3 (19) + SBC (1) @ 64 kbps, 64KB window */
                    const uint8_t caps[] = {
                        29, 1, 5,                       /* cmd=29, report_capabilities(1), count=5 */
                        1, 2, 19, 1,                    /* codecs: count=2, mg_data_type_audio_lc3(19) preferred, SBC(1) fallback */
                        2, 0x00, 0x00, 0x01, 0x00,      /* buffer_size: 65536 (u32 LE, smooth credit window) */
                        3, 1, 0x80, 0x3e, 0x00, 0x00,   /* sample_rates: count=1, 16000 Hz (u32 LE) */
                        4, 0x40, 0x00,                  /* max_bitrate: 64 kbps (u16 LE, allows LC3 32k & SBC 60k) */
                        5, 1                            /* max_channels: 1 (mono) */
                    };
                    int err = att_server_notify(g_con_handle,
                        ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                        caps, sizeof(caps));
                    printf("[+] Sent LC3(19)+SBC(1) stream_audio caps 16k/64kbps/64KB (%zu bytes), err=%d\n", sizeof(caps), err);
                } else if (sub == 2) { /* start_streaming TLV: 1d 02 <cnt> (param, val)... */
                    uint8_t codec = GLASS_AUDIO_CODEC_SBC;
                    uint8_t raw_codec = 1;
                    uint32_t srate = 16000;
                    uint16_t bitrate = 0;
                    uint8_t ch = 1;
                    uint16_t fbytes = 0;
                    if (buffer_size >= 3) {
                        uint8_t cnt = buffer[2];
                        uint16_t pos = 3;
                        for (uint8_t i = 0; i < cnt && pos < buffer_size; i++) {
                            uint8_t p = buffer[pos++];
                            if (p == 1 && pos < buffer_size) { /* codec: u8 */
                                raw_codec = buffer[pos++];
                                codec = (raw_codec == 19) ? GLASS_AUDIO_CODEC_LC3 : GLASS_AUDIO_CODEC_SBC;
                            } else if (p == 2 && pos + 4 <= buffer_size) { /* sample_rate: u32 LE */
                                srate = (uint32_t)buffer[pos] | ((uint32_t)buffer[pos+1] << 8) |
                                        ((uint32_t)buffer[pos+2] << 16) | ((uint32_t)buffer[pos+3] << 24);
                                pos += 4;
                            } else if (p == 3 && pos + 2 <= buffer_size) { /* bitrate: u16 LE */
                                bitrate = (uint16_t)(buffer[pos] | (buffer[pos+1] << 8));
                                pos += 2;
                            } else if (p == 4 && pos < buffer_size) { /* channels: u8 */
                                ch = buffer[pos++];
                            } else if (p == 5 && pos + 2 <= buffer_size) { /* frame_size: u16 LE */
                                fbytes = (uint16_t)(buffer[pos] | (buffer[pos+1] << 8));
                                pos += 2;
                            } else {
                                break;
                            }
                        }
                    }
                    printf("[+] stream_audio start TLV: raw_codec=%u (%s) rate=%u bitrate=%ukbps ch=%u fbytes=%u\n",
                           raw_codec, codec == GLASS_AUDIO_CODEC_LC3 ? "LC3" : "SBC",
                           srate, bitrate, ch, fbytes);
                    ble_request_fast_link("playback_start");
                    glass_audio_start_playback_codec(codec, srate, fbytes);
                    set_hud_state(HUD_STATE_RESPONDING, "MUSE IS SPEAKING");
                    /* Reliably notify buffer_update (via coalesced ctrl_q) so phone never stalls! */
                    ctrl_q_push_buf_update(glass_audio_playback_free_bytes(), 0);
                    ctrl_q_flush();
                    g_last_buf_upd_ms = now_ms();
                } else if (sub == 3) { /* stop_streaming */
                    printf("[*] Playback finished: %u bytes received\n",
                           glass_audio_playback_received_bytes());
                    glass_audio_stop_playback();
                    const uint8_t end_pkt[] = { 29, 3, 0 };
                    ctrl_q_push(end_pkt, sizeof(end_pkt), "stream_end");
                    ctrl_q_flush();
                    if (!glass_audio_is_capturing()) ble_request_idle_link();
                    set_hud_state(HUD_STATE_CONNECTED_IDLE, "HOLD CAMERA BUTTON");
                } else if (sub == 4) { /* request_buffer_update */
                    ctrl_q_push_buf_update(glass_audio_playback_free_bytes(),
                                           glass_audio_playback_received_bytes());
                    ctrl_q_flush();
                    g_last_buf_upd_ms = now_ms();
                } else if (sub == 6) { /* flush */
                    glass_audio_flush_playback();
                }
            } else if (buffer_size >= 2 && buffer[0] == 0x08) { /* mg_command_change_data_type (playback format) */
                uint8_t dtype = buffer[1];
                uint16_t fbytes = (buffer_size >= 7) ? (uint16_t)(buffer[5] | (buffer[6] << 8)) : 0;
                printf("[+] MG playback change_data_type=%u fbytes=%u (%u B)\n", dtype, fbytes, buffer_size);
                if (dtype == 19) { /* mg_data_type_audio_lc3 */
                    glass_audio_start_playback_codec(GLASS_AUDIO_CODEC_LC3, 16000, fbytes);
                } else if (dtype == 1) { /* mg_data_type_audio_sbc */
                    glass_audio_start_playback_codec(GLASS_AUDIO_CODEC_SBC, 16000, fbytes);
                }
            } else if (buffer_size >= 1 && buffer[0] == 34) {
                if (buffer_size >= 2 && buffer[1] == 0) {
                    mgds_reset(&g_session, true); /* new proof challenge ends any prior sealed session */
                }
                mgtp_rx(&g_proof, buffer + 1, buffer_size - 1);
                if (mgtp_matched(&g_proof)) {
                    set_hud_state(HUD_STATE_CONNECTED_IDLE, "HOLD CAMERA BUTTON");
                }
            } else if (buffer_size >= 2 && buffer[0] == 63) { /* mg_command_get_settings */
                /* mgcommands.h: the answer is [get_settings, (parameter, value)...].
                 * "Clients read it [speaker_volume] with get_settings at connect". */
                uint8_t ans[32];
                uint16_t al = 0;
                bool unknown = false;
                ans[al++] = 63;
                for (uint16_t gi = 1; gi < buffer_size && al + 3 <= sizeof(ans); gi++) {
                    uint8_t prm = buffer[gi];
                    if (prm == 0) {         /* spec_version: MG_SPEC_VERSION */
                        ans[al++] = 0; ans[al++] = 1;
                    } else if (prm == 2) {  /* push_to_talk_enabled */
                        ans[al++] = 2; ans[al++] = g_ptt_enabled ? 1 : 0;
                    } else if (prm == 7) {  /* audio_codec: mg_data_type_audio_sbc */
                        ans[al++] = 7; ans[al++] = 1;
                    } else if (prm == 10) { /* speaker_volume, percent */
                        ans[al++] = 10; ans[al++] = g_speaker_volume;
                    } else if (prm == 13) { /* capture_sample_rate: 16000 Hz, u16 LE */
                        ans[al++] = 13; ans[al++] = 0x80; ans[al++] = 0x3e;
                    } else if (prm == 14) { /* capture_bitrate_kbps: frame bytes each 8 ms */
                        ans[al++] = 14; ans[al++] = GLASS_SBC_FRAME_BYTES; ans[al++] = 0;
                    } else {
                        unknown = true;
                        break;
                    }
                }
                if (al > 1) {
                    ctrl_q_push(ans, al, "get_settings answer");
                }
                if (unknown) {
                    /* [mg_command_error, cmd, mg_error_data_code, unsupported (u16 LE)] */
                    const uint8_t uerr[5] = { 25, 63, 1, 1, 0 };
                    ctrl_q_push(uerr, sizeof(uerr), "error(unsupported)");
                }
                ctrl_q_flush();
                printf("[+] MG get_settings answered (%u B, unknown=%d)\n", al, unknown ? 1 : 0);
            } else if (buffer_size >= 3 && buffer[0] == 65) { /* mg_command_set_settings */
                printf("[*] MG set_settings raw (%u B):", buffer_size);
                for (uint16_t i = 0; i < buffer_size; i++) printf(" %02x", buffer[i]);
                printf("\n");
                if (buffer[1] == 10) { /* speaker_volume */
                    g_speaker_volume = buffer[2];
                    printf("[+] MG set_settings: speaker_volume=%u\n", g_speaker_volume);
                }
                if (buffer[1] == 2) { /* push_to_talk_enabled */
                    g_ptt_enabled = (buffer[2] != 0);
                    printf("[+] MG set_settings: push_to_talk_enabled=%d\n", g_ptt_enabled ? 1 : 0);
                }
            } else if (buffer_size >= 2 && buffer[0] == 0x83) { /* mg_command_assistant_state */
                uint8_t st = buffer[1];
                printf("[+] MG assistant_state = %u\n", st);
                switch (st) {
                    case 0: set_hud_state(HUD_STATE_CONNECTED_IDLE, "READY"); break;
                    case 2: set_hud_state(HUD_STATE_THINKING, "MUSE IS THINKING"); break;
                    case 3: set_hud_state(HUD_STATE_RESPONDING, "MUSE IS SPEAKING"); break;
                    case 4: set_hud_state(HUD_STATE_DONE, "DONE"); break;
                    case 5: set_hud_state(HUD_STATE_ERROR, "ERROR"); break;
                    default: break;
                }
            } else if (buffer_size >= 2 && buffer[0] == 0x84) { /* mg_command_stream_video */
                uint8_t sub = buffer[1];
                printf("[+] MG stream_video sub=%u\n", sub);
                if (sub == 1) { /* start H.264 / VP8 */
                    uint8_t vc = (buffer_size >= 3 && buffer[2] == 2) ? GLASS_VIDEO_CODEC_VP8 : GLASS_VIDEO_CODEC_H264;
                    glass_video_start(vc);
                } else if (sub == 2) { /* stop */
                    glass_video_stop();
                } else if (sub == 3 && buffer_size > 2) { /* inline frame data */
                    glass_video_feed(buffer + 2, buffer_size - 2);
                }
            } else if (buffer_size >= 1 && buffer[0] == 0x89) { /* mg_command_session */
                printf("[*] MG session rx (%u B): sub=0x%02x\n", buffer_size, buffer_size > 1 ? buffer[1] : 0xff);
                mgds_rx(&g_session, buffer, buffer_size, now_ms());
            }
            return 0;

        case ATT_CHARACTERISTIC_5B84AFDF_3B31_4FEF_89E6_514A4A97ABB3_01_CLIENT_CONFIGURATION_HANDLE:
            g_mg_data_cccd = little_endian_read_16(buffer, 0);
            printf("[*] MG Data CCCD = 0x%04x\n", g_mg_data_cccd);
            return 0;

        case ATT_CHARACTERISTIC_5B84AFDF_3B31_4FEF_89E6_514A4A97ABB3_01_VALUE_HANDLE:
            if (!mg_owner_ok()) return 0; /* stream data only after the token proof */
            if (glass_video_is_active()) {
                glass_video_feed(buffer, buffer_size);
            } else {
                glass_audio_feed_sbc(buffer, buffer_size);
                /* Match official Muse Charm 200ms buffer_update cadence (stops uplink BLE 4.0 flooding!) */
                uint32_t now = now_ms();
                if (glass_audio_is_playing() && g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd &&
                    (g_last_buf_upd_ms == 0 || (now - g_last_buf_upd_ms) >= 200)) {
                    ctrl_q_push_buf_update(glass_audio_playback_free_bytes(),
                                           glass_audio_playback_received_bytes());
                    ctrl_q_flush();
                    g_last_buf_upd_ms = now;
                }
            }
            return 0;

        case ATT_CHARACTERISTIC_6E400003_B5A3_F393_E0A9_E50E24DCCA9E_01_CLIENT_CONFIGURATION_HANDLE:
            g_nus_tx_cccd = little_endian_read_16(buffer, 0);
            printf("[*] NUS TX CCCD = 0x%04x\n", g_nus_tx_cccd);
            return 0;

        case ATT_CHARACTERISTIC_6E400002_B5A3_F393_E0A9_E50E24DCCA9E_01_VALUE_HANDLE:
            printf("[*] NUS RX write (%u bytes): %.*s\n", buffer_size, buffer_size, (const char *)buffer);
            return 0;

        default:
            break;
    }
    return 0;
}

/* ---- BTstack HCI Event Handler ------------------------------------------ */

static void packet_handler(uint8_t packet_type, uint16_t channel, uint8_t *packet, uint16_t size) {
    (void)channel;
    (void)size;
    if (packet_type != HCI_EVENT_PACKET) return;

    switch (hci_event_packet_get_type(packet)) {
        case BTSTACK_EVENT_STATE:
            if (btstack_event_state_get_state(packet) == HCI_STATE_WORKING) {
                bd_addr_t local_addr;
                gap_local_bd_addr(local_addr);
                if (g_hci_init_log) {
                    /* Stop here: packets after this point can hold session data. */
                    hci_dump_enable_packet_log(false);
                    hci_dump_init(NULL);
                    g_hci_init_log = false;
                    printf("[*] HCI init log off\n");
                }
                printf("[+] BTstack WORKING! Local BD_ADDR: %s\n", bd_addr_to_str(local_addr));
                uint8_t batt = read_glass_battery();
                printf("[*] Battery level: %u%%\n", batt);
                glass_hud_set_battery(batt);
                glass_hud_set_state(HUD_STATE_ADVERTISING, "MuseGadget-XXXXXX");
                update_advertising();
                printf("[+] Broadcasting Muse Gadget BLE advertising!\n");
                fflush(stdout);
            }
            break;

        case HCI_EVENT_LE_META: {
            uint8_t subevt = hci_event_le_meta_get_subevent_code(packet);
            if (subevt == HCI_SUBEVENT_LE_CONNECTION_COMPLETE) {
                g_con_handle = hci_subevent_le_connection_complete_get_connection_handle(packet);
                printf("[+] BLE CONNECTED! handle=0x%04x -> requesting fast 7.5-15ms conn interval!\n", g_con_handle);
                /* Speed up BLE 4.0 playback & mic 3-4x (fixes starvation after sentence #1!) */
                gap_request_connection_parameter_update(g_con_handle, 6, 12, 0, 400);
                mgls_connected(&g_setup, now_ms());
                mgtp_reset(&g_proof);
            } else if (subevt == HCI_SUBEVENT_LE_CONNECTION_UPDATE_COMPLETE) {
                uint8_t st = hci_subevent_le_connection_update_complete_get_status(packet);
                uint16_t ci = hci_subevent_le_connection_update_complete_get_conn_interval(packet);
                uint16_t lat = hci_subevent_le_connection_update_complete_get_conn_latency(packet);
                uint16_t tmo = hci_subevent_le_connection_update_complete_get_supervision_timeout(packet);
                printf("[*] BLE conn params updated: status=%u interval=%.2fms latency=%u timeout=%ums\n",
                       st, ci * 1.25, lat, tmo * 10);
                if ((lat > 0 || ci > 16) && (glass_audio_is_playing() || glass_audio_is_capturing())) {
                    ble_request_fast_link("keep_streaming_low_latency");
                }
            }
            break;
        }

        case HCI_EVENT_DISCONNECTION_COMPLETE:
            printf("[*] BLE DISCONNECTED (reason=0x%02x)\n",
                   hci_event_disconnection_complete_get_reason(packet));
            g_con_handle = HCI_CON_HANDLE_INVALID;
            g_att_mtu = 23;
            g_tx_can_send_requested = false;
            g_setup_tx_cccd = 0;
            g_batt_cccd = 0;
            g_mg_ctrl_cccd = 0;
            g_mg_data_cccd = 0;
            g_nus_tx_cccd = 0;
            g_send_mg_status = false;
            g_mg_status_step = 0;
            mgls_disconnected(&g_setup);
            mgds_reset(&g_session, false);
            g_av_requested_open = false;
            g_av_tx_inflight = false;
            g_av_need_ident = false;
            mgtp_reset(&g_proof);
            ctrl_q_clear();
            if (glass_audio_is_capturing()) glass_audio_stop_capture();
            if (glass_audio_is_playing()) glass_audio_stop_playback();
            glass_video_stop();
            set_hud_state(HUD_STATE_ADVERTISING, "WAITING FOR MUSE");
            update_advertising();
            break;

        case ATT_EVENT_MTU_EXCHANGE_COMPLETE: {
            uint16_t mtu = att_event_mtu_exchange_complete_get_MTU(packet);
            g_att_mtu = mtu;
            printf("[*] ATT MTU exchanged: %u\n", mtu);
            mgls_mtu_changed(&g_setup, mtu);
            break;
        }

        case ATT_EVENT_CAN_SEND_NOW:
            g_tx_can_send_requested = false;
            if (g_ctrl_q_count > 0 && g_sbc_pack_len == 0) {
                ctrl_q_flush();
            }
            if (g_sbc_pack_len > 0) {
                flush_sbc_pack();
            }
            if (g_pending_stop_mic && g_sbc_pack_len == 0) {
                send_stop_and_button_up();
            }
            if (g_ctrl_q_count > 0) {
                ctrl_q_flush();
            }
            break;

        default:
            break;
    }
}

/* ---- Periodic 20ms Poll Timer ------------------------------------------- */

static void poll_timer_handler(btstack_timer_source_t *ts) {
    if (g_stop) {
        printf("\n[*] Shutting down glass_muse cleanly...\n");
        gap_advertisements_enable(0);
        if (g_con_handle != HCI_CON_HANDLE_INVALID) {
            gap_disconnect(g_con_handle);
        }
        hci_power_control(HCI_POWER_OFF);
        btstack_run_loop_trigger_exit();
        return;
    }

    uint32_t t = now_ms();
    mgls_poll(&g_setup, t);
    if (mgds_busy(&g_session)) {
        mgds_poll(&g_session, t);
    }
    if (!g_av_requested_open && !g_av_synced_once && g_con_handle != HCI_CON_HANDLE_INVALID &&
        g_session.state == MGDS_STATE_OPEN && !mgds_busy(&g_session)) {
        g_av_requested_open = true;
        printf("[+] Avatar Sync: requesting VM session open_request(1)...\n");
        mgds_open_request(&g_session, true);
    }
    if (g_av_need_ident && !g_av_tx_inflight && mgds_ready(&g_session)) {
        g_av_need_ident = false;
        struct stat st1, st2;
        if (stat(AVATAR_IDLE_MP4_PATH, &st1) == 0 && st1.st_size > 10000 &&
            stat(AVATAR_WORK_MP4_PATH, &st2) == 0 && st2.st_size > 10000) {
            printf("[*] Avatar Sync: cached idle.mp4 (%ld B) & working.mp4 (%ld B) already present, skipping BLE download!\n",
                   (long)st1.st_size, (long)st2.st_size);
            g_av_synced_once = true;
        } else {
            avatar_send_request(AVATAR_STREAM_ID, "/api/gadget/identity");
        }
    }

    uint32_t shown = mgls_prompt_seq(&g_setup);
    if (shown == 0) {
        g_up_sample = 0;
    } else if (shown != g_prompt_shown && !g_btn_pressed) {
        g_up_sample = shown;
    }
    g_prompt_shown = shown;

    poll_glass_button();

    if (g_send_mg_status && g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd) {
        if (g_mg_status_step == 0) {
            const uint8_t pkt_type[2] = { 8, 0 }; /* change_data_type: none */
            if (att_server_notify(g_con_handle,
                    ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                    pkt_type, sizeof(pkt_type)) == ERROR_CODE_SUCCESS) {
                printf("[+] MG Control notify: change_data_type(none)\n");
                g_mg_status_step = 1;
            }
        } else if (g_mg_status_step == 1) {
            const uint8_t pkt_feat[] = { 16, 1, 2, 8, 10, 11, 16, 29, 34, 65, 0x83, 0x84, 0x89 };
            if (att_server_notify(g_con_handle,
                    ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                    pkt_feat, sizeof(pkt_feat)) == ERROR_CODE_SUCCESS) {
                printf("[+] MG Control notify: supported_features (full Muse Charm + session/video)\n");
                g_mg_status_step = 2;
            }
        } else if (g_mg_status_step == 2) {
            /* Official mgcommands.h sub-feature declaration for mg_command_session (0x89) */
            const uint8_t pkt_sub[] = { 16, 0xFE, 0x89, MGDS_CAPS };
            if (att_server_notify(g_con_handle,
                    ATT_CHARACTERISTIC_732CE4AB_9F36_4F11_9147_0BAC4FCE97C4_01_VALUE_HANDLE,
                    pkt_sub, sizeof(pkt_sub)) == ERROR_CODE_SUCCESS) {
                printf("[+] MG Control notify: session caps=0x%02x\n", MGDS_CAPS);
                g_send_mg_status = false;
                g_mg_status_step = 0;
            }
        }
    }

    if (glass_audio_is_playing() && g_con_handle != HCI_CON_HANDLE_INVALID && g_mg_ctrl_cccd &&
        (t - g_last_buf_upd_ms >= 150)) {
        g_last_buf_upd_ms = t;
        ctrl_q_push_buf_update(glass_audio_playback_free_bytes(),
                               glass_audio_playback_received_bytes());
        ctrl_q_flush();
    }

    glass_audio_poll_capture();
    if (glass_audio_is_capturing() && glass_audio_vad_should_stop(t)) {
        stop_mic_streaming();
    }
    if (g_ctrl_q_count > 0 && g_sbc_pack_len == 0) {
        ctrl_q_flush();
    }
    if (g_sbc_pack_len > 0 && (g_sbc_pack_len >= 210 || g_pending_stop_mic || (now_ms() - g_sbc_pack_last_ms > 50))) {
        flush_sbc_pack();
    }
    if (g_pending_stop_mic && g_sbc_pack_len == 0) {
        send_stop_and_button_up();
    }
    if (g_ctrl_q_count > 0) {
        ctrl_q_flush();
    }

    {
        uint32_t now = now_ms();
        if (now - g_last_udp_ms > 500) {
            g_last_udp_ms = now;
            udp_send_state();
        }
    }

    /* Always auto-recover transient states so MuseAvatar.apk never sticks */
    if (g_current_hud_state == HUD_STATE_LISTENING && (t - g_state_since_ms > 10000)) {
        set_hud_state(HUD_STATE_THINKING, "WAITING FOR MUSE");
    } else if (g_current_hud_state == HUD_STATE_THINKING && (t - g_state_since_ms > 8000)) {
        set_hud_state(HUD_STATE_CONNECTED_IDLE, "HOLD CAMERA BUTTON");
    } else if ((g_current_hud_state == HUD_STATE_DONE || g_current_hud_state == HUD_STATE_ERROR ||
                (int)g_current_hud_state == 8) &&
               (t - g_state_since_ms > 3000) && g_con_handle != HCI_CON_HANDLE_INVALID) {
        set_hud_state(HUD_STATE_CONNECTED_IDLE, "HOLD CAMERA BUTTON");
    }

    if (g_hud_enabled) {
        if (t - g_last_batt_ms > 5000) {
            g_last_batt_ms = t;
            glass_hud_set_battery(read_glass_battery());
        }
        glass_hud_render_tick(t);
    }

    btstack_run_loop_set_timer(ts, 10);
    btstack_run_loop_add_timer(ts);
}

/* ---- Main --------------------------------------------------------------- */

int main(int argc, char **argv) {
    bool do_rfkill = true;
    bool load_hcd = false;
    int run_seconds = 0;

    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-rfkill") == 0) {
            do_rfkill = false;
        } else if (strcmp(argv[i], "--load-hcd") == 0) {
            load_hcd = true;
        } else if (strcmp(argv[i], "--hci-init-log") == 0) {
            g_hci_init_log = true;
        } else if (strcmp(argv[i], "--no-hud") == 0) {
            g_hud_enabled = false;
        } else if (strcmp(argv[i], "--sdk-token") == 0 && i + 1 < argc) {
            strncpy(g_sdk_token, argv[++i], sizeof(g_sdk_token) - 1);
        } else if (strcmp(argv[i], "--sdk-token-file") == 0 && i + 1 < argc) {
            /* Read the token from a file, then delete the file. The token is
             * then not in the process arguments (ps, /proc/<pid>/cmdline). */
            const char *tok_path = argv[++i];
            FILE *tf = fopen(tok_path, "r");
            if (tf) {
                if (fgets(g_sdk_token, sizeof(g_sdk_token), tf)) {
                    g_sdk_token[strcspn(g_sdk_token, "\r\n")] = '\0';
                }
                fclose(tf);
            } else {
                perror("[-] --sdk-token-file: open failed");
            }
            unlink(tok_path);
        } else if (strcmp(argv[i], "--dump-uplink") == 0 && i + 1 < argc) {
            /* Records: uint16 LE length, then the bytes of one Data notification. */
            g_uplink_dump_fd = open(argv[++i], O_WRONLY | O_CREAT | O_TRUNC, 0600);
            printf("[*] Uplink dump %s\n", g_uplink_dump_fd >= 0 ? "on" : "FAILED to open");
        } else if (strcmp(argv[i], "--mic-gain") == 0 && i + 1 < argc) {
            /* A unit with a quiet microphone path needs more than the default 6. */
            glass_audio_set_mic_gain(atoi(argv[++i]));
        } else if (strcmp(argv[i], "--no-avatar-sync") == 0) {
            /* Skip the avatar download. It sends megabytes through the
             * device session and uses the BLE link that the voice needs. */
            g_av_synced_once = true;
        } else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
            run_seconds = atoi(argv[++i]);
        }
    }

    signal(SIGINT, on_signal);
    signal(SIGTERM, on_signal);
    signal(SIGALRM, on_signal);

    load_glass_bdaddr();
    g_is_set_up = creds_exist();
    if (g_is_set_up) {
        load_creds_k();
    }
    mgtp_init(&g_proof, &g_mgtp_plat);
    mgds_init(&g_session, &g_mgds_port);
    mgds_data_attach(&g_session, g_ds_rx_buf, sizeof(g_ds_rx_buf));

    printf("=== glass_muse: Google Glass BCM4330 -> Muse Gadget BLE ===\n");
    printf("[*] BD_ADDR: %02x:%02x:%02x:%02x:%02x:%02x | set_up=%d | sdk_token=%s\n",
           g_bdaddr[0], g_bdaddr[1], g_bdaddr[2], g_bdaddr[3], g_bdaddr[4], g_bdaddr[5],
           g_is_set_up ? 1 : 0, g_sdk_token[0] ? "(set)" : "(none)");

    if (do_rfkill) {
        printf("[*] Power-cycling %s ...\n", GLASS_RFKILL_PATH);
        rfkill_cycle();
    }

    g_btn_fd = open(GLASS_BTN_PATH, O_RDONLY | O_NONBLOCK);
    if (g_btn_fd >= 0) {
        if (ioctl(g_btn_fd, EVIOCGRAB, 1) == 0) {
            printf("[+] Camera button grabbed exclusively (%s) — native Glass camera won't hijack PTT!\n", GLASS_BTN_PATH);
        } else {
            printf("[*] Camera button input opened: %s (EVIOCGRAB failed: %s)\n", GLASS_BTN_PATH, strerror(errno));
        }
    } else {
        printf("[!] Warning: could not open %s (%s)\n", GLASS_BTN_PATH, strerror(errno));
    }

    int init_rc = mgls_init(&g_setup, &g_mgls_cfg);
    if (init_rc != MGLS_OK) {
        fprintf(stderr, "[-] mgls_init failed: %d\n", init_rc);
        return 1;
    }
    printf("[+] mgls_init OK (workspace=%zu bytes, state=%zu bytes)\n",
           sizeof(g_ws), sizeof(g_setup));

    btstack_memory_init();
    if (g_hci_init_log) {
        /* Debug: print each HCI packet of the controller start to stdout. */
        hci_dump_init(hci_dump_posix_stdout_get_instance());
        printf("[*] HCI init log on\n");
    }
    btstack_run_loop_init(btstack_run_loop_posix_get_instance());

    memset(&g_uart_cfg, 0, sizeof(g_uart_cfg));
    g_uart_cfg.type = HCI_TRANSPORT_CONFIG_UART;
    g_uart_cfg.baudrate_init = 115200;
    g_uart_cfg.baudrate_main = 921600; /* 8x UART speedup eliminates BLE relay audio bottleneck! */
    g_uart_cfg.flowcontrol = 1;
    g_uart_cfg.device_name = GLASS_UART_DEV;

    const btstack_uart_t *uart_driver = btstack_uart_posix_instance();
    const hci_transport_t *transport = hci_transport_h4_instance_for_uart(uart_driver);
    hci_init(transport, &g_uart_cfg);
    hci_set_bd_addr(g_bdaddr);

    hci_set_chipset(btstack_chipset_bcm_instance());
    if (load_hcd && access(GLASS_FW_HCD_PATH, R_OK) == 0) {
        printf("[*] Loading BCM4330 firmware: %s\n", GLASS_FW_HCD_PATH);
        btstack_chipset_bcm_set_hcd_file_path(GLASS_FW_HCD_PATH);
    } else {
        printf("[*] BCM4330 ROM BT 4.0 mode @ 921600 baud (8x speedup!)\n");
    }

    g_hci_cb.callback = &packet_handler;
    hci_add_event_handler(&g_hci_cb);

    l2cap_init();
    sm_init();
    sm_set_io_capabilities(IO_CAPABILITY_NO_INPUT_NO_OUTPUT);
    att_server_init(profile_data, att_read_callback, att_write_callback);
    att_server_register_packet_handler(packet_handler);

    g_poll_timer.process = &poll_timer_handler;
    btstack_run_loop_set_timer(&g_poll_timer, 20);
    btstack_run_loop_add_timer(&g_poll_timer);

    if (run_seconds > 0) {
        printf("[*] Auto-stop timeout set to %d sec\n", run_seconds);
        alarm((unsigned int)run_seconds);
    }

    glass_audio_init();
    glass_video_init();

    {
        uint32_t now = now_ms();
        if (now - g_last_udp_ms > 500) {
            g_last_udp_ms = now;
            udp_send_state();
        }
    }

    if (g_hud_enabled) {
        if (glass_hud_init() == 0) {
            glass_hud_set_battery(read_glass_battery());
            glass_hud_set_state(HUD_STATE_ADVERTISING, "STARTING BLE...");
            glass_hud_render_tick(now_ms());
        } else {
            g_hud_enabled = false;
        }
    }

    hci_power_control(HCI_POWER_ON);
    btstack_run_loop_execute();

    glass_video_close();
    glass_audio_close();
    if (g_hud_enabled) glass_hud_close();
    if (g_btn_fd >= 0) {
        ioctl(g_btn_fd, EVIOCGRAB, 0);
        close(g_btn_fd);
    }
    printf("[*] glass_muse exited cleanly.\n");
    return 0;
}
