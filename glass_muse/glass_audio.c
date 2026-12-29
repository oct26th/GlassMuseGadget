/*
 * glass_audio.c: Direct Linux ALSA mic capture (/dev/snd/pcmC0D2c)
 * + Meta/Google official xplat/libsbc encoder & decoder
 * + zero-lag UDP stream to MuseAvatar.apk 48kHz AudioTrack (127.0.0.1:49998).
 *
 * Matches mgcommands.h audio_sbc contract:
 *   16 kHz, mono, 16 blocks, 8 subbands, loudness allocation, standard 0x9C frames.
 */

#include "glass_audio.h"

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <sound/asound.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#include "lc3.h"
#include "sbc.h"

#define GLASS_PCM_RATE       16000
/* GLASS_SBC_BITPOOL is in glass_audio.h. */
#define GLASS_LC3_DT_US      10000
#define GLASS_LC3_FRAME_BYTES 40 /* 32 kbps @ 16kHz 10ms */
#define GLASS_LC3_SAMPLES    160
#define GLASS_PLAY_BUF_CAP   32768

static int g_cap_fd = -1;
static bool g_capturing = false;
static bool g_playing = false;
static uint8_t g_cap_codec = GLASS_AUDIO_CODEC_SBC;
static uint8_t g_play_codec = GLASS_AUDIO_CODEC_SBC;
static uint16_t g_play_lc3_fbytes = GLASS_LC3_FRAME_BYTES;
static uint32_t g_play_rx_bytes = 0;

static glass_audio_sbc_cb_t g_sbc_cb = NULL;
static sbc_t g_sbc_enc;
static sbc_t g_sbc_dec;
static struct sbc_frame g_enc_fmt;

static lc3_encoder_mem_16k_t g_lc3_enc_mem;
static lc3_decoder_mem_16k_t g_lc3_dec_mem;
static lc3_encoder_t g_lc3_enc = NULL;
static lc3_decoder_t g_lc3_dec = NULL;

static int16_t g_cap_accum[GLASS_LC3_SAMPLES]; /* >= SBC_MAX_SAMPLES(128) */
static int g_cap_accum_len = 0;
static int g_cap_channels = 1;
static uint32_t g_cap_frames_total = 0;
static uint32_t g_cap_sbc_sent = 0;
static int g_cap_peak = 0;
static int g_mic_gain = 6; /* linear gain on the raw capture samples */
static int g_cap_chunk_peak = 0;
static uint32_t g_cap_start_ms = 0;
static uint32_t g_cap_last_voice_ms = 0;
static bool g_cap_speech_seen = false;

static uint32_t audio_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint32_t)(ts.tv_sec * 1000ULL + ts.tv_nsec / 1000000ULL);
}

/* Streaming SBC reassembly buffer for decoding arbitrary GATT write sizes */
static uint8_t g_dec_buf[2048];
static size_t g_dec_len = 0;
static bool g_logged_dec_fmt = false;
static uint32_t g_play_start_ms = 0;
static int g_pcm_udp_fd = -1;
static struct sockaddr_in g_pcm_udp_addr;

/* Batch decoded 16kHz PCM into ~40ms chunks (640 samples = 1280B) to cut UDP/GC overhead 5-8x */
#define PCM_TX_BATCH_SAMPLES 640
static int16_t g_pcm_tx_buf[PCM_TX_BATCH_SAMPLES];
static int g_pcm_tx_len = 0;

/* ---- UDP stream to MuseAvatar.apk 48kHz AudioTrack ---------------------- */

static void udp_flush_pcm(void) {
    if (g_pcm_tx_len <= 0) return;
    if (g_pcm_udp_fd < 0) {
        g_pcm_udp_fd = socket(AF_INET, SOCK_DGRAM, 0);
        memset(&g_pcm_udp_addr, 0, sizeof(g_pcm_udp_addr));
        g_pcm_udp_addr.sin_family = AF_INET;
        g_pcm_udp_addr.sin_port = htons(49998);
        g_pcm_udp_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    }
    if (g_pcm_udp_fd >= 0) {
        sendto(g_pcm_udp_fd, g_pcm_tx_buf, (size_t)g_pcm_tx_len * 2, 0,
               (struct sockaddr *)&g_pcm_udp_addr, sizeof(g_pcm_udp_addr));
    }
    g_pcm_tx_len = 0;
}

static void udp_send_pcm(const int16_t *pcm, int samples) {
    for (int i = 0; i < samples; i++) {
        g_pcm_tx_buf[g_pcm_tx_len++] = pcm[i];
        if (g_pcm_tx_len >= PCM_TX_BATCH_SAMPLES) {
            udp_flush_pcm();
        }
    }
}

/* ---- Minimal ALSA ioctl capture helper ---------------------------------- */

static void alsa_mask_set(struct snd_mask *m, unsigned int bit) {
    m->bits[bit / 32] |= (1u << (bit % 32));
}

static void alsa_interval_set(struct snd_interval *i, unsigned int min, unsigned int max) {
    memset(i, 0, sizeof(*i));
    i->min = min;
    i->max = max;
    i->integer = 1;
}

static int alsa_open_capture(const char *dev, int rate, int *out_channels) {
    int fd = open(dev, O_RDWR | O_NONBLOCK);
    if (fd < 0) return -1;

    int ch_tries[2] = { 1, 2 };
    for (int ci = 0; ci < 2; ci++) {
        int ch = ch_tries[ci];
        struct snd_pcm_hw_params p;
        memset(&p, 0, sizeof(p));
        for (int k = 0; k < SNDRV_PCM_HW_PARAM_LAST_MASK + 1; k++)
            memset(&p.masks[k], 0xff, sizeof(p.masks[k]));
        for (int k = 0; k < SNDRV_PCM_HW_PARAM_LAST_INTERVAL - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL + 1; k++) {
            p.intervals[k].min = 0;
            p.intervals[k].max = ~0u;
        }
        p.rmask = ~0u;
        memset(&p.masks[SNDRV_PCM_HW_PARAM_ACCESS], 0, sizeof(struct snd_mask));
        alsa_mask_set(&p.masks[SNDRV_PCM_HW_PARAM_ACCESS], SNDRV_PCM_ACCESS_RW_INTERLEAVED);
        memset(&p.masks[SNDRV_PCM_HW_PARAM_FORMAT], 0, sizeof(struct snd_mask));
        alsa_mask_set(&p.masks[SNDRV_PCM_HW_PARAM_FORMAT], SNDRV_PCM_FORMAT_S16_LE);
        alsa_interval_set(&p.intervals[SNDRV_PCM_HW_PARAM_CHANNELS - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL],
                          (unsigned int)ch, (unsigned int)ch);
        alsa_interval_set(&p.intervals[SNDRV_PCM_HW_PARAM_RATE - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL],
                          (unsigned int)rate, (unsigned int)rate);
        alsa_interval_set(&p.intervals[SNDRV_PCM_HW_PARAM_PERIOD_SIZE - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL],
                          256, 1024);
        alsa_interval_set(&p.intervals[SNDRV_PCM_HW_PARAM_PERIODS - SNDRV_PCM_HW_PARAM_FIRST_INTERVAL],
                          2, 8);

        if (ioctl(fd, SNDRV_PCM_IOCTL_HW_PARAMS, &p) == 0) {
            struct snd_pcm_sw_params sw;
            memset(&sw, 0, sizeof(sw));
            sw.period_step = 1;
            sw.avail_min = 128;
            sw.start_threshold = 1;
            sw.stop_threshold = 32768;
            ioctl(fd, SNDRV_PCM_IOCTL_SW_PARAMS, &sw);
            ioctl(fd, SNDRV_PCM_IOCTL_PREPARE);
            ioctl(fd, SNDRV_PCM_IOCTL_START);
            *out_channels = ch;
            printf("[+] ALSA capture open OK: %s (%d Hz, %d ch)\n", dev, rate, ch);
            return fd;
        }
    }
    close(fd);
    return -1;
}

/* ---- Public API --------------------------------------------------------- */

int glass_audio_init(void) {
    sbc_reset(&g_sbc_enc);
    sbc_reset(&g_sbc_dec);

    memset(&g_enc_fmt, 0, sizeof(g_enc_fmt));
    g_enc_fmt.msbc = false;
    g_enc_fmt.freq = SBC_FREQ_16K;
    g_enc_fmt.mode = SBC_MODE_MONO;
    g_enc_fmt.bam = SBC_BAM_LOUDNESS;
    g_enc_fmt.nblocks = 16;
    g_enc_fmt.nsubbands = 8;
    g_enc_fmt.bitpool = GLASS_SBC_BITPOOL;

    g_lc3_enc = lc3_setup_encoder(GLASS_LC3_DT_US, GLASS_PCM_RATE, 0, &g_lc3_enc_mem);
    g_lc3_dec = lc3_setup_decoder(GLASS_LC3_DT_US, GLASS_PCM_RATE, 0, &g_lc3_dec_mem);

    printf("[+] glass_audio initialized (libsbc 16kHz bitpool=%d/%uB + lc3fx 16kHz 10ms/%dB enc=%d dec=%d)\n",
           GLASS_SBC_BITPOOL, sbc_get_frame_size(&g_enc_fmt),
           GLASS_LC3_FRAME_BYTES, g_lc3_enc ? 1 : 0, g_lc3_dec ? 1 : 0);
    return 0;
}

void glass_audio_close(void) {
    glass_audio_stop_capture();
    glass_audio_stop_playback();
}

int glass_audio_start_capture(glass_audio_sbc_cb_t cb) {
    return glass_audio_start_capture_codec(GLASS_AUDIO_CODEC_SBC, cb);
}

int glass_audio_start_capture_codec(uint8_t codec, glass_audio_sbc_cb_t cb) {
    g_cap_codec = (codec == GLASS_AUDIO_CODEC_LC3 && g_lc3_enc) ? GLASS_AUDIO_CODEC_LC3 : GLASS_AUDIO_CODEC_SBC;
    g_sbc_cb = cb;
    g_cap_accum_len = 0;
    g_cap_frames_total = 0;
    g_cap_sbc_sent = 0;
    g_cap_peak = 0;
    g_cap_chunk_peak = 0;
    g_cap_start_ms = audio_now_ms();
    g_cap_last_voice_ms = g_cap_start_ms;
    g_cap_speech_seen = false;
    sbc_reset(&g_sbc_enc);
    if (g_cap_codec == GLASS_AUDIO_CODEC_LC3) {
        g_lc3_enc = lc3_setup_encoder(GLASS_LC3_DT_US, GLASS_PCM_RATE, 0, &g_lc3_enc_mem);
    }

    if (g_cap_fd >= 0) {
        close(g_cap_fd);
        g_cap_fd = -1;
    }

    const char *devs[] = { "/dev/snd/pcmC0D2c", "/dev/snd/pcmC0D1c", "/dev/snd/pcmC0D0c" };
    for (size_t i = 0; i < sizeof(devs) / sizeof(devs[0]); i++) {
        g_cap_fd = alsa_open_capture(devs[i], GLASS_PCM_RATE, &g_cap_channels);
        if (g_cap_fd >= 0) break;
    }
    if (g_cap_fd < 0) {
        printf("[!] ALSA capture open failed\n");
        g_capturing = false;
        return -1;
    }
    g_capturing = true;
    return 0;
}

void glass_audio_stop_capture(void) {
    if (g_capturing) {
        printf("[*] Mic capture summary: %u PCM frames, peak=%d, %u %s frames sent\n",
               g_cap_frames_total, g_cap_peak, g_cap_sbc_sent,
               g_cap_codec == GLASS_AUDIO_CODEC_LC3 ? "LC3" : "SBC");
    }
    g_capturing = false;
    g_sbc_cb = NULL;
    g_cap_accum_len = 0;
    if (g_cap_fd >= 0) {
        ioctl(g_cap_fd, SNDRV_PCM_IOCTL_DROP);
        close(g_cap_fd);
        g_cap_fd = -1;
    }
}

bool glass_audio_is_capturing(void) {
    return g_capturing;
}

void glass_audio_set_mic_gain(int gain) {
    if (gain < 1) gain = 1;
    if (gain > 200) gain = 200;
    g_mic_gain = gain;
    printf("[*] Mic gain set to %dx\n", g_mic_gain);
}

bool glass_audio_vad_should_stop(uint32_t now_ms) {
    (void)now_ms; /* always use same CLOCK_MONOTONIC source as g_cap_start_ms */
    if (!g_capturing) return false;
    uint32_t now = audio_now_ms();
    uint32_t elapsed = now - g_cap_start_ms;
    if (elapsed > 12000) {
        printf("[*] VAD: 12s safety cap -> auto stop (%u ms)\n", elapsed);
        return true;
    }
    if (elapsed < 1200) return false; /* minimum 1.2s listening grace */
    if (g_cap_speech_seen && (now - g_cap_last_voice_ms) >= 1300) {
        printf("[+] VAD: 1.3s silence after speech -> auto stop (%u ms)\n", elapsed);
        return true;
    }
    if (!g_cap_speech_seen && elapsed >= 5000) {
        printf("[*] VAD: no speech for 5s -> auto stop\n");
        return true;
    }
    return false;
}

void glass_audio_poll_capture(void) {
    if (!g_capturing || g_cap_fd < 0) return;

    int16_t raw[512];
    struct snd_xferi x;
    memset(&x, 0, sizeof(x));
    x.buf = raw;
    x.frames = 128;

    if (ioctl(g_cap_fd, SNDRV_PCM_IOCTL_READI_FRAMES, &x) < 0) {
        if (errno == EPIPE) {
            ioctl(g_cap_fd, SNDRV_PCM_IOCTL_PREPARE);
            ioctl(g_cap_fd, SNDRV_PCM_IOCTL_START);
        }
        return;
    }

    unsigned fsz = (g_cap_codec == GLASS_AUDIO_CODEC_LC3) ? GLASS_LC3_FRAME_BYTES : sbc_get_frame_size(&g_enc_fmt);
    int need = (g_cap_codec == GLASS_AUDIO_CODEC_LC3) ? GLASS_LC3_SAMPLES : SBC_MAX_SAMPLES;
    int frames = (int)x.result;
    g_cap_frames_total += (uint32_t)frames;
    int cpeak = 0;
    for (int i = 0; i < frames; i++) {
        int32_t boosted = (int32_t)raw[i * g_cap_channels] * g_mic_gain;
        if (boosted > 32767) boosted = 32767;
        else if (boosted < -32768) boosted = -32768;
        int16_t s = (int16_t)boosted;
        int a = (s < 0) ? -s : s;
        if (a > g_cap_peak) g_cap_peak = a;
        if (a > cpeak) cpeak = a;
        g_cap_accum[g_cap_accum_len++] = s;
        if (g_cap_accum_len >= need) {
            uint8_t enc_out[128];
            int rc = -1;
            if (g_cap_codec == GLASS_AUDIO_CODEC_LC3 && g_lc3_enc) {
                rc = lc3_encode(g_lc3_enc, LC3_PCM_FORMAT_S16, g_cap_accum, 1, (int)fsz, enc_out);
            } else {
                rc = sbc_encode(&g_sbc_enc, g_cap_accum, 1, NULL, 0, &g_enc_fmt, enc_out, fsz);
            }
            if (rc == 0) {
                g_cap_sbc_sent++;
                if (g_sbc_cb) g_sbc_cb(enc_out, fsz);
            }
            g_cap_accum_len = 0;
        }
    }
    g_cap_chunk_peak = cpeak;
    /* Voice threshold: 2200 at the default gain 6, scaled with the gain. */
    if (cpeak > (2200 * g_mic_gain) / 6) {
        g_cap_speech_seen = true;
        g_cap_last_voice_ms = audio_now_ms();
    }
}

int glass_audio_start_playback(uint32_t sample_rate_hz) {
    return glass_audio_start_playback_codec(GLASS_AUDIO_CODEC_SBC, sample_rate_hz, 0);
}

int glass_audio_start_playback_codec(uint8_t codec, uint32_t sample_rate_hz, uint16_t frame_bytes) {
    (void)sample_rate_hz;
    g_play_codec = (codec == GLASS_AUDIO_CODEC_LC3 && g_lc3_dec) ? GLASS_AUDIO_CODEC_LC3 : GLASS_AUDIO_CODEC_SBC;
    g_play_lc3_fbytes = (frame_bytes >= LC3_MIN_FRAME_BYTES && frame_bytes <= LC3_MAX_FRAME_BYTES)
                        ? frame_bytes : GLASS_LC3_FRAME_BYTES;
    g_play_rx_bytes = 0;
    g_dec_len = 0;
    g_logged_dec_fmt = false;
    sbc_reset(&g_sbc_dec);
    if (g_play_codec == GLASS_AUDIO_CODEC_LC3) {
        g_lc3_dec = lc3_setup_decoder(GLASS_LC3_DT_US, GLASS_PCM_RATE, 0, &g_lc3_dec_mem);
    }
    g_playing = true;
    return 0;
}

void glass_audio_feed_sbc(const uint8_t *data, size_t len) {
    if (g_play_rx_bytes == 0 && len > 0) {
        g_play_start_ms = audio_now_ms();
        g_pcm_tx_len = 0;
        printf("[+] First playback chunk: %zu bytes, codec=%s, b0=0x%02x\n",
               len, g_play_codec == GLASS_AUDIO_CODEC_LC3 ? "lc3fx" : "libsbc", data[0]);
    }
    g_play_rx_bytes += (uint32_t)len;
    if (!g_playing || len == 0) return;

    if (g_dec_len + len <= sizeof(g_dec_buf)) {
        memcpy(g_dec_buf + g_dec_len, data, len);
        g_dec_len += len;
    }

    size_t pos = 0;
    if (g_play_codec == GLASS_AUDIO_CODEC_LC3 && g_lc3_dec) {
        size_t fsz = g_play_lc3_fbytes;
        while (pos + fsz <= g_dec_len) {
            int16_t pcm[GLASS_LC3_SAMPLES];
            if (lc3_decode(g_lc3_dec, g_dec_buf + pos, (int)fsz, LC3_PCM_FORMAT_S16, pcm, 1) >= 0) {
                if (!g_logged_dec_fmt) {
                    g_logged_dec_fmt = true;
                    printf("[+] lc3fx decoded: 16000 Hz, 10 ms (%d samples), frame=%zu B\n",
                           GLASS_LC3_SAMPLES, fsz);
                }
                udp_send_pcm(pcm, GLASS_LC3_SAMPLES);
            }
            pos += fsz;
        }
    } else {
        while (pos + SBC_PROBE_SIZE <= g_dec_len) {
            if (g_dec_buf[pos] != 0x9c) {
                pos++;
                continue;
            }
            struct sbc_frame f;
            if (sbc_probe(g_dec_buf + pos, &f) != 0) {
                pos++;
                continue;
            }
            unsigned fsz = sbc_get_frame_size(&f);
            if (fsz == 0 || fsz > 512) {
                pos++;
                continue;
            }
            if (pos + fsz > g_dec_len) {
                break; /* wait for rest of frame */
            }

            int16_t pcml[SBC_MAX_SAMPLES];
            int16_t pcmr[SBC_MAX_SAMPLES];
            if (sbc_decode(&g_sbc_dec, g_dec_buf + pos, fsz, &f, pcml, 1, pcmr, 1) == 0) {
                int nsamples = f.nblocks * f.nsubbands;
                if (!g_logged_dec_fmt) {
                    g_logged_dec_fmt = true;
                    printf("[+] libsbc decoded: %d Hz, %d blocks, %d subbands, bitpool=%d, frame=%u B\n",
                           sbc_get_freq_hz(f.freq), f.nblocks, f.nsubbands, f.bitpool, fsz);
                }
                udp_send_pcm(pcml, nsamples);
            }
            pos += fsz;
        }
    }

    if (pos > 0) {
        g_dec_len -= pos;
        if (g_dec_len > 0) {
            memmove(g_dec_buf, g_dec_buf + pos, g_dec_len);
        }
    }
}

void glass_audio_stop_playback(void) {
    udp_flush_pcm();
    if (g_playing && g_play_rx_bytes > 0) {
        uint32_t dt = audio_now_ms() - g_play_start_ms;
        uint32_t bps = (dt > 0) ? (uint32_t)(((uint64_t)g_play_rx_bytes * 1000ULL) / dt) : 0;
        printf("[*] Playback throughput: %u B in %u ms (%u B/s, %.1f kbps)\n",
               g_play_rx_bytes, dt, bps, (double)bps * 8.0 / 1000.0);
    }
    g_playing = false;
    g_dec_len = 0;
}

void glass_audio_flush_playback(void) {
    udp_flush_pcm();
    g_dec_len = 0;
    sbc_reset(&g_sbc_dec);
    if (g_play_codec == GLASS_AUDIO_CODEC_LC3) {
        g_lc3_dec = lc3_setup_decoder(GLASS_LC3_DT_US, GLASS_PCM_RATE, 0, &g_lc3_dec_mem);
    }
}

uint32_t glass_audio_playback_free_bytes(void) {
    return GLASS_PLAY_BUF_CAP;
}

uint32_t glass_audio_playback_received_bytes(void) {
    return g_play_rx_bytes;
}

bool glass_audio_is_playing(void) {
    return g_playing;
}

uint8_t glass_audio_playback_codec(void) {
    return g_play_codec;
}
