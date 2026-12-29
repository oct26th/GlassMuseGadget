#ifndef GLASS_AUDIO_H
#define GLASS_AUDIO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Audio codec IDs matching mgcommands.h */
#define GLASS_AUDIO_CODEC_SBC 1
#define GLASS_AUDIO_CODEC_LC3 2

/* Callback invoked with each encoded audio frame (SBC or LC3). */
typedef void (*glass_audio_sbc_cb_t)(const uint8_t *frame, size_t len);

/* Initialize SBC (xplat/libsbc) and LC3 (xplat/lc3fx) codec engines. */
int glass_audio_init(void);
void glass_audio_close(void);

/* Capture (Push-to-Talk microphone -> SBC/LC3 frames). */
int glass_audio_start_capture(glass_audio_sbc_cb_t cb);
int glass_audio_start_capture_codec(uint8_t codec, glass_audio_sbc_cb_t cb);
/* SBC capture: 16 kHz mono, 16 blocks, 8 subbands, loudness allocation.
 * Bitpool 26 gives 60-byte frames each 8 ms (60 kb/s). This is the default of
 * the official gadget firmware (zephyr/Kconfig.mg MG_SBC_BITPOOL, esp32
 * mg_config.h). Build with -DGLASS_SBC_BITPOOL=14 for 36-byte frames. */
#ifndef GLASS_SBC_BITPOOL
#define GLASS_SBC_BITPOOL 26
#endif
#define GLASS_SBC_FRAME_BYTES (8 + 2 * GLASS_SBC_BITPOOL)

void glass_audio_stop_capture(void);
void glass_audio_poll_capture(void);
bool glass_audio_is_capturing(void);
bool glass_audio_vad_should_stop(uint32_t now_ms);
/* Linear gain on the raw microphone samples, 1 to 200. Default 6. */
void glass_audio_set_mic_gain(int gain);

/* Playback (SBC or LC3 frames from Muse -> UDP 49998 48kHz AudioTrack). */
int glass_audio_start_playback(uint32_t sample_rate_hz);
int glass_audio_start_playback_codec(uint8_t codec, uint32_t sample_rate_hz, uint16_t frame_bytes);
void glass_audio_feed_sbc(const uint8_t *data, size_t len);
void glass_audio_stop_playback(void);
void glass_audio_flush_playback(void);
uint32_t glass_audio_playback_free_bytes(void);
uint32_t glass_audio_playback_received_bytes(void);
bool glass_audio_is_playing(void);
uint8_t glass_audio_playback_codec(void);

/* Subtle bone-conduction confirmation tone (non-blocking fallback if device busy). */
void glass_audio_beep(int freq_hz, int duration_ms);

#endif
