package com.glasshack.muse;

import android.app.Activity;
import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.RadialGradient;
import android.graphics.RectF;
import android.graphics.Shader;
import android.graphics.Typeface;
import android.hardware.Sensor;
import android.hardware.SensorEvent;
import android.hardware.SensorEventListener;
import android.hardware.SensorManager;
import android.media.AudioFormat;
import android.media.AudioManager;
import android.media.AudioTrack;
import android.media.MediaPlayer;
import android.os.Bundle;
import android.os.PowerManager;
import android.os.Process;
import android.view.KeyEvent;
import android.graphics.SurfaceTexture;
import android.view.MotionEvent;
import android.view.Surface;
import android.view.TextureView;
import android.view.View;
import android.view.WindowManager;
import android.widget.FrameLayout;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.net.SocketTimeoutException;
import java.nio.ByteBuffer;

public class AvatarActivity extends Activity implements SensorEventListener {
    private static final int STATE_ADVERTISING = 0;
    private static final int STATE_CONFIRM = 1;
    private static final int STATE_IDLE = 2;
    private static final int STATE_LISTENING = 3;
    private static final int STATE_THINKING = 4;
    private static final int STATE_RESPONDING = 5;
    private static final int STATE_DONE = 6;
    private static final int STATE_ERROR = 7;
    private static final int STATE_CAMERA = 8;

    private volatile int mState = STATE_ADVERTISING;
    private volatile int mBatt = 100;
    private volatile String mSub = "MuseGadget-XXXXXX";
    private volatile boolean mRunning = false;
    private volatile float mVoiceLevel = 0f;
    private volatile int mVolumePct = 100;
    private volatile long mVolumeShowUntil = 0L;
    private volatile long mTapReactUntil = 0L;
    private volatile long mTapReactStart = 0L;

    /* Accelerometer head-motion spring physics (Muse Charm move/tilt reactivity) */
    private SensorManager mSensorMgr;
    private Sensor mAccel;
    private volatile float mTiltTargetX = 0f;
    private volatile float mTiltTargetY = 0f;
    private float mPhysicsX = 0f;
    private float mPhysicsY = 0f;
    private float mPhysicsAngle = 0f;

    /* Live video stream frame (UDP 49997 from glass_video: tinyh264 / libvpx_vp8) */
    private volatile Bitmap mVideoFrame = null;
    private volatile long mLastVideoMs = 0L;

    /* Avatar loader & hot-reload mtime tracking */
    private volatile PixelAvatarPack mPixelPack = null;
    private volatile Bitmap mCustomBitmap = null;
    private volatile String mAvatarMode = "BUILT-IN";
    private volatile long mAvatarMtime = 0L;
    private volatile long mLastAvatarCheckMs = 0L;

    private AvatarView mView;
    private WaveView mWaveView;
    private TextureView mTextureView;
    private MediaPlayer mMediaPlayer;
    private Surface mVideoSurface;
    private String mActiveMp4 = null;
    private volatile boolean mVideoPlaying = false;
    private Thread mUdpThread;
    private Thread mAudioThread;
    private Thread mVideoThread;
    private PowerManager.WakeLock mWakeLock;
    private AudioManager mAudioMgr;
    private float mTouchStartX = 0f;

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON |
                             WindowManager.LayoutParams.FLAG_FULLSCREEN |
                             WindowManager.LayoutParams.FLAG_DISMISS_KEYGUARD |
                             WindowManager.LayoutParams.FLAG_SHOW_WHEN_LOCKED |
                             WindowManager.LayoutParams.FLAG_TURN_SCREEN_ON);
        PowerManager pm = (PowerManager) getSystemService(Context.POWER_SERVICE);
        if (pm != null) {
            mWakeLock = pm.newWakeLock(PowerManager.SCREEN_BRIGHT_WAKE_LOCK |
                                       PowerManager.ACQUIRE_CAUSES_WAKEUP,
                                       "MuseCharmWake");
        }
        mAudioMgr = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
        mSensorMgr = (SensorManager) getSystemService(Context.SENSOR_SERVICE);
        if (mSensorMgr != null) {
            mAccel = mSensorMgr.getDefaultSensor(Sensor.TYPE_ACCELEROMETER);
        }
        syncVolumePct();
        loadCustomAvatar(true);

        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(Color.BLACK);

        /* Layer 1 (Back): Giant dreamy 30% translucent flowing wave aura */
        mWaveView = new WaveView(this);
        root.addView(mWaveView, new FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT));

        /* Layer 2 (Middle): Hardware-decoded 30 FPS Rosé MP4 (TextureView sits IN FRONT of wave!) */
        mTextureView = new TextureView(this);
        mTextureView.setSurfaceTextureListener(new TextureView.SurfaceTextureListener() {
            @Override
            public void onSurfaceTextureAvailable(SurfaceTexture st, int width, int height) {
                mVideoSurface = new Surface(st);
                updateAvatarVideo();
            }
            @Override
            public void onSurfaceTextureSizeChanged(SurfaceTexture st, int width, int height) {}
            @Override
            public boolean onSurfaceTextureDestroyed(SurfaceTexture st) {
                releaseMediaPlayer();
                if (mVideoSurface != null) {
                    mVideoSurface.release();
                    mVideoSurface = null;
                }
                return true;
            }
            @Override
            public void onSurfaceTextureUpdated(SurfaceTexture st) {}
        });
        /* Centered square (360x360) leaves 140px wings on left & right so waves flow behind Rosé! */
        FrameLayout.LayoutParams vlp = new FrameLayout.LayoutParams(360, 360);
        vlp.gravity = android.view.Gravity.CENTER;
        root.addView(mTextureView, vlp);

        /* Layer 3 (Top): Minimalist state label, battery %, volume bar & non-MP4 fallbacks */
        mView = new AvatarView(this);
        mView.setBackgroundColor(Color.TRANSPARENT);
        root.addView(mView, new FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.MATCH_PARENT, FrameLayout.LayoutParams.MATCH_PARENT));

        setContentView(root);
        updateAvatarVideo();
        if (getIntent() != null && getIntent().getBooleanExtra("play_test_wav", false)) {
            playWavFile("/data/local/tmp/play_decoded.wav");
        }
    }

    private void loadCustomAvatar(boolean force) {
        String[] packPaths = { "/sdcard/muse_avatar.bin", "/data/local/tmp/muse_avatar.bin" };
        for (String p : packPaths) {
            File f = new File(p);
            if (f.exists()) {
                long mt = f.lastModified();
                if (!force && mt == mAvatarMtime && mPixelPack != null) return;
                PixelAvatarPack pack = PixelAvatarPack.loadFromFile(f);
                if (pack != null) {
                    mPixelPack = pack;
                    mCustomBitmap = null;
                    mAvatarMode = pack.isV2 ? "MSPIX02" : "MSPIX01";
                    mAvatarMtime = mt;
                    return;
                }
            }
        }
        String[] imgPaths = {
            "/sdcard/muse_avatar.png", "/sdcard/muse_avatar.jpg",
            "/data/local/tmp/muse_avatar.png", "/data/local/tmp/muse_avatar.jpg"
        };
        for (String p : imgPaths) {
            File f = new File(p);
            if (f.exists()) {
                long mt = f.lastModified();
                if (!force && mt == mAvatarMtime && mCustomBitmap != null) return;
                Bitmap bm = BitmapFactory.decodeFile(p);
                if (bm != null) {
                    mCustomBitmap = bm;
                    mPixelPack = null;
                    mAvatarMode = "CUSTOM IMG";
                    mAvatarMtime = mt;
                    return;
                }
            }
        }
        if (force) {
            mPixelPack = null;
            mCustomBitmap = null;
            mAvatarMode = "BUILT-IN";
            mAvatarMtime = 0L;
        }
    }

    private void releaseMediaPlayer() {
        mVideoPlaying = false;
        if (mMediaPlayer != null) {
            try { mMediaPlayer.stop(); } catch (Exception ignored) {}
            try { mMediaPlayer.release(); } catch (Exception ignored) {}
            mMediaPlayer = null;
        }
    }

    private void updateAvatarVideo() {
        if (mVideoSurface == null) return;
        String want = (mState == STATE_THINKING) ? "/sdcard/muse_working.mp4" : "/sdcard/muse_idle.mp4";
        File f = new File(want);
        if (!f.exists() || f.length() < 1024) {
            want = "/sdcard/muse_idle.mp4";
            f = new File(want);
        }
        if (!f.exists() || f.length() < 1024) {
            releaseMediaPlayer();
            return;
        }
        if (want.equals(mActiveMp4) && mVideoPlaying && mMediaPlayer != null) return;
        mActiveMp4 = want;
        final String path = want;
        runOnUiThread(new Runnable() {
            @Override
            public void run() {
                try {
                    releaseMediaPlayer();
                    if (mVideoSurface == null) return;
                    MediaPlayer mp = new MediaPlayer();
                    mp.setSurface(mVideoSurface);
                    mp.setDataSource(path);
                    mp.setLooping(true);
                    mp.setVolume(0f, 0f);
                    mp.setOnPreparedListener(new MediaPlayer.OnPreparedListener() {
                        @Override
                        public void onPrepared(MediaPlayer player) {
                            player.start();
                            mVideoPlaying = true;
                        }
                    });
                    mp.setOnErrorListener(new MediaPlayer.OnErrorListener() {
                        @Override
                        public boolean onError(MediaPlayer player, int what, int extra) {
                            mVideoPlaying = false;
                            return true;
                        }
                    });
                    mp.prepareAsync();
                    mMediaPlayer = mp;
                } catch (Exception ignored) {
                    mVideoPlaying = false;
                }
            }
        });
    }

    @Override
    protected void onNewIntent(android.content.Intent intent) {
        super.onNewIntent(intent);
        loadCustomAvatar(true);
        updateAvatarVideo();
        if (intent != null && intent.getBooleanExtra("play_test_wav", false)) {
            playWavFile("/data/local/tmp/play_decoded.wav");
        }
    }

    private void playWavFile(final String path) {
        new Thread(new Runnable() {
            @Override
            public void run() {
                try {
                    MediaPlayer mp = new MediaPlayer();
                    mp.setAudioStreamType(AudioManager.STREAM_MUSIC);
                    mp.setDataSource(path);
                    mp.prepare();
                    mp.start();
                } catch (Exception ignored) {}
            }
        }).start();
    }

    private void syncVolumePct() {
        if (mAudioMgr == null) return;
        int max = mAudioMgr.getStreamMaxVolume(AudioManager.STREAM_MUSIC);
        int cur = mAudioMgr.getStreamVolume(AudioManager.STREAM_MUSIC);
        mVolumePct = (max > 0) ? (cur * 100 / max) : 100;
    }

    private void adjustVolume(int delta) {
        if (mAudioMgr == null) return;
        int max = mAudioMgr.getStreamMaxVolume(AudioManager.STREAM_MUSIC);
        int cur = mAudioMgr.getStreamVolume(AudioManager.STREAM_MUSIC);
        int next = Math.max(0, Math.min(max, cur + delta));
        mAudioMgr.setStreamVolume(AudioManager.STREAM_MUSIC, next, 0);
        mVolumePct = (max > 0) ? (next * 100 / max) : 100;
        mVolumeShowUntil = System.currentTimeMillis() + 2000L;
    }

    private void triggerTapReaction() {
        long now = System.currentTimeMillis();
        mTapReactStart = now;
        mTapReactUntil = now + 850L; /* PIXEL_AVATAR.md spec: 850ms tap reaction window */
    }

    @Override
    public boolean onGenericMotionEvent(MotionEvent event) {
        int action = event.getActionMasked();
        if (action == MotionEvent.ACTION_DOWN) {
            mTouchStartX = event.getX();
            return true;
        } else if (action == MotionEvent.ACTION_UP) {
            float dx = event.getX() - mTouchStartX;
            if (dx > 80f) {
                adjustVolume(+1);
                return true;
            } else if (dx < -80f) {
                adjustVolume(-1);
                return true;
            } else {
                triggerTapReaction();
                return true;
            }
        }
        return super.onGenericMotionEvent(event);
    }

    @Override
    public boolean onTouchEvent(MotionEvent event) {
        return onGenericMotionEvent(event) || super.onTouchEvent(event);
    }

    @Override
    public void onSensorChanged(SensorEvent event) {
        if (event.sensor.getType() == Sensor.TYPE_ACCELEROMETER) {
            /* Gentle parallax mapping for Glass head orientation */
            float ax = event.values[0];
            float az = event.values[2];
            mTiltTargetX = Math.max(-18f, Math.min(18f, -ax * 2.1f));
            mTiltTargetY = Math.max(-12f, Math.min(12f, az * 1.4f));
        }
    }

    @Override
    public void onAccuracyChanged(Sensor sensor, int accuracy) {}

    @Override
    protected void onResume() {
        super.onResume();
        if (mWakeLock != null && !mWakeLock.isHeld()) {
            mWakeLock.acquire();
        }
        if (mSensorMgr != null && mAccel != null) {
            mSensorMgr.registerListener(this, mAccel, SensorManager.SENSOR_DELAY_GAME);
        }
        mRunning = true;

        /* 1. State listener (UDP 49999) */
        mUdpThread = new Thread(new Runnable() {
            @Override
            public void run() {
                DatagramSocket sock = null;
                try {
                    sock = new DatagramSocket(49999, InetAddress.getByAddress(new byte[] { 127, 0, 0, 1 }));
                    byte[] buf = new byte[256];
                    while (mRunning) {
                        DatagramPacket pkt = new DatagramPacket(buf, buf.length);
                        sock.receive(pkt);
                        String s = new String(pkt.getData(), 0, pkt.getLength(), "UTF-8").trim();
                        if (s.equals("RELOAD")) {
                            loadCustomAvatar(true);
                            continue;
                        }
                        String[] parts = s.split("\\|", 3);
                        if (parts.length >= 2) {
                            mState = Integer.parseInt(parts[0]);
                            mBatt = Integer.parseInt(parts[1]);
                            if (parts.length >= 3) {
                                mSub = parts[2];
                            }
                        }
                    }
                } catch (Exception ignored) {
                } finally {
                    if (sock != null) sock.close();
                }
            }
        });
        mUdpThread.start();

        /* 2. Native 48kHz AudioTrack + real-time RMS lip-sync (UDP 49998) */
        mAudioThread = new Thread(new Runnable() {
            @Override
            public void run() {
                DatagramSocket sock = null;
                AudioTrack track = null;
                try {
                    Process.setThreadPriority(Process.THREAD_PRIORITY_URGENT_AUDIO);
                    final int inRate = 16000;
                    final int outRate = 48000;
                    final int up = outRate / inRate;
                    final int prebufBytes = (outRate * 2 * 1200) / 1000; /* 1.2s smooth long-reply buffer */
                    int minBuf = AudioTrack.getMinBufferSize(
                        outRate, AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_16BIT);
                    int bufSize = Math.max(minBuf * 12, 196608);
                    track = new AudioTrack(
                        AudioManager.STREAM_MUSIC, outRate,
                        AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_16BIT,
                        bufSize, AudioTrack.MODE_STREAM);

                    sock = new DatagramSocket(49998, InetAddress.getByAddress(new byte[] { 127, 0, 0, 1 }));
                    sock.setReceiveBufferSize(262144);
                    sock.setSoTimeout(300);

                    byte[] pktBuf = new byte[4096];
                    DatagramPacket pkt = new DatagramPacket(pktBuf, pktBuf.length);
                    byte[] outBuf = new byte[4096 * up * 2]; /* zero-GC reusable output buffer */
                    ByteArrayOutputStream prebuf = new ByteArrayOutputStream(prebufBytes * 2);
                    boolean playing = false;
                    int silentTicks = 0;
                    short prevSample = 0;

                    while (mRunning) {
                        try {
                            pkt.setLength(pktBuf.length);
                            sock.receive(pkt);
                            silentTicks = 0;
                            int len = pkt.getLength();
                            if (len < 2) continue;

                            int inSamples = len / 2;
                            double sumSq = 0.0;
                            int o = 0;
                            for (int i = 0; i < inSamples; i++) {
                                int raw = (short) ((pktBuf[i * 2] & 0xff) | (pktBuf[i * 2 + 1] << 8));
                                /* Clean 4x gain + soft knee limiter (loud without robotic clipping!) */
                                int boosted = raw * 4;
                                if (boosted > 22000) boosted = 22000 + ((boosted - 22000) >> 2);
                                else if (boosted < -22000) boosted = -22000 + ((boosted + 22000) >> 2);
                                if (boosted > 32767) boosted = 32767;
                                else if (boosted < -32768) boosted = -32768;
                                short cur = (short) boosted;

                                sumSq += (double) cur * cur;
                                for (int u = 1; u <= up; u++) {
                                    int interp = prevSample + ((cur - prevSample) * u) / up;
                                    outBuf[o++] = (byte) (interp & 0xff);
                                    outBuf[o++] = (byte) ((interp >> 8) & 0xff);
                                }
                                prevSample = cur;
                            }
                            if (inSamples > 0) {
                                float rms = (float) Math.sqrt(sumSq / inSamples);
                                float target = Math.min(1f, rms / 6500f);
                                mVoiceLevel = mVoiceLevel * 0.45f + target * 0.55f;
                            }

                            if (!playing) {
                                prebuf.write(outBuf, 0, o);
                                if (prebuf.size() >= prebufBytes) {
                                    byte[] initial = prebuf.toByteArray();
                                    prebuf.reset();
                                    track.play();
                                    track.write(initial, 0, initial.length);
                                    playing = true;
                                }
                            } else {
                                track.write(outBuf, 0, o);
                            }
                        } catch (SocketTimeoutException to) {
                            silentTicks++;
                            mVoiceLevel *= 0.6f;
                            if (!playing && prebuf.size() > 0 && silentTicks >= 1) {
                                byte[] rem = prebuf.toByteArray();
                                prebuf.reset();
                                track.play();
                                track.write(rem, 0, rem.length);
                                playing = true;
                            } else if (playing && silentTicks >= 3) {
                                /* API 19 OMAP4 AudioFlinger safe reset: pause -> flush (not stop) */
                                track.pause();
                                track.flush();
                                prebuf.reset();
                                playing = false;
                                prevSample = 0;
                                mVoiceLevel = 0f;
                            }
                        }
                    }
                } catch (Exception ignored) {
                } finally {
                    if (sock != null) sock.close();
                    if (track != null) {
                        try { track.stop(); track.release(); } catch (Exception ignored) {}
                    }
                }
            }
        });
        mAudioThread.start();

        /* 3. Live H.264/VP8 RGB565 Video Receiver (UDP 49997 from glass_video) */
        mVideoThread = new Thread(new Runnable() {
            @Override
            public void run() {
                DatagramSocket sock = null;
                try {
                    sock = new DatagramSocket(49997, InetAddress.getByAddress(new byte[] { 127, 0, 0, 1 }));
                    sock.setReceiveBufferSize(131072);
                    byte[] pktBuf = new byte[65507];
                    while (mRunning) {
                        DatagramPacket pkt = new DatagramPacket(pktBuf, pktBuf.length);
                        sock.receive(pkt);
                        int len = pkt.getLength();
                        if (len < 10 || pktBuf[0] != 'V' || pktBuf[1] != 'R') continue;
                        int vw = (pktBuf[2] & 0xff) | ((pktBuf[3] & 0xff) << 8);
                        int vh = (pktBuf[4] & 0xff) | ((pktBuf[5] & 0xff) << 8);
                        int need = 8 + vw * vh * 2;
                        if (vw < 16 || vh < 16 || vw > 240 || vh > 240 || len < need) continue;
                        Bitmap bm = Bitmap.createBitmap(vw, vh, Bitmap.Config.RGB_565);
                        bm.copyPixelsFromBuffer(ByteBuffer.wrap(pktBuf, 8, vw * vh * 2));
                        mVideoFrame = bm;
                        mLastVideoMs = System.currentTimeMillis();
                    }
                } catch (Exception ignored) {
                } finally {
                    if (sock != null) sock.close();
                }
            }
        });
        mVideoThread.start();
        mView.invalidate();
    }

    @Override
    protected void onPause() {
        mRunning = false;
        if (mSensorMgr != null) {
            mSensorMgr.unregisterListener(this);
        }
        if (mWakeLock != null && mWakeLock.isHeld()) {
            mWakeLock.release();
        }
        super.onPause();
    }

    @Override
    public boolean onKeyDown(int keyCode, KeyEvent event) {
        if (keyCode == KeyEvent.KEYCODE_CAMERA || keyCode == KeyEvent.KEYCODE_FOCUS) {
            return true;
        }
        return super.onKeyDown(keyCode, event);
    }

    @Override
    public boolean onKeyUp(int keyCode, KeyEvent event) {
        if (keyCode == KeyEvent.KEYCODE_CAMERA || keyCode == KeyEvent.KEYCODE_FOCUS) {
            return true;
        }
        return super.onKeyUp(keyCode, event);
    }

    private class AvatarView extends View {
        private final Paint mPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final RectF mRect = new RectF();

        AvatarView(Context ctx) {
            super(ctx);
        }

        @Override
        protected void onDraw(Canvas c) {
            long now = System.currentTimeMillis();
            if (now - mLastAvatarCheckMs > 3000L) {
                mLastAvatarCheckMs = now;
                loadCustomAvatar(false);
                updateAvatarVideo();
            }

            /* Smooth spring physics follow accelerometer */
            mPhysicsX += (mTiltTargetX - mPhysicsX) * 0.14f;
            mPhysicsY += (mTiltTargetY - mPhysicsY) * 0.14f;
            float targetAng = mPhysicsX * 0.5f;
            mPhysicsAngle += (targetAng - mPhysicsAngle) * 0.14f;

            boolean tapActive = (now < mTapReactUntil);
            float tapBounce = 0f;
            if (tapActive) {
                float p = (float)(now - mTapReactStart) / 850f;
                tapBounce = -(float)Math.sin(p * Math.PI * 3.0) * (1f - p) * 14f;
            }

            int w = getWidth();
            int h = getHeight();
            int cx = (int)(w / 2f + mPhysicsX);
            int cy = (int)(h * 0.48f + mPhysicsY + tapBounce);

            /* AvatarView is Layer 3 (transparent overlay) — never paint opaque black over WaveView/TextureView! */
            if (mVideoPlaying) {
                /* keep transparent */
            }

            double phase = (now % 2400L) / 2400.0 * Math.PI * 2.0;
            float pulse = (float)(0.5 + 0.5 * Math.sin(phase));
            float vl = mVoiceLevel;

            int st = mState;
            int r = 25, g = 130, b = 255;
            String title = "MUSE CONNECTED";
            switch (st) {
                case STATE_ADVERTISING:
                    r = 255; g = 165; b = 30;
                    title = "READY TO PAIR";
                    break;
                case STATE_CONFIRM:
                    r = 60; g = 140; b = 255;
                    title = "PRESS CAMERA KEY";
                    break;
                case STATE_IDLE:
                    r = 25; g = 130; b = 255;
                    title = tapActive ? "HI THERE!" : "MUSE CONNECTED";
                    break;
                case STATE_LISTENING:
                    r = 40; g = 255; b = 95;
                    title = "LISTENING...";
                    break;
                case STATE_THINKING:
                    r = 195; g = 80; b = 255;
                    title = "THINKING...";
                    break;
                case STATE_RESPONDING:
                    r = 55; g = 220; b = 255;
                    title = "MUSE SPEAKING";
                    break;
                case STATE_DONE:
                    r = 50; g = 255; b = 155;
                    title = "DONE";
                    break;
                case STATE_ERROR:
                    r = 255; g = 65; b = 65;
                    title = "ERROR";
                    break;
                case STATE_CAMERA:
                    r = 255; g = 210; b = 70;
                    title = "VISUAL AI SNAP";
                    break;
            }

            Bitmap vid = mVideoFrame;
            PixelAvatarPack pp = mPixelPack;
            Bitmap customImg = mCustomBitmap;
            boolean hasFullAvatar = (customImg != null || pp != null || (vid != null && (now - mLastVideoMs) < 1500L));

            float extra = (st == STATE_RESPONDING) ? vl * 20f : (st == STATE_LISTENING ? pulse * 12f : pulse * 4f);
            float bodyR = 68f + extra * 0.5f;
            float glowR = bodyR + 30f + pulse * 12f;

            if (!hasFullAvatar && st != STATE_CAMERA) {
                mPaint.setShader(new RadialGradient(
                    cx, cy, glowR,
                    new int[] { Color.argb(230, r, g, b), Color.argb(100, r, g, b), Color.argb(0, r, g, b) },
                    new float[] { 0.48f, 0.75f, 1.0f },
                    Shader.TileMode.CLAMP));
                c.drawCircle(cx, cy, glowR, mPaint);
                mPaint.setShader(null);
            }

            /* Background dual-layer translucent flowing wave aura now renders in WaveView (Layer 1, BEHIND Rosé!) */
            if (mTextureView != null && mVideoPlaying) {
                mTextureView.setTranslationX(mPhysicsX * 0.8f);
                mTextureView.setTranslationY(mPhysicsY * 0.8f + tapBounce * 0.7f);
                mTextureView.setRotation(mPhysicsAngle * 0.5f);
            }

            c.save();
            c.rotate(mPhysicsAngle, cx, cy);

            if (st == STATE_CAMERA) {
                /* Muse Charm double-press camera viewfinder ring */
                mPaint.setStyle(Paint.Style.STROKE);
                mPaint.setStrokeWidth(6f);
                mPaint.setColor(Color.rgb(255, 225, 110));
                c.drawCircle(cx, cy, bodyR + 12f * pulse, mPaint);
                mPaint.setStyle(Paint.Style.FILL);
                mPaint.setColor(Color.rgb(255, 255, 255));
                c.drawCircle(cx, cy, 18f, mPaint);
            } else if (vid != null && (now - mLastVideoMs) < 1500L) {
                /* Priority 0: Live H.264 / VP8 decoded stream filling height */
                float sz = h * 0.94f;
                mRect.set(cx - sz / 2f, cy - sz / 2f, cx + sz / 2f, cy + sz / 2f);
                c.drawBitmap(vid, null, mRect, mPaint);
            } else if (pp != null) {
                /* Priority 1: Official MSPIX01 / MSPIX02 Pixel Avatar Pack filling height */
                int act = PixelAvatarPack.ACTION_IDLE;
                if (st == STATE_LISTENING) act = PixelAvatarPack.ACTION_LISTENING;
                else if (st == STATE_THINKING) act = PixelAvatarPack.ACTION_THINKING;
                else if (st == STATE_RESPONDING || vl > 0.05f) act = PixelAvatarPack.ACTION_SPEAKING;
                else if (tapActive) act = PixelAvatarPack.ACTION_TAP;
                else if (st == STATE_DONE) act = PixelAvatarPack.ACTION_HAPPY;
                else if (st == STATE_ERROR) act = PixelAvatarPack.ACTION_ERROR;
                Bitmap frame = pp.getFrame(act, now);
                if (frame != null) {
                    float bob = (float)(Math.sin(phase) * 4.0);
                    float sz = h * 0.90f;
                    mPaint.setFilterBitmap(false);
                    mRect.set(cx - sz / 2f, cy - sz / 2f + bob, cx + sz / 2f, cy + sz / 2f + bob);
                    c.drawBitmap(frame, null, mRect, mPaint);
                    mPaint.setFilterBitmap(true);
                }
            } else if (mVideoPlaying) {
                /* Hardware-decoded looping Rosé MP4 plays directly underneath! */
            } else if (customImg != null) {
                /* Priority 2: Full-height crisp Rosé portrait (fills 96% of Glass screen height!) */
                float aspect = (customImg.getHeight() > 0) ? ((float)customImg.getWidth() / customImg.getHeight()) : 1f;
                float drawH = h * 0.96f;
                float drawW = drawH * aspect;
                if (drawW > w * 0.96f) {
                    drawW = w * 0.96f;
                    drawH = drawW / aspect;
                }
                float breathe = 1f + (st == STATE_RESPONDING ? vl * 0.03f : pulse * 0.01f);
                float fw = drawW * breathe;
                float fh = drawH * breathe;
                mRect.set(cx - fw / 2f, cy - fh / 2f, cx + fw / 2f, cy + fh / 2f);
                mPaint.setFilterBitmap(true);
                c.drawBitmap(customImg, null, mRect, mPaint);
            } else {
                mPaint.setColor(Color.rgb(r, g, b));
                c.drawCircle(cx, cy, bodyR, mPaint);

                {
                    /* Priority 3: Built-in animated Muse Charm face */
                    mPaint.setColor(Color.rgb(12, 16, 26));
                    mRect.set(cx - 42, cy - 32, cx + 42, cy + 32);
                    c.drawRoundRect(mRect, 26, 26, mPaint);

                    mPaint.setColor(Color.WHITE);
                    boolean blink = (now % 3400L) < 160L && (st == STATE_IDLE || st == STATE_ADVERTISING) && !tapActive;

                    if (st == STATE_LISTENING) {
                        mRect.set(cx - 26, cy - 19, cx - 10, cy + 3);
                        c.drawRoundRect(mRect, 6, 6, mPaint);
                        mRect.set(cx + 10, cy - 19, cx + 26, cy + 3);
                        c.drawRoundRect(mRect, 6, 6, mPaint);
                        mPaint.setColor(Color.rgb(80, 255, 140));
                        for (int i = -2; i <= 2; i++) {
                            float wv = (float)(0.5 + 0.5 * Math.sin(phase * 4.0 + i * 1.1));
                            float bh = 5f + wv * 14f;
                            mRect.set(cx + i * 9 - 2.5f, cy + 16 - bh / 2f, cx + i * 9 + 2.5f, cy + 16 + bh / 2f);
                            c.drawRoundRect(mRect, 2, 2, mPaint);
                        }
                    } else if (st == STATE_THINKING) {
                        float ox = (float)(Math.sin(phase * 2.0) * 7.0);
                        c.drawCircle(cx - 17 + ox, cy - 8, 7f, mPaint);
                        c.drawCircle(cx + 17 + ox, cy - 8, 7f, mPaint);
                        mPaint.setColor(Color.rgb(225, 160, 255));
                        for (int i = 0; i < 3; i++) {
                            float dy = (float)(Math.sin(phase * 4.0 + i * 1.2) * 4.5);
                            c.drawCircle(cx - 14 + i * 14, cy + 14 + dy, 4f, mPaint);
                        }
                    } else if (st == STATE_RESPONDING || vl > 0.05f) {
                        c.drawCircle(cx - 17, cy - 8, 7.5f, mPaint);
                        c.drawCircle(cx + 17, cy - 8, 7.5f, mPaint);
                        mPaint.setColor(Color.rgb(150, 240, 255));
                        float mh = 4f + Math.max(vl * 22f, pulse * 6f);
                        mRect.set(cx - 17, cy + 14 - mh / 2f, cx + 17, cy + 14 + mh / 2f);
                        c.drawRoundRect(mRect, 7, 7, mPaint);
                    } else if (tapActive) {
                        /* Playful happy ^ ^ eyes on tap */
                        mPaint.setStyle(Paint.Style.STROKE);
                        mPaint.setStrokeWidth(4f);
                        mPaint.setStrokeCap(Paint.Cap.ROUND);
                        mRect.set(cx - 26, cy - 16, cx - 10, cy + 2);
                        c.drawArc(mRect, 200, 140, false, mPaint);
                        mRect.set(cx + 10, cy - 16, cx + 26, cy + 2);
                        c.drawArc(mRect, 200, 140, false, mPaint);
                        mRect.set(cx - 16, cy + 2, cx + 16, cy + 20);
                        c.drawArc(mRect, 15, 150, false, mPaint);
                        mPaint.setStyle(Paint.Style.FILL);
                    } else if (blink) {
                        mRect.set(cx - 26, cy - 8, cx - 10, cy - 3);
                        c.drawRoundRect(mRect, 2, 2, mPaint);
                        mRect.set(cx + 10, cy - 8, cx + 26, cy - 3);
                        c.drawRoundRect(mRect, 2, 2, mPaint);
                        mRect.set(cx - 10, cy + 12, cx + 10, cy + 16);
                        c.drawRoundRect(mRect, 2, 2, mPaint);
                    } else {
                        mRect.set(cx - 25, cy - 17, cx - 11, cy + 2);
                        c.drawRoundRect(mRect, 6, 6, mPaint);
                        mRect.set(cx + 11, cy - 17, cx + 25, cy + 2);
                        c.drawRoundRect(mRect, 6, 6, mPaint);
                        mPaint.setStyle(Paint.Style.STROKE);
                        mPaint.setStrokeWidth(3.5f);
                        mPaint.setStrokeCap(Paint.Cap.ROUND);
                        mRect.set(cx - 14, cy + 3, cx + 14, cy + 19);
                        c.drawArc(mRect, 20, 140, false, mPaint);
                        mPaint.setStyle(Paint.Style.FILL);
                    }
                }
            }
            c.restore();

            /* Small clean minimalist status label in top-left corner (1.5x bigger, shifted right of left wave) */
            String shortState = (st == STATE_ADVERTISING) ? "PAIRING" :
                                (st == STATE_CONFIRM) ? "PRESS CAMERA" :
                                (st == STATE_LISTENING) ? "LISTENING" :
                                (st == STATE_THINKING) ? "THINKING" :
                                (st == STATE_RESPONDING) ? "SPEAKING" :
                                (st == STATE_DONE) ? "DONE" :
                                (st == STATE_ERROR) ? "ERROR" :
                                (st == STATE_CAMERA) ? "CAMERA" : "READY";
            mPaint.setTypeface(Typeface.create(Typeface.SANS_SERIF, Typeface.BOLD));
            mPaint.setTextSize(23f);
            mPaint.setTextAlign(Paint.Align.LEFT);
            mPaint.setColor(Color.argb(230, Math.min(255, r + 70), Math.min(255, g + 70), Math.min(255, b + 70)));
            c.drawText(shortState, 68, 38, mPaint);

            /* Minimal corner battery % (shifted left of right wave) */
            mPaint.setTypeface(Typeface.create(Typeface.SANS_SERIF, Typeface.NORMAL));
            mPaint.setTextSize(17f);
            mPaint.setTextAlign(Paint.Align.RIGHT);
            mPaint.setColor(Color.argb(185, 150, 255, 185));
            c.drawText(mBatt + "%", w - 64, 34, mPaint);

            /* Touchpad volume HUD overlay */
            if (now < mVolumeShowUntil) {
                float bw = 180f;
                float bx = w / 2f - bw / 2f;
                float by = 22f;
                mPaint.setColor(Color.argb(180, 40, 50, 65));
                mRect.set(bx, by, bx + bw, by + 10f);
                c.drawRoundRect(mRect, 5, 5, mPaint);
                mPaint.setColor(Color.rgb(80, 220, 255));
                mRect.set(bx, by, bx + bw * (mVolumePct / 100f), by + 10f);
                c.drawRoundRect(mRect, 5, 5, mPaint);
            }

            if (mRunning) {
                if (mWaveView != null) mWaveView.invalidate();
                postInvalidateDelayed(33);
            }
        }
    }

    private class WaveView extends View {
        private final Paint mPaint = new Paint(Paint.ANTI_ALIAS_FLAG);

        WaveView(Context ctx) {
            super(ctx);
        }

        @Override
        protected void onDraw(Canvas c) {
            int w = getWidth();
            int h = getHeight();
            long now = System.currentTimeMillis();
            double phase = (now % 2400L) / 2400.0 * Math.PI * 2.0;
            float pulse = (float)(0.5 + 0.5 * Math.sin(phase));
            float vl = mVoiceLevel;
            int st = mState;
            int r = 25, g = 130, b = 255;
            switch (st) {
                case STATE_ADVERTISING: r = 255; g = 165; b = 30; break;
                case STATE_CONFIRM: r = 60; g = 140; b = 255; break;
                case STATE_LISTENING: r = 40; g = 255; b = 95; break;
                case STATE_THINKING: r = 195; g = 80; b = 255; break;
                case STATE_RESPONDING: r = 55; g = 220; b = 255; break;
                case STATE_DONE: r = 50; g = 255; b = 155; break;
                case STATE_ERROR: r = 255; g = 65; b = 65; break;
                case STATE_CAMERA: r = 255; g = 210; b = 70; break;
            }

            c.drawColor(Color.BLACK);

            /* Symmetric vertical flowing translucent wave auras along LEFT & RIGHT edges (no seam behind Rosé!) */
            float baseW = (st == STATE_RESPONDING) ? (22f + vl * 30f) :
                          (st == STATE_LISTENING) ? (20f + pulse * 14f) :
                          (st == STATE_THINKING) ? (18f + pulse * 10f) : 14f;
            float waveAmp = (st == STATE_RESPONDING) ? (14f + vl * 24f) :
                            (st == STATE_LISTENING) ? (12f + pulse * 10f) :
                            (st == STATE_THINKING) ? 11f :
                            (st == STATE_ERROR || st == STATE_ADVERTISING) ? 9f : 7f;
            float waveFreq = (st == STATE_THINKING) ? 2.8f : (st == STATE_RESPONDING ? 3.5f : 2.1f);
            float waveSpeed = (st == STATE_RESPONDING) ? 6.8f : (st == STATE_LISTENING ? 4.4f : (st == STATE_THINKING ? 3.8f : 1.9f));
            float tSec = (now % 100000L) / 1000f;

            for (int side = 0; side < 2; side++) {
                boolean isLeft = (side == 0);
                float edgeX = isLeft ? 0f : w;
                float dir = isLeft ? 1f : -1f;
                float phaseOff = isLeft ? 0f : 1.7f;

                /* Soft outer wave layer (~20% opacity) */
                Path back = new Path();
                back.moveTo(edgeX, 0);
                for (int y = 0; y <= h; y += 12) {
                    float u = (float)y / h;
                    float wx = edgeX + dir * (baseW + 14f
                        + (float)Math.sin(u * Math.PI * waveFreq + tSec * waveSpeed * 0.7f + phaseOff) * waveAmp * 1.25f
                        + (float)Math.sin(u * Math.PI * (waveFreq * 1.6f) - tSec * waveSpeed * 0.45f) * (waveAmp * 0.45f));
                    back.lineTo(wx, y);
                }
                back.lineTo(edgeX, h);
                back.close();
                float maxReach = baseW + 14f + waveAmp * 1.8f;
                mPaint.setShader(new android.graphics.LinearGradient(
                    edgeX, 0, edgeX + dir * maxReach, 0,
                    new int[] { Color.argb(68, r, g, b), Color.argb(38, r, g, b), Color.argb(0, r, g, b) },
                    new float[] { 0f, 0.55f, 1f },
                    Shader.TileMode.CLAMP));
                c.drawPath(back, mPaint);
                mPaint.setShader(null);

                /* Inner crisp translucent wave (~30% opacity) */
                Path front = new Path();
                front.moveTo(edgeX, 0);
                Path crest = new Path();
                for (int y = 0; y <= h; y += 12) {
                    float u = (float)y / h;
                    float wx = edgeX + dir * (baseW
                        + (float)Math.sin(u * Math.PI * waveFreq - tSec * waveSpeed + phaseOff) * waveAmp
                        + (float)Math.cos(u * Math.PI * (waveFreq * 2.0f) + tSec * waveSpeed * 1.1f) * (waveAmp * 0.35f));
                    front.lineTo(wx, y);
                    if (y == 0) crest.moveTo(wx, y);
                    else crest.lineTo(wx, y);
                }
                front.lineTo(edgeX, h);
                front.close();
                mPaint.setShader(new android.graphics.LinearGradient(
                    edgeX, 0, edgeX + dir * (baseW + waveAmp * 1.5f), 0,
                    new int[] { Color.argb(92, r, g, b), Color.argb(56, r, g, b), Color.argb(12, r, g, b) },
                    new float[] { 0f, 0.6f, 1f },
                    Shader.TileMode.CLAMP));
                c.drawPath(front, mPaint);
                mPaint.setShader(null);

                /* Subtle glowing crest line (~38% opacity) */
                mPaint.setStyle(Paint.Style.STROKE);
                mPaint.setStrokeWidth(2.0f);
                mPaint.setColor(Color.argb(98, Math.min(255, r + 90), Math.min(255, g + 90), Math.min(255, b + 90)));
                c.drawPath(crest, mPaint);
                mPaint.setStyle(Paint.Style.FILL);
            }
        }
    }
}
