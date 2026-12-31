package com.simohypers.limusic.nowplaying

import com.simohypers.limusic.common.AppVisible
import com.simohypers.limusic.domain.data.player.LiveStreamRegistry
import com.simohypers.limusic.domain.mediaservice.handler.MediaPlayerHandler
import com.simohypers.limusic.domain.mediaservice.handler.PlayerEvent
import com.simohypers.limusic.domain.mediaservice.handler.SimpleMediaState
import com.simohypers.limusic.expect.toUIImage
import com.simohypers.limusic.logger.Logger
import com.simohypers.limusic.network.platformHttpClient
import io.ktor.client.request.get
import io.ktor.client.statement.bodyAsBytes
import kotlinx.cinterop.BetaInteropApi
import kotlinx.cinterop.ExperimentalForeignApi
import kotlinx.cinterop.addressOf
import kotlinx.cinterop.usePinned
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.koin.mp.KoinPlatform.getKoin
import platform.AVFAudio.AVAudioPlayer
import platform.AVFAudio.AVAudioSession
import platform.AVFAudio.AVAudioSessionCategoryOptionMixWithOthers
import platform.AVFAudio.AVAudioSessionCategoryPlayback
import platform.AVFAudio.AVAudioSessionInterruptionNotification
import platform.AVFAudio.AVAudioSessionInterruptionOptionKey
import platform.AVFAudio.AVAudioSessionInterruptionOptionShouldResume
import platform.AVFAudio.AVAudioSessionInterruptionTypeBegan
import platform.AVFAudio.AVAudioSessionInterruptionTypeEnded
import platform.AVFAudio.AVAudioSessionInterruptionTypeKey
import platform.AVFAudio.AVAudioSessionRouteChangeNotification
import platform.AVFAudio.AVAudioSessionRouteChangeReasonKey
import platform.AVFAudio.AVAudioSessionRouteChangeReasonOldDeviceUnavailable
import platform.AVFAudio.isOtherAudioPlaying
import platform.AVFAudio.secondaryAudioShouldBeSilencedHint
import platform.AVFAudio.setActive
import platform.CoreGraphics.CGSizeMake
import platform.Foundation.NSData
import platform.Foundation.dataWithBytes
import platform.Foundation.NSNotificationCenter
import platform.Foundation.NSNumber
import platform.Foundation.NSOperationQueue
import platform.MediaPlayer.MPChangePlaybackPositionCommandEvent
import platform.MediaPlayer.MPMediaItemArtwork
import platform.MediaPlayer.MPMediaItemPropertyAlbumTitle
import platform.MediaPlayer.MPMediaItemPropertyArtist
import platform.MediaPlayer.MPMediaItemPropertyArtwork
import platform.MediaPlayer.MPMediaItemPropertyPlaybackDuration
import platform.MediaPlayer.MPMediaItemPropertyTitle
import platform.MediaPlayer.MPNowPlayingInfoCenter
import platform.MediaPlayer.MPNowPlayingInfoPropertyElapsedPlaybackTime
import platform.MediaPlayer.MPNowPlayingInfoPropertyIsLiveStream
import platform.MediaPlayer.MPNowPlayingInfoPropertyPlaybackQueueCount
import platform.MediaPlayer.MPNowPlayingInfoPropertyPlaybackQueueIndex
import platform.MediaPlayer.MPNowPlayingInfoPropertyPlaybackRate
import platform.MediaPlayer.MPNowPlayingPlaybackStatePaused
import platform.MediaPlayer.MPNowPlayingPlaybackStatePlaying
import platform.MediaPlayer.MPRemoteCommandCenter
import platform.MediaPlayer.MPRemoteCommandHandlerStatusSuccess
import platform.UIKit.UIApplication
import platform.UIKit.UIApplicationDidBecomeActiveNotification
import platform.UIKit.UIApplicationDidEnterBackgroundNotification
import platform.UIKit.UIApplicationDidReceiveMemoryWarningNotification
import platform.UIKit.UIApplicationState
import platform.UIKit.UIApplicationWillEnterForegroundNotification
import platform.UIKit.UIApplicationWillResignActiveNotification
import platform.UIKit.UIApplicationWillTerminateNotification
import kotlin.math.roundToLong

/**
 * Feeds iOS's now-playing panel (lock screen, Control Center, AirPods, CarPlay) from the shared
 * playback handler, and turns the system's playback commands back into handler events.
 *
 * Android gets this from Media3's `MediaSession`; iOS has no equivalent, so the metadata has to be
 * copied into `MPNowPlayingInfoCenter` by hand and every remote button wired to
 * `MPRemoteCommandCenter`. This bridge is also the app's audio-session citizen: it tells
 * `AppVisible` when the UI is on screen, pauses on calls and headphone unplugs, and resumes after
 * an interruption only when iOS says it may.
 *
 * Position is published on state changes only: iOS extrapolates it from `elapsedPlaybackTime` and
 * `playbackRate`, so refreshing every second would only cost wake-ups. The one extra refresh
 * happens when the app leaves the foreground, so the panel opens on the right second.
 */
@OptIn(ExperimentalForeignApi::class, BetaInteropApi::class)
internal object NowPlayingBridge {
    private const val TAG = "NowPlaying"
    private const val ARTWORK_POINTS = 1024.0

    /** Skip intervals the lock-screen buttons use, as Apple's own player does. */
    private const val SKIP_MS = 15_000L

    /** Background probe while another app holds audio; the silent loop keeps the app runnable. */
    private const val INTERRUPTION_POLL_MS = 1_000L
    private const val QUIET_POLLS_TO_RESUME = 2

    private val scope = CoroutineScope(Dispatchers.Main + SupervisorJob())
    private var started = false
    private var handler: MediaPlayerHandler? = null

    private var artworkUrl: String? = null
    private var artwork: MPMediaItemArtwork? = null
    private var resumeAfterInterruption = false

    /** An audio interruption is in progress (its Ended notification is not guaranteed to arrive). */
    private var audioInterrupted = false
    private var sawOtherAudio = false
    private var silentKeepAlive: AVAudioPlayer? = null
    private var interruptionPoll: Job? = null

    fun start() {
        if (started) return
        started = true
        val h =
            runCatching { getKoin().get<MediaPlayerHandler>() }.getOrElse {
                Logger.e(TAG, "media handler unavailable: ${it.message}")
                return
            }
        handler = h

        AppVisible.state.value = UIApplication.sharedApplication.applicationState == UIApplicationState.UIApplicationStateActive
        observeLifecycle()
        observeAudioSession()
        configureCommands(h)
        observePlaybackState(h)
        startOtherAudioWatcher()
        publish(h)
        Logger.i(TAG, "now-playing bridge started")
    }

    // ------------------------------------------------------------------ state -> system

    private fun observePlaybackState(h: MediaPlayerHandler) {
        scope.launch { h.nowPlayingState.collect { publish(h) } }
        scope.launch {
            var wasPlaying = h.controlState.value.isPlaying
            h.controlState.collect { control ->
                // A pause the user asked for cancels any pending interruption resume. A pause while
                // audioInterrupted is set is the system's own interruption pause, not the user's.
                if (!control.isPlaying && wasPlaying && !audioInterrupted) resumeAfterInterruption = false
                if (control.isPlaying && !wasPlaying) clearInterruptionState()
                wasPlaying = control.isPlaying
                publish(h)
            }
        }
        scope.launch { h.queueData.collect { publish(h) } }
        scope.launch { h.currentSongIndex.collect { publish(h) } }
        // Buffer/ready transitions matter (they replace the queue), plain progress does not: iOS
        // extrapolates the position from the last published point.
        scope.launch {
            h.simpleMediaState.collect { state ->
                if (state is SimpleMediaState.Progress) return@collect
                publish(h)
            }
        }
    }

    private fun publish(h: MediaPlayerHandler) {
        val state = h.nowPlayingState.value
        val control = h.controlState.value
        val item = state.mediaItem
        val center = MPNowPlayingInfoCenter.defaultCenter()
        if (item.mediaId.isEmpty()) {
            center.nowPlayingInfo = null
            center.playbackState = MPNowPlayingPlaybackStatePaused
            return
        }

        val song = state.songEntity
        val track = state.track
        val title = song?.title ?: track?.title ?: item.metadata.title ?: return
        val artist =
            song?.artistName?.joinToString(", ")
                ?: track?.artists?.mapNotNull { it.name }?.joinToString(", ")
                ?: item.metadata.artist
        val album = song?.albumName ?: track?.album?.name ?: item.metadata.albumTitle
        val durationSeconds =
            song?.durationSeconds?.takeIf { it > 0 }?.toDouble()
                ?: (h.getPlayerDuration() / 1000.0).takeIf { it > 0.0 }
                ?: 0.0
        val elapsed = (h.getProgress() / 1000.0).coerceAtLeast(0.0)
        val playing = control.isPlaying
        val rate = if (playing) h.player.playbackParameters.speed.toDouble() else 0.0
        val videoId = song?.videoId ?: track?.videoId ?: item.mediaId.removePrefix("Video")
        val queue = h.queueData.value?.data?.listTracks.orEmpty()
        val queueIndex = h.currentSongIndex.value

        refreshArtwork(h, song?.thumbnails ?: track?.thumbnails?.lastOrNull()?.url ?: item.metadata.artworkUri)

        val info: MutableMap<Any?, Any> =
            mutableMapOf(
                MPMediaItemPropertyTitle to title,
                MPMediaItemPropertyPlaybackDuration to NSNumber(double = durationSeconds),
                MPNowPlayingInfoPropertyElapsedPlaybackTime to NSNumber(double = elapsed),
                MPNowPlayingInfoPropertyPlaybackRate to NSNumber(float = rate.toFloat()),
                MPNowPlayingInfoPropertyPlaybackQueueIndex to NSNumber(long = queueIndex.toLong()),
                MPNowPlayingInfoPropertyPlaybackQueueCount to NSNumber(long = queue.size.toLong()),
                MPNowPlayingInfoPropertyIsLiveStream to NSNumber(bool = LiveStreamRegistry.isLive(videoId)),
            )
        artist?.takeIf { it.isNotBlank() }?.let { info[MPMediaItemPropertyArtist] = it }
        album?.takeIf { it.isNotBlank() }?.let { info[MPMediaItemPropertyAlbumTitle] = it }
        artwork?.let { info[MPMediaItemPropertyArtwork] = it }

        center.nowPlayingInfo = info
        center.playbackState = if (playing) MPNowPlayingPlaybackStatePlaying else MPNowPlayingPlaybackStatePaused
        updateCommandAvailability(h)
    }

    private fun refreshArtwork(
        h: MediaPlayerHandler,
        url: String?,
    ) {
        val normalized = url?.takeIf { it.isNotBlank() }?.replaceFirst("http://", "https://")
        if (normalized == artworkUrl) return
        artworkUrl = normalized
        artwork = null
        if (normalized == null) return
        scope.launch {
            // Ktor rather than NSData's loader: the pinned client already has the cookies and the
            // User-Agent YouTube expects, and this runs off the main thread.
            val image =
                withContext(Dispatchers.Default) {
                    runCatching { platformHttpClient().get(normalized).bodyAsBytes().toUIImage() }
                        .getOrNull()
                }
            if (artworkUrl != normalized) return@launch
            if (image == null) {
                Logger.w(TAG, "artwork could not be decoded")
                return@launch
            }
            artwork = MPMediaItemArtwork(CGSizeMake(ARTWORK_POINTS, ARTWORK_POINTS)) { _ -> image }
            publish(h)
        }
    }

    // ------------------------------------------------------------------ system -> player

    private fun configureCommands(h: MediaPlayerHandler) {
        val center = MPRemoteCommandCenter.sharedCommandCenter()
        center.playCommand.addTargetWithHandler {
            Logger.i(TAG, "remote play")
            scope.launch { playFromRemote() }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.pauseCommand.addTargetWithHandler {
            Logger.i(TAG, "remote pause")
            clearInterruptionState()
            scope.launch {
                if (h.controlState.value.isPlaying) {
                    h.player.pause()
                    h.stopProgressUpdate()
                }
                publish(h)
            }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.togglePlayPauseCommand.addTargetWithHandler {
            Logger.i(TAG, "remote toggle")
            scope.launch { playFromRemote() }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.nextTrackCommand.addTargetWithHandler {
            Logger.i(TAG, "remote next")
            scope.launch {
                h.onPlayerEvent(PlayerEvent.Next)
                publish(h)
            }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.previousTrackCommand.addTargetWithHandler {
            Logger.i(TAG, "remote previous")
            scope.launch {
                h.onPlayerEvent(PlayerEvent.Previous)
                publish(h)
            }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.seekForwardCommand.addTargetWithHandler {
            scope.launch { skipBy(h, SKIP_MS) }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.seekBackwardCommand.addTargetWithHandler {
            scope.launch { skipBy(h, -SKIP_MS) }
            MPRemoteCommandHandlerStatusSuccess
        }
        center.changePlaybackPositionCommand.addTargetWithHandler { event ->
            val position = (event as? MPChangePlaybackPositionCommandEvent)?.positionTime
            if (position != null) {
                scope.launch {
                    h.player.seekTo((position * 1000.0).roundToLong())
                    publish(h)
                }
            }
            MPRemoteCommandHandlerStatusSuccess
        }
    }

    /**
     * A plain seek, not `PlayerEvent.Forward`: that one is the in-app 10-second step, while the
     * lock screen's buttons (and the AirPods double-tap) mean 15 seconds.
     */
    private fun skipBy(
        h: MediaPlayerHandler,
        deltaMs: Long,
    ) {
        val target = (h.getProgress() + deltaMs).coerceAtLeast(0L)
        val duration = h.getPlayerDuration()
        h.player.seekTo(if (duration > 0) target.coerceAtMost(duration) else target)
        publish(h)
    }

    private suspend fun playFromRemote() {
        val h = handler ?: return
        clearInterruptionState()
        if (h.controlState.value.isPlaying) return
        // A Bluetooth button after a cold launch: no media item, so there is nothing to restore.
        if (h.getCurrentMediaItem() == null) {
            if (!h.restoreQueueAndPlay()) return
        } else {
            // Play explicitly: PlayPause toggles, and after a failed resume it would pause instead.
            h.player.play()
            h.startProgressUpdate()
        }
        restorePlaybackSession()
        publish(h)
    }

    /**
     * Other audio starting while Limusic plays must pause it. Normally the non-mixable playback
     * session makes iOS post an interruption; this watcher also catches mixable apps that never
     * interrupt us, and keeps the intent so the background probe can resume when they stop.
     */
    private fun startOtherAudioWatcher() {
        scope.launch {
            while (isActive) {
                delay(INTERRUPTION_POLL_MS)
                val h = handler ?: continue
                if (audioInterrupted || !h.controlState.value.isPlaying) continue
                val session = AVAudioSession.sharedInstance()
                val other = session.isOtherAudioPlaying()
                val hint = session.secondaryAudioShouldBeSilencedHint
                if (other || hint) {
                    Logger.i(TAG, "other audio started while playing (other=$other hint=$hint); pausing")
                    pauseForOtherAudio(h)
                }
            }
        }
    }

    private fun pauseForOtherAudio(h: MediaPlayerHandler) {
        if (audioInterrupted) return
        resumeAfterInterruption = true
        audioInterrupted = true
        sawOtherAudio = true
        h.player.pause()
        h.stopProgressUpdate()
        startSilentKeepAlive()
        startInterruptionPoll()
        Logger.i(TAG, "paused for other audio; keepalive=${silentKeepAlive != null}")
    }

    /** Restore the non-mixable playback session used while Limusic itself is playing. */
    private fun restorePlaybackSession() {
        val session = AVAudioSession.sharedInstance()
        session.setCategory(AVAudioSessionCategoryPlayback, error = null)
        session.setActive(true, error = null)
    }

    /** Drop any pending interruption resume and stop the background keepalive/probe. */
    private fun clearInterruptionState() {
        val hadKeepAlive = audioInterrupted || silentKeepAlive != null || interruptionPoll != null
        resumeAfterInterruption = false
        audioInterrupted = false
        sawOtherAudio = false
        stopSilentKeepAlive()
        // Never leave the mix-compatible keepalive category behind: if it stays, YouTube mixes
        // with Limusic instead of interrupting it and the music never pauses.
        if (hadKeepAlive) restorePlaybackSession()
    }

    private fun stopSilentKeepAlive() {
        interruptionPoll?.cancel()
        interruptionPoll = null
        runCatching { silentKeepAlive?.stop() }
        silentKeepAlive = null
    }

    /**
     * A looping silent AVAudioPlayer keeps the app's audio session active while another app holds
     * audio, so the process can keep polling in the background. The category is mix-compatible so
     * starting it does not evict the other app.
     */
    private fun startSilentKeepAlive() {
        if (silentKeepAlive != null) return
        runCatching {
            val session = AVAudioSession.sharedInstance()
            session.setCategory(AVAudioSessionCategoryPlayback, AVAudioSessionCategoryOptionMixWithOthers, null)
            session.setActive(true, null)
            val bytes = silentWav()
            val data = bytes.usePinned { NSData.dataWithBytes(it.addressOf(0), bytes.size.toULong()) }
            val player = AVAudioPlayer(data, null)
            player.numberOfLoops = -1
            if (!player.prepareToPlay()) error("prepareToPlay returned false")
            if (!player.play()) error("play returned false")
            silentKeepAlive = player
            Logger.i(TAG, "silent keepalive audio started")
        }.onFailure { Logger.w(TAG, "silent keepalive failed: ${it.message}") }
    }

    private fun startInterruptionPoll() {
        interruptionPoll?.cancel()
        interruptionPoll =
            scope.launch {
                var quiet = 0
                var tick = 0
                while (isActive && audioInterrupted) {
                    delay(INTERRUPTION_POLL_MS)
                    val session = AVAudioSession.sharedInstance()
                    val other = session.isOtherAudioPlaying()
                    val hint = session.secondaryAudioShouldBeSilencedHint
                    if (other || hint) {
                        if (!sawOtherAudio) Logger.i(TAG, "interruption poll: other audio detected (other=$other hint=$hint)")
                        sawOtherAudio = true
                        quiet = 0
                    } else if (sawOtherAudio) {
                        quiet++
                    }
                    if (tick % 5 == 0 || (sawOtherAudio && quiet > 0)) {
                        Logger.i(TAG, "interruption poll: other=$other hint=$hint sawOther=$sawOtherAudio quiet=$quiet keepalive=${silentKeepAlive != null}")
                    }
                    tick++
                    if (sawOtherAudio && quiet >= QUIET_POLLS_TO_RESUME && audioInterrupted && resumeAfterInterruption) {
                        val h = handler
                        Logger.i(TAG, "other audio stopped; resuming in background")
                        if (h != null) resumePlayback(h) else clearInterruptionState()
                        return@launch
                    }
                }
            }
    }

    /** One second of silence, 8 kHz 16-bit mono PCM, built in memory for the keepalive loop. */
    private fun silentWav(): ByteArray {
        val sampleRate = 8_000
        val dataSize = sampleRate * 2
        val out = ByteArray(44 + dataSize)
        fun ascii(at: Int, s: String) {
            for (i in s.indices) out[at + i] = s[i].code.toByte()
        }
        fun u16(at: Int, v: Int) {
            out[at] = (v and 0xff).toByte()
            out[at + 1] = ((v shr 8) and 0xff).toByte()
        }
        fun u32(at: Int, v: Int) {
            for (i in 0 until 4) out[at + i] = ((v shr (8 * i)) and 0xff).toByte()
        }
        ascii(0, "RIFF")
        u32(4, 36 + dataSize)
        ascii(8, "WAVE")
        ascii(12, "fmt ")
        u32(16, 16)
        u16(20, 1)
        u16(22, 1)
        u32(24, sampleRate)
        u32(28, sampleRate * 2)
        u16(32, 2)
        u16(34, 16)
        ascii(36, "data")
        u32(40, dataSize)
        return out
    }

    /** Resume after an interruption with explicit play (not a toggle). */
    private fun resumePlayback(h: MediaPlayerHandler) {
        clearInterruptionState()
        restorePlaybackSession()
        h.player.play()
        h.startProgressUpdate()
        publish(h)
        Logger.i(TAG, "resumed explicit playback")
    }

    private fun updateCommandAvailability(h: MediaPlayerHandler) {
        val center = MPRemoteCommandCenter.sharedCommandCenter()
        val control = h.controlState.value
        center.nextTrackCommand.enabled = control.isNextAvailable
        center.previousTrackCommand.enabled = control.isPreviousAvailable || h.getProgress() > 0
        val seekable = h.getPlayerDuration() > 0
        center.changePlaybackPositionCommand.enabled = seekable
        center.seekForwardCommand.enabled = seekable
        center.seekBackwardCommand.enabled = seekable
    }

    // ------------------------------------------------------------------ session and lifecycle

    private fun observeLifecycle() {
        val center = NSNotificationCenter.defaultCenter
        center.addObserverForName(
            name = UIApplicationDidBecomeActiveNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            AppVisible.state.value = true
            handler?.let { h ->
                // Fallback for apps that never post AVAudioSessionInterruptionTypeEnded (YouTube).
                // Also covers the app becoming active while no other audio is playing.
                if (audioInterrupted) {
                    val session = AVAudioSession.sharedInstance()
                    val other = session.isOtherAudioPlaying()
                    val hint = session.secondaryAudioShouldBeSilencedHint
                    Logger.i(TAG, "app active during interruption (other=$other hint=$hint wasPlaying=$resumeAfterInterruption keepalive=${silentKeepAlive != null})")
                    if (!other && !hint) {
                        if (resumeAfterInterruption) {
                            Logger.i(TAG, "interruption fallback on app active; resuming")
                            resumePlayback(h)
                        } else {
                            clearInterruptionState()
                        }
                    }
                }
                publish(h)
            }
        }
        center.addObserverForName(
            name = UIApplicationWillResignActiveNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            // The moment the lock screen is about to read the panel: the last chance to hand it an
            // exact position, since nothing is refreshed while the UI is hidden.
            handler?.let(::publish)
            AppVisible.state.value = false
        }
        // Breadcrumbs for the "the music stopped while I was not looking" reports: iOS kills or
        // suspends an app without telling it, so whatever was written last is the only evidence.
        // Each line is one write, cheap enough to leave on in release builds.
        center.addObserverForName(
            name = UIApplicationDidEnterBackgroundNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            handler?.let { h ->
                Logger.i(TAG, "backgrounded while ${if (h.controlState.value.isPlaying) "playing" else "paused"} at ${h.getProgress()}ms")
            }
        }
        center.addObserverForName(
            name = UIApplicationWillEnterForegroundNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            Logger.i(TAG, "foregrounded")
        }
        center.addObserverForName(
            name = UIApplicationDidReceiveMemoryWarningNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            Logger.w(TAG, "memory warning: iOS is short on RAM")
        }
        center.addObserverForName(
            name = UIApplicationWillTerminateNotification,
            `object` = UIApplication.sharedApplication,
            queue = NSOperationQueue.mainQueue,
        ) {
            Logger.i(TAG, "terminating")
        }
    }

    private fun observeAudioSession() {
        val center = NSNotificationCenter.defaultCenter
        val session = AVAudioSession.sharedInstance()
        center.addObserverForName(
            name = AVAudioSessionInterruptionNotification,
            `object` = session,
            queue = NSOperationQueue.mainQueue,
        ) { notification ->
            val info = notification?.userInfo
            val type = (info?.get(AVAudioSessionInterruptionTypeKey) as? NSNumber)?.unsignedLongValue
            when (type) {
                AVAudioSessionInterruptionTypeBegan -> {
                    val h = handler ?: return@addObserverForName
                    val options = (info?.get(AVAudioSessionInterruptionOptionKey) as? NSNumber)?.unsignedLongValue ?: 0uL
                    val currentSession = AVAudioSession.sharedInstance()
                    val other = currentSession.isOtherAudioPlaying()
                    val hint = currentSession.secondaryAudioShouldBeSilencedHint
                    // iOS may already have paused the player when the notification arrives, so read
                    // the user's intent from playWhenReady rather than controlState.isPlaying.
                    resumeAfterInterruption = h.player.playWhenReady || h.controlState.value.isPlaying
                    audioInterrupted = true
                    sawOtherAudio = other || hint
                    Logger.i(
                        TAG,
                        "audio interruption began (wasPlaying=$resumeAfterInterruption other=$other hint=$hint optionsRaw=$options)",
                    )
                    if (resumeAfterInterruption) {
                        // Pause explicitly, never via PlayPause (a toggle can resume a player iOS
                        // already paused).
                        h.player.pause()
                        h.stopProgressUpdate()
                        // Keep the process runnable in the background so we can detect when the
                        // other app stops; YouTube never posts InterruptionTypeEnded.
                        startSilentKeepAlive()
                        startInterruptionPoll()
                    }
                }

                AVAudioSessionInterruptionTypeEnded -> {
                    val options =
                        (info?.get(AVAudioSessionInterruptionOptionKey) as? NSNumber)?.unsignedLongValue ?: 0uL
                    val mayResume = (options and AVAudioSessionInterruptionOptionShouldResume) != 0uL
                    val currentSession = AVAudioSession.sharedInstance()
                    val other = currentSession.isOtherAudioPlaying()
                    val hint = currentSession.secondaryAudioShouldBeSilencedHint
                    Logger.i(
                        TAG,
                        "audio interruption ended (optionsRaw=$options mayResume=$mayResume wasPlaying=$resumeAfterInterruption interrupted=$audioInterrupted other=$other hint=$hint keepalive=${silentKeepAlive != null})",
                    )
                    val h = handler
                    if (resumeAfterInterruption && mayResume && h != null) {
                        if (other || hint) {
                            // The system says we may resume but another app still holds audio:
                            // keep probing in the background and resume once it is gone.
                            sawOtherAudio = true
                            if (interruptionPoll == null) startInterruptionPoll()
                            Logger.i(TAG, "interruption ended with shouldResume while other audio still active; keeping probe")
                        } else {
                            scope.launch { resumePlayback(h) }
                        }
                    } else {
                        // Respect an Ended notification without ShouldResume: do not auto-resume.
                        clearInterruptionState()
                    }
                }
            }
        }
        center.addObserverForName(
            name = AVAudioSessionRouteChangeNotification,
            `object` = session,
            queue = NSOperationQueue.mainQueue,
        ) { notification ->
            val reason =
                (notification?.userInfo?.get(AVAudioSessionRouteChangeReasonKey) as? NSNumber)?.unsignedLongValue
            Logger.i(TAG, "audio route changed (reason=$reason)")
            if (reason == AVAudioSessionRouteChangeReasonOldDeviceUnavailable) {
                // Headphones unplugged: never blast the room through the speaker.
                handler?.let { h ->
                    if (h.controlState.value.isPlaying) {
                        scope.launch {
                            h.onPlayerEvent(PlayerEvent.PlayPause)
                            publish(h)
                        }
                    }
                }
            }
        }
    }
}
