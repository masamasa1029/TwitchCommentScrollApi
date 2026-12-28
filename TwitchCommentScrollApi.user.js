// ==UserScript==
// @name        Twitchコメントスクロール（API版）
// @namespace   masamasa1029.twitch-comment-scroll-api
// @description Twitch のコメントをニコニコ風にスクロールさせます（コメントは匿名IRCから取得、7TV/BTTV/FFZエモート対応）。
// @match       https://www.twitch.tv/*
// @version     0.2.7
// 原作: knoa (kona) さんの "Twitch Screen Comment Scroller"
//   https://greasyfork.org/ja/scripts/376225
// 本スクリプトは、その改修版 "Twitch Screen Comment Scroller(fix)"
// (page.loupe) を土台に改変したものです。
//   https://greasyfork.org/scripts/458513-twitch-screen-comment-scroller-fix
// @updateURL   https://raw.githubusercontent.com/masamasa1029/TwitchCommentScrollApi/main/TwitchCommentScrollApi.user.js
// @downloadURL https://raw.githubusercontent.com/masamasa1029/TwitchCommentScrollApi/main/TwitchCommentScrollApi.user.js
// @grant       GM_registerMenuCommand
// @grant       GM_getValue
// @grant       GM_setValue
// @grant       GM_xmlhttpRequest
// @connect     7tv.io
// @connect     api.betterttv.net
// @connect     api.frankerfacez.com
// @run-at      document-idle
// @noframes
// ==/UserScript==

(function () {
  "use strict";

  const SCRIPT_NAME = "ScreenCommentScrollerApi";
  const SETTINGS_KEY = `${SCRIPT_NAME}.settings.v2`;
  const STYLE_ID = `${SCRIPT_NAME}Style`;
  const COMMENT_SELECTOR =
    '[data-a-target="chat-line-message-body"], .video-chat__message';
  const PLAYER_SELECTOR =
    ".video-player__container, .chat-scrollable-area__message-container, .video-chat__message-list-wrapper, video";

  const DEFAULT_SETTINGS = Object.freeze({
    color: "#ffffff",
    outlineColor: "#000000",
    outlineWidth: 0.1,
    opacity: 0.5,
    fontSize: 40,
    fontFamily: "Meiryo",
    maxLines: 0,
    duration: 3.5,
    verticalMargin: 10,
    showStamps: true,
    emojiSize: 1,
    emojiLimit: 50,
    animateStamps: true,
    canvasMaxWidth: 1920,
    show: true,
    placement: "spread",
    overflowMode: "overlap",
    overflowGraceSec: 2,
    maxActiveComments: 0,
    maxCommentsPerLane: 0,
    minLaneInterval: 0,
    minCommentLength: 0,
    ignoreCommands: false,
    ignoreLinks: false,
    ignoreEmojiOnly: false,
    blockedWords: "",
  });

  // measureText 結果のキャッシュ上限。よく出る短い断片 (草、www 等) の再計測を避ける。
  const TEXT_MEASURE_CACHE_LIMIT = 500;
  // スプライトプールの上限枚数と、プール用に切り上げる幅の単位 (px)。
  const SPRITE_POOL_LIMIT = 48;
  const SPRITE_BUCKET_WIDTH = 64;

  let config = loadSettings();
  let blockedWordFilters = parseBlockedWords(config.blockedWords);
  let screen = null;
  let board = null;
  let video = null;
  let canvas = null;
  let context = null;
  let fontSize = 0;
  let laneHeight = 0;
  let textAscent = 0;
  let textDescent = 0;
  let viewport = { width: 0, height: 0, pixelRatio: 1 };
  let lines = [];
  let laneLastAddedAt = [];
  // "sequential" (上から順番) で次に試すレーン。
  let sequentialNextLaneIndex = 0;
  // 描画中コメントの総数。毎回 lines を数え直さずカウンタで管理する。
  let activeCommentTotal = 0;
  // 「空くまで待つ」(overflowMode = "wait") の待ち行列。レーンへ
  // 入らなかったコメントを保持し、毎フレーム配置を再試行する。
  const pendingComments = [];
  // 待ち行列の上限。超えた分は古いものから捨てる。
  const PENDING_COMMENTS_LIMIT = 80;
  // レーン選択順を入れる使い回しバッファ。コメント追加のたびの配列生成を避ける。
  let laneOrderBuffer = [];
  // 前フレームで描いた行 (消去対象) と今フレームで描く行。2つの Set を交換して使い回す。
  let dirtyRows = new Set();
  let frameActiveRows = new Set();
  let needsFullClear = false;
  let resizeObserver = null;
  let pageObserver = null;
  let animationFrame = null;
  let lastFrameAt = null;
  let removeVideoListeners = null;
  let controlsFrame = null;
  let menuFrame = null;
  let discoveryQueued = false;
  let mountedUrl = "";
  // プレイヤー/ボードの差し替えを見張るウォッチドッグのタイマー。
  let watchdogTimer = null;
  // measureText の結果キャッシュ (キー: 文字列)。フォント変更時に破棄する。
  const textMeasureCache = new Map();
  // 使い終わったスプライト表面のプール (キー: "幅バケツx高さ")。
  const spritePool = new Map();
  let spritePoolCount = 0;
  // アニメーションスタンプのデコード済みフレーム (キー: 画像URL)。
  // 同じスタンプが何度も流れるため、URL単位で共有して再デコードを避ける。
  // 上限は「フレームを保持しているエントリ」だけを数える (静止画だった
  // エントリはフレームを持たずメモリをほぼ使わないため数えない)。
  const ANIMATED_STAMP_CACHE_LIMIT = 48;
  const ANIMATED_STAMP_MAX_FRAMES = 120;
  const animatedStampCache = new Map();

  const site = {
    getScreen: () => document.querySelector(".video-player__container"),
    getBoard: () =>
      document.querySelector(".chat-scrollable-area__message-container") ||
      document.querySelector(".video-chat__message-list-wrapper ul"),
    getVideo: (player) => player?.querySelector("video") || null,
    // チャットの展開/折りたたみボタン。UI言語で aria-label が変わるため、
    // 日本語と英語の両方を候補にする。
    getExpandChatButton: () =>
      document.querySelector(
        'button[aria-label="チャットを展開"], button[aria-label="Expand chat"]',
      ),
    getCollapseChatButton: () =>
      document.querySelector(
        'button[aria-label="チャットを折りたたむ"], button[aria-label="Collapse chat"]',
      ),
  };

  // ---------------------------------------------------------------------------
  // Twitch IRC / エモート表からの取り込み
  //
  // チャット欄の DOM は読まない。匿名 IRC (justinfan) でチャンネルへ
  // JOIN し、PRIVMSG を直接受ける。公式エモートはタグの位置情報から、
  // 7TV / BetterTTV / FrankerFaceZ のエモートは各サービスの公開 API で
  // 取得した名前→画像URL の表から画像化する。
  // ---------------------------------------------------------------------------

  /** 接続先として認めない予約パス (チャンネル名ではないもの) */
  const RESERVED_PATHS = new Set([
    "directory",
    "videos",
    "video",
    "settings",
    "subscriptions",
    "inventory",
    "drops",
    "wallet",
    "friends",
    "search",
    "following",
    "esports",
    "music",
    "gaming",
    "irl",
    "prime",
    "turbo",
    "login",
    "signup",
  ]);

  /** 取り込み済みメッセージ ID の保持上限 */
  const SEEN_MESSAGE_ID_LIMIT = 2000;

  /** IRC 接続とエモート表の状態 */
  const apiState = {
    channel: null, // 現在接続しているチャンネル名 (小文字)
    socket: null,
    reconnectTimerId: null,
    reconnectDelayMs: 1000,
    generation: 0, // チャンネル切り替えのたびに増やし、古い接続を捨てる
    seenMessageIds: new Set(),
    thirdPartyEmotes: new Map(), // エモート名 → 画像URL
    emoteTableRoomId: null, // エモート表を取得済みの room-id
    archive: null, // アーカイブ再生中の状態 (下の startArchive を参照)
    archiveVideoId: null, // 取得を試みたアーカイブ動画ID
  };

  /**
   * 現在の URL からチャンネル名を取り出す。
   * twitch.tv/<channel> 形式で、予約パスでなければチャンネルとみなす。
   *
   * @returns {string|null} チャンネル名 (小文字)。配信ページでなければ null
   */
  function channelFromLocation() {
    const pathParts = location.pathname
      .split("/")
      .filter((part) => part !== "");
    if (pathParts.length !== 1) return null;
    const channel = decodeURIComponent(pathParts[0]).toLowerCase();
    if (!/^[a-z0-9_]+$/.test(channel)) return null;
    if (RESERVED_PATHS.has(channel)) return null;
    return channel;
  }

  /**
   * GM_xmlhttpRequest で JSON を取得する。
   * ページの CSP に邪魔されないよう、通常の fetch は使わない。
   *
   * @param {string} url 取得先
   * @returns {Promise<object|null>} JSON。失敗したら null
   */
  function fetchJsonViaGm(url) {
    return new Promise((resolve) => {
      if (typeof GM_xmlhttpRequest !== "function") {
        resolve(null);
        return;
      }
      GM_xmlhttpRequest({
        method: "GET",
        url,
        timeout: 15000,
        onload: (response) => {
          try {
            resolve(JSON.parse(response.responseText));
          } catch {
            resolve(null);
          }
        },
        onerror: () => resolve(null),
        ontimeout: () => resolve(null),
      });
    });
  }

  /**
   * 7TV のエモート一覧を表へ入れる。
   *
   * @param {Array<object>} emotes 7TV API の emotes 配列
   */
  function addSevenTvEmotes(emotes) {
    for (const emote of emotes ?? []) {
      const hostUrl = emote.data?.host?.url;
      const files = emote.data?.host?.files ?? [];
      if (!emote.name || !hostUrl || files.length === 0) continue;
      // 一番大きい webp (無ければ最後のファイル) を使う。
      const webpFiles = files.filter((file) => file.format === "WEBP");
      const chosenFile = (webpFiles.length ? webpFiles : files).at(-1);
      apiState.thirdPartyEmotes.set(
        emote.name,
        `https:${hostUrl}/${chosenFile.name}`,
      );
    }
  }

  /**
   * BetterTTV のエモート一覧を表へ入れる。
   *
   * @param {Array<object>} emotes BTTV API のエモート配列
   */
  function addBttvEmotes(emotes) {
    for (const emote of emotes ?? []) {
      if (!emote.code || !emote.id) continue;
      apiState.thirdPartyEmotes.set(
        emote.code,
        `https://cdn.betterttv.net/emote/${emote.id}/3x.${emote.imageType || "png"}`,
      );
    }
  }

  /**
   * FrankerFaceZ のエモートセットを表へ入れる。
   *
   * @param {object} sets FFZ API の sets オブジェクト
   */
  function addFfzEmotes(sets) {
    for (const set of Object.values(sets ?? {})) {
      for (const emoticon of set.emoticons ?? []) {
        const urls = emoticon.urls ?? {};
        const url = urls["4"] || urls["2"] || urls["1"];
        if (emoticon.name && url) {
          apiState.thirdPartyEmotes.set(
            emoticon.name,
            url.startsWith("//") ? `https:${url}` : url,
          );
        }
      }
    }
  }

  /**
   * 7TV / BTTV / FFZ のグローバル＋チャンネルエモート表を取得する。
   * 取得に失敗したサービスは飛ばす (その分だけ文字のまま流れる)。
   *
   * @param {string} roomId チャンネルの数値ID (IRC タグの room-id)
   */
  async function loadThirdPartyEmoteTable(roomId) {
    if (!roomId || apiState.emoteTableRoomId === roomId) return;
    apiState.emoteTableRoomId = roomId;
    const [sevenTvGlobal, sevenTvChannel, bttvGlobal, bttvChannel, ffzGlobal, ffzRoom] =
      await Promise.all([
        fetchJsonViaGm("https://7tv.io/v3/emote-sets/global"),
        fetchJsonViaGm(`https://7tv.io/v3/users/twitch/${roomId}`),
        fetchJsonViaGm("https://api.betterttv.net/3/cached/emotes/global"),
        fetchJsonViaGm(
          `https://api.betterttv.net/3/cached/users/twitch/${roomId}`,
        ),
        fetchJsonViaGm("https://api.frankerfacez.com/v1/set/global"),
        fetchJsonViaGm(`https://api.frankerfacez.com/v1/room/id/${roomId}`),
      ]);
    // チャンネル固有を後に上書きし、同名ならチャンネル側を優先する。
    addFfzEmotes(ffzGlobal?.sets);
    addFfzEmotes(ffzRoom?.sets);
    addBttvEmotes(bttvGlobal);
    addBttvEmotes(bttvChannel?.channelEmotes);
    addBttvEmotes(bttvChannel?.sharedEmotes);
    addSevenTvEmotes(sevenTvGlobal?.emotes);
    addSevenTvEmotes(sevenTvChannel?.emote_set?.emotes);
  }

  /**
   * IRC のタグ文字列をオブジェクトへ分解する。
   *
   * @param {string} tagText "@key=value;key=value" 形式 (@ は除く)
   * @returns {object} タグの辞書
   */
  function parseIrcTags(tagText) {
    const tags = {};
    for (const pair of tagText.split(";")) {
      const equalIndex = pair.indexOf("=");
      if (equalIndex < 0) {
        tags[pair] = "";
      } else {
        tags[pair.slice(0, equalIndex)] = pair
          .slice(equalIndex + 1)
          .replace(/\\s/g, " ")
          .replace(/\\:/g, ";")
          .replace(/\\\\/g, "\\");
      }
    }
    return tags;
  }

  /**
   * 画像パーツを作る (DOM 版 getCommentParts の画像処理と同じ形)。
   *
   * @param {string} source 画像URL
   * @param {string} alt 代替テキスト (エモート名)
   * @returns {object} 画像パーツ
   */
  function makeImagePart(source, alt) {
    const size = fontSize * config.emojiSize;
    const image = new Image();
    image.src = source;
    const animated =
      config.animateStamps && isAnimatedStampSource(source, null);
    const displayWidth = stampDisplayWidth(size, 1);
    if (animated) loadAnimatedStampFrames(source);
    return {
      type: "image",
      image,
      url: source,
      alt,
      width: displayWidth,
      size,
      aspect: 1, // 読み込み後に syncImageAspects が直す
      offset: 0,
      animated,
    };
  }

  /**
   * テキスト断片を、サードパーティエモートで分割しながらパーツへ足す。
   * エモート名は空白区切りの単語単位で照合する。
   *
   * @param {Array<object>} parts 追加先のパーツ列
   * @param {string} text テキスト断片
   * @param {{images: number}} counter 画像数のカウンタ (上限判定用)
   */
  function appendTextWithThirdPartyEmotes(parts, text, counter) {
    const pushText = (textToPush) => {
      if (!textToPush) return;
      const normalized = textToPush.replace(/\s+/g, " ");
      const previous = parts.at(-1);
      if (previous?.type === "text") {
        previous.text += normalized;
        previous.width += measureTextCached(normalized);
      } else {
        parts.push({
          type: "text",
          text: normalized,
          width: measureTextCached(normalized),
          offset: 0,
        });
      }
    };

    if (!config.showStamps || apiState.thirdPartyEmotes.size === 0) {
      pushText(text);
      return;
    }
    // 空白を保持したまま単語へ分ける。
    for (const token of text.split(/(\s+)/)) {
      if (!token) continue;
      const emoteUrl =
        counter.images < config.emojiLimit
          ? apiState.thirdPartyEmotes.get(token)
          : null;
      if (emoteUrl) {
        counter.images += 1;
        parts.push(makeImagePart(emoteUrl, token));
      } else {
        pushText(token);
      }
    }
  }

  /**
   * IRC メッセージ (タグ＋本文) からパーツ列を作る。
   * 公式エモートはタグの emotes (ID:開始-終了,...) の位置で切り分ける。
   * 位置は Unicode コードポイント単位なので、本文もコードポイント配列で扱う。
   *
   * @param {object} tags IRC タグ
   * @param {string} text 本文
   * @returns {Array<object>} パーツ列
   */
  function buildPartsFromIrcMessage(tags, text) {
    const parts = [];
    const counter = { images: 0 };
    const codePoints = Array.from(text);

    const emoteRanges = [];
    if (config.showStamps && tags.emotes) {
      for (const emoteEntry of tags.emotes.split("/")) {
        const [emoteId, rangesText] = emoteEntry.split(":");
        if (!emoteId || !rangesText) continue;
        for (const rangeText of rangesText.split(",")) {
          const [startText, endText] = rangeText.split("-");
          const start = Number(startText);
          const end = Number(endText);
          if (Number.isFinite(start) && Number.isFinite(end)) {
            emoteRanges.push({ emoteId, start, end });
          }
        }
      }
      emoteRanges.sort((a, b) => a.start - b.start);
    }

    let cursor = 0;
    for (const range of emoteRanges) {
      if (range.start < cursor) continue;
      if (range.start > cursor) {
        appendTextWithThirdPartyEmotes(
          parts,
          codePoints.slice(cursor, range.start).join(""),
          counter,
        );
      }
      const emoteName = codePoints.slice(range.start, range.end + 1).join("");
      if (counter.images < config.emojiLimit) {
        counter.images += 1;
        parts.push(
          makeImagePart(
            `https://static-cdn.jtvnw.net/emoticons/v2/${range.emoteId}/default/dark/3.0`,
            emoteName,
          ),
        );
      } else {
        appendTextWithThirdPartyEmotes(parts, emoteName, counter);
      }
      cursor = range.end + 1;
    }
    if (cursor < codePoints.length) {
      appendTextWithThirdPartyEmotes(
        parts,
        codePoints.slice(cursor).join(""),
        counter,
      );
    }

    // offset は描画側が width の累積で決めるため、ここで通し番号として振る。
    let runningOffset = 0;
    for (const part of parts) {
      part.offset = runningOffset;
      runningOffset += part.width;
    }
    return parts;
  }

  /**
   * IRC の1行を処理する。PRIVMSG だけをコメントとして取り込む。
   *
   * @param {string} line IRC の行
   */
  function handleIrcLine(line) {
    if (line.startsWith("PING")) {
      apiState.socket?.send("PONG :tmi.twitch.tv");
      return;
    }
    const match = line.match(/^(?:@(\S+) )?:\S+ (\S+) (#\S+)(?: :(.*))?$/);
    if (!match) return;
    const [, tagText, command, , trailingText] = match;
    if (command !== "PRIVMSG" || trailingText === undefined) return;

    const tags = tagText ? parseIrcTags(tagText) : {};
    if (tags["room-id"]) {
      loadThirdPartyEmoteTable(tags["room-id"]);
    }
    const messageId = tags.id;
    if (messageId) {
      if (apiState.seenMessageIds.has(messageId)) return;
      apiState.seenMessageIds.add(messageId);
      if (apiState.seenMessageIds.size > SEEN_MESSAGE_ID_LIMIT) {
        apiState.seenMessageIds.delete(
          apiState.seenMessageIds.values().next().value,
        );
      }
    }
    const parts = buildPartsFromIrcMessage(tags, trailingText);
    core.attachComment(parts);
  }


  /**
   * 現在の URL からアーカイブ動画IDを取り出す。
   * twitch.tv/videos/<数字> 形式。
   *
   * @returns {string|null} 動画ID。アーカイブページでなければ null
   */
  function archiveVideoIdFromLocation() {
    const pathParts = location.pathname
      .split("/")
      .filter((part) => part !== "");
    if (pathParts.length !== 2 || pathParts[0] !== "videos") return null;
    if (!/^\d+$/.test(pathParts[1])) return null;
    return pathParts[1];
  }

  /**
   * アーカイブのコメント1件 (GraphQL の node) からパーツ列を作る。
   * 公式エモートは fragments の emote 付き断片で届く。
   *
   * @param {object} node VideoCommentsByOffsetOrCursor の node
   * @returns {Array<object>} パーツ列
   */
  function buildPartsFromVodNode(node) {
    const parts = [];
    const counter = { images: 0 };
    for (const fragment of node.message?.fragments ?? []) {
      const emoteId = fragment.emote?.emoteID;
      if (emoteId && config.showStamps && counter.images < config.emojiLimit) {
        counter.images += 1;
        parts.push(
          makeImagePart(
            `https://static-cdn.jtvnw.net/emoticons/v2/${emoteId}/default/dark/3.0`,
            fragment.text ?? "",
          ),
        );
      } else if (fragment.text) {
        appendTextWithThirdPartyEmotes(parts, fragment.text, counter);
      }
    }
    let runningOffset = 0;
    for (const part of parts) {
      part.offset = runningOffset;
      runningOffset += part.width;
    }
    return parts;
  }

  /**
   * アーカイブのコメントを再生位置に合わせて流す。
   * Web版プレイヤーが使う GraphQL (VideoCommentsByOffsetOrCursor) を
   * 再生位置のオフセット指定で引き、少し先まで取得しておいて
   * 再生位置に到達したものから流す。シークしたら取り直す。
   *
   * @param {string} videoId 動画ID
   * @param {number} generation 世代番号
   */
  function startArchive(videoId, generation) {
    // 描画側が掴んでいる本命の動画を優先する (ページ先頭の video は
    // プレビュー等の別要素のことがある)。
    const initialVideo =
      video?.isConnected ? video : document.querySelector("video");
    const archive = {
      videoId,
      buffer: [], // {offsetSeconds, node} の列 (時刻順)
      history: [], // 表示済みコメント (後方シークで再利用する)
      // 途中から開いた場合は現在の再生位置から取得を始める。
      fetchedFromOffset: initialVideo?.currentTime ?? 0,
      fetchedUntilOffset: initialVideo?.currentTime ?? 0,
      lastCurrentTime: initialVideo?.currentTime ?? null,
      fetching: false,
      // 取得範囲を取り直すたびに増やす。シーク前に投げた取得の応答が
      // 遅れて返ってきても、取得済み範囲の計算へ混ぜないための世代。
      fetchEpoch: 0,
      timerId: null,
      offsetCounts: new Map(), // 同じ秒のコメント数 (表示タイミング分散用)
      nextFetchAt: 0, // 取得失敗時の再試行時刻 (連打防止)
    };
    apiState.archive = archive;
    archive.timerId = setInterval(() => {
      tickArchive(archive, generation);
    }, 100);
  }

  /**
   * アーカイブ再生の定期処理。先読みと、再生位置に来たコメントの表示。
   *
   * @param {object} archive アーカイブ状態
   * @param {number} generation 世代番号
   */
  function tickArchive(archive, generation) {
    if (generation !== apiState.generation) return;
    const videoElement =
      video?.isConnected ? video : document.querySelector("video");
    if (!videoElement || !Number.isFinite(videoElement.currentTime)) return;
    const currentTime = videoElement.currentTime;

    if (
      archive.lastCurrentTime !== null &&
      Math.abs(currentTime - archive.lastCurrentTime) > 3
    ) {
      // シーク先が取得済み範囲内ならバッファを捨てずに再利用する
      // (捨てると再取得の待ち時間だけコメントが止まる)。
      // 範囲外なら、未来ぶんのバッファは残しつつシーク先から取得し直す。
      // ここで取得済み扱いにすると、未取得区間が空白のまま流れない。
      archive.buffer = [...archive.history, ...archive.buffer]
        .filter((entry) => entry.displayOffsetSeconds >= currentTime - 2)
        .sort((a, b) => a.displayOffsetSeconds - b.displayOffsetSeconds);
      if (
        currentTime < archive.fetchedFromOffset - 2 ||
        currentTime > archive.fetchedUntilOffset
      ) {
        archive.fetchedFromOffset = currentTime;
        archive.fetchedUntilOffset = currentTime;
        // シーク前に投げた取得の応答を捨てる。捨てないと、古い応答が
        // 取得済み範囲をシーク先より先へ進めてしまい、シーク先付近の
        // コメントが未取得のまま空白になってしばらく流れない。
        archive.fetchEpoch += 1;
        archive.nextFetchAt = 0;
      }
      archive.history = [];
      apiState.seenMessageIds.clear();
    }

    // 取得位置が再生位置より大きく遅れていたら、現在位置へ跳ばして
    // 自己回復する (開始時に動画要素を掴めていない場合など)。
    // 遅れた分は表示対象外なので、跳ばしても失うものはない。
    if (archive.fetchedUntilOffset < currentTime - 30) {
      console.warn(
        "[TwitchScrollApi] アーカイブ取得位置を現在位置へ合わせ直した:",
        {
          currentTime,
          fetchedFromOffset: archive.fetchedFromOffset,
          fetchedUntilOffset: archive.fetchedUntilOffset,
        },
      );
      archive.buffer = [];
      archive.history = [];
      archive.fetchedFromOffset = currentTime;
      archive.fetchedUntilOffset = currentTime;
      archive.fetchEpoch += 1;
      archive.nextFetchAt = 0;
      apiState.seenMessageIds.clear();
    }
    archive.lastCurrentTime = currentTime;

    fetchArchiveAhead(archive, generation, currentTime);

    while (archive.buffer.length > 0) {
      const head = archive.buffer[0];
      if (head.displayOffsetSeconds > currentTime + 0.2) break;
      archive.buffer.shift();
      archive.history.push(head);
      if (archive.history.length > 5000) archive.history.shift();
      if (head.offsetSeconds < currentTime - 10) continue;
      const nodeId = head.node.id;
      if (nodeId) {
        if (apiState.seenMessageIds.has(nodeId)) continue;
        apiState.seenMessageIds.add(nodeId);
      }
      core.attachComment(buildPartsFromVodNode(head.node));
    }
  }

  /**
   * 再生位置の少し先までのコメントを GraphQL で取得してバッファへ入れる。
   *
   * @param {object} archive アーカイブ状態
   * @param {number} generation 世代番号
   * @param {number} currentTime 現在の再生位置 (秒)
   */
  async function fetchArchiveAhead(archive, generation, currentTime) {
    if (archive.fetching) return;
    if (Date.now() < archive.nextFetchAt) return;
    if (archive.fetchedUntilOffset >= currentTime + 180) return;
    archive.fetching = true;
    const fetchEpoch = archive.fetchEpoch;
    try {
      for (let attempt = 0; attempt < 4; attempt += 1) {
        if (generation !== apiState.generation) return;
        if (fetchEpoch !== archive.fetchEpoch) return;
        if (archive.fetchedUntilOffset >= currentTime + 180) break;
        const response = await fetch("https://gql.twitch.tv/gql", {
          method: "POST",
          signal: AbortSignal.timeout(10000),
          headers: {
            "Content-Type": "application/json",
            "Client-ID": "kd1unb4b3q4t58fwlpcbzcbnm76a8fp",
          },
          body: JSON.stringify({
            operationName: "VideoCommentsByOffsetOrCursor",
            variables: {
              videoID: archive.videoId,
              contentOffsetSeconds: Math.floor(archive.fetchedUntilOffset),
            },
            extensions: {
              persistedQuery: {
                version: 1,
                sha256Hash:
                  "b70a3591ff0f4e0313d126c6a1502d79a1c02baebb288227c582044aa76adf6a",
              },
            },
          }),
        });
        // シークで取得範囲を取り直していたら、この応答は捨てる。
        if (fetchEpoch !== archive.fetchEpoch) return;
        if (!response.ok) {
          console.warn("[TwitchScrollApi] アーカイブ取得失敗: HTTP", response.status);
          archive.nextFetchAt = Date.now() + 5000;
          break;
        }
        const responseJson = await response.json();
        if (generation !== apiState.generation) return;
        if (fetchEpoch !== archive.fetchEpoch) return;
        const videoData = responseJson?.data?.video;
        if (!videoData) {
          console.warn("[TwitchScrollApi] アーカイブ取得失敗: 応答に動画データなし");
          archive.nextFetchAt = Date.now() + 5000;
          break;
        }
        // チャンネルIDが分かるので、外部エモート表も引いておく。
        const roomId = videoData.creator?.id;
        if (roomId) loadThirdPartyEmoteTable(roomId);
        const edges = videoData.comments?.edges ?? [];
        let lastOffset = null;
        for (const edge of edges) {
          const node = edge?.node;
          if (!node || !Number.isFinite(node.contentOffsetSeconds)) continue;
          lastOffset = node.contentOffsetSeconds;
          if (node.contentOffsetSeconds >= archive.fetchedUntilOffset - 1) {
            // 時刻は秒単位でしか分からないので、同じ秒のコメントは
            // 1秒の中へ少しずつずらして流す (一斉に流れるのを防ぐ)。
            const sameSecondCount =
              archive.offsetCounts.get(node.contentOffsetSeconds) ?? 0;
            archive.offsetCounts.set(
              node.contentOffsetSeconds,
              sameSecondCount + 1,
            );
            archive.buffer.push({
              offsetSeconds: node.contentOffsetSeconds,
              displayOffsetSeconds:
                node.contentOffsetSeconds +
                Math.min(sameSecondCount * 0.15, 0.9),
              node,
            });
          }
        }
        archive.buffer.sort((a, b) => a.displayOffsetSeconds - b.displayOffsetSeconds);
        if (!videoData.comments?.pageInfo?.hasNextPage) {
          archive.fetchedUntilOffset = currentTime + 3600;
          break;
        }
        if (lastOffset !== null && lastOffset >= archive.fetchedUntilOffset) {
          archive.fetchedUntilOffset = lastOffset + 1;
        } else {
          archive.fetchedUntilOffset += 30;
        }
        // 直近60秒ぶん確保できたら、残りの先読みは間隔を空けて行う。
        if (archive.fetchedUntilOffset >= currentTime + 60) {
          archive.nextFetchAt = Date.now() + 1500;
          break;
        }
      }
    } catch (error) {
      // シーク前の取得の失敗で、シーク先の取得まで遅らせない。
      if (fetchEpoch !== archive.fetchEpoch) return;
      // タイムアウト等。少し待ってから再試行する (連打で悪化させない)。
      console.warn("[TwitchScrollApi] アーカイブ取得失敗:", error);
      archive.nextFetchAt = Date.now() + 5000;
    } finally {
      archive.fetching = false;
    }
  }

  /**
   * IRC 接続を止める (チャンネル切り替え・離脱時)。
   */
  function disconnectIrc() {
    apiState.generation += 1;
    apiState.channel = null;
    if (apiState.reconnectTimerId !== null) {
      clearTimeout(apiState.reconnectTimerId);
      apiState.reconnectTimerId = null;
    }
    if (apiState.socket) {
      apiState.socket.onclose = null;
      apiState.socket.close();
      apiState.socket = null;
    }
    if (apiState.archive?.timerId != null) {
      clearInterval(apiState.archive.timerId);
    }
    apiState.archive = null;
    apiState.archiveVideoId = null;
    apiState.seenMessageIds.clear();
    apiState.thirdPartyEmotes.clear();
    apiState.emoteTableRoomId = null;
  }

  /**
   * 現在の URL のチャンネルへ匿名 IRC 接続する。
   * 既に同じチャンネルへ接続中なら何もしない。
   */
  function ensureIrcConnection() {
    const archiveVideoId = archiveVideoIdFromLocation();
    if (archiveVideoId) {
      if (apiState.archiveVideoId === archiveVideoId) return;
      disconnectIrc();
      apiState.archiveVideoId = archiveVideoId;
      startArchive(archiveVideoId, apiState.generation);
      return;
    }
    const channel = channelFromLocation();
    if (channel === apiState.channel && !apiState.archive) return;
    disconnectIrc();
    if (!channel) return;
    apiState.channel = channel;
    const generation = apiState.generation;

    const socket = new WebSocket("wss://irc-ws.chat.twitch.tv:443");
    apiState.socket = socket;
    socket.onopen = () => {
      const anonymousNick = `justinfan${Math.floor(10000 + Math.random() * 90000)}`;
      socket.send("CAP REQ :twitch.tv/tags twitch.tv/commands");
      socket.send("PASS SCHMOOPIIE");
      socket.send(`NICK ${anonymousNick}`);
      socket.send(`JOIN #${channel}`);
      apiState.reconnectDelayMs = 1000;
    };
    socket.onmessage = (event) => {
      // 1フレームに複数行入ることがある。
      for (const line of String(event.data).split("\r\n")) {
        if (line) handleIrcLine(line);
      }
    };
    socket.onclose = () => {
      if (generation !== apiState.generation) return;
      apiState.reconnectTimerId = setTimeout(() => {
        if (generation !== apiState.generation) return;
        apiState.channel = null;
        ensureIrcConnection();
      }, apiState.reconnectDelayMs);
      apiState.reconnectDelayMs = Math.min(apiState.reconnectDelayMs * 2, 30000);
    };
    socket.onerror = () => {
      socket.close();
    };
  }

  const core = {
    start() {
      core.addStyle();
      core.registerMenu();
      core.observePage();
      core.queueDiscovery();
      core.startWatchdog();
    },

    // ページ監視 (MutationObserver) が取りこぼしたプレイヤー/チャット欄の
    // 差し替えを、数秒間隔の軽い確認で拾う保険。
    startWatchdog() {
      if (watchdogTimer) return;
      watchdogTimer = setInterval(() => {
        if (!screen) return;
        const currentBoard = site.getBoard();
        if (
          !screen.isConnected ||
          !board?.isConnected ||
          !video?.isConnected ||
          (currentBoard && currentBoard !== board)
        ) {
          core.queueDiscovery();
          return;
        }
        ensureIrcConnection();
      }, 3000);
    },

    registerMenu() {
      if (typeof GM_registerMenuCommand === "function") {
        GM_registerMenuCommand("コメントスクロール設定", core.openSettings);
      }
    },

    observePage() {
      if (pageObserver || !document.body) return;
      pageObserver = new MutationObserver(core.handlePageMutations);
      // head内の更新はプレイヤー再生成と無関係なため、bodyだけを監視する。
      pageObserver.observe(document.body, {
        childList: true,
        subtree: true,
      });
      window.addEventListener("popstate", core.queueDiscovery);
      window.addEventListener("hashchange", core.queueDiscovery);
      window.addEventListener("pagehide", core.teardown);
    },

    handlePageMutations(mutations) {
      const playerWasReplaced =
        !screen?.isConnected || !board?.isConnected || !video?.isConnected;
      const urlChanged = mountedUrl !== location.href;
      if (
        playerWasReplaced ||
        urlChanged ||
        mutations.some(core.isRelevantPageMutation)
      ) {
        core.queueDiscovery();
      }
    },

    isRelevantPageMutation(mutation) {
      for (const node of mutation.addedNodes) {
        if (!(node instanceof Element)) continue;
        if (node.matches(PLAYER_SELECTOR)) return true;
        // チャット本文やプレイヤーUIの更新は専用の監視で処理済み。
        // ここで子孫検索をしないことで、高速チャット時の走査を避ける。
        if (board?.contains(node) || screen?.contains(node)) continue;
        if (node.querySelector(PLAYER_SELECTOR)) return true;
      }
      return false;
    },

    queueDiscovery() {
      if (discoveryQueued) return;
      discoveryQueued = true;
      requestAnimationFrame(() => {
        discoveryQueued = false;
        core.mountIfNeeded();
      });
    },

    mountIfNeeded() {
      const nextScreen = site.getScreen();
      const nextBoard = site.getBoard();
      const nextVideo = site.getVideo(nextScreen);
      const urlChanged = mountedUrl !== location.href;

      if (!nextScreen || !nextBoard || !nextVideo) return;
      if (
        nextScreen === screen &&
        nextBoard === board &&
        nextVideo === video &&
        !urlChanged &&
        canvas
      )
        return;

      core.teardownPlayer();
      screen = nextScreen;
      board = nextBoard;
      video = nextVideo;
      mountedUrl = location.href;
      core.initialize();
    },

    initialize() {

      canvas = document.createElement("canvas");
      canvas.id = SCRIPT_NAME;
      canvas.setAttribute("aria-hidden", "true");
      screen.appendChild(canvas);
      context = canvas.getContext("2d");

      core.resizeCanvas();
      core.resetLines();
      resizeObserver = new ResizeObserver(() => {
        const oldViewport = { ...viewport };
        if (core.resizeCanvas()) {
          // サイズ変更ではコメントを消さず、位置を新しい画面へ写し替える。
          core.remapCommentsAfterResize(oldViewport);
        }
      });
      resizeObserver.observe(screen);

      ensureIrcConnection();
      core.bindVideoPlayback();
      core.installControls();
      core.startAnimation();
    },

    teardown() {
      pageObserver?.disconnect();
      pageObserver = null;
      core.teardownPlayer();
    },

    teardownPlayer() {
      core.stopAnimation();
      resizeObserver?.disconnect();
      resizeObserver = null;
      removeVideoListeners?.();
      removeVideoListeners = null;
      if (controlsFrame) cancelAnimationFrame(controlsFrame);
      if (menuFrame) cancelAnimationFrame(menuFrame);
      controlsFrame = null;
      menuFrame = null;

      core.releaseAllSprites();
      canvas?.remove();
      canvas = null;
      context = null;
      fontSize = 0;
      laneHeight = 0;
      textAscent = 0;
      textDescent = 0;
      viewport = { width: 0, height: 0, pixelRatio: 1 };
      lines = [];
      activeCommentTotal = 0;
      dirtyRows.clear();
      frameActiveRows.clear();
      needsFullClear = false;
      document
        .querySelector(`#${SCRIPT_NAME}ChatButton`)
        ?.closest(`[data-from="${SCRIPT_NAME}"]`)
        ?.remove();
    },

    resizeCanvas() {
      if (!screen || !canvas || !context) return false;
      const width = Math.round(screen.clientWidth);
      const height = Math.round(screen.clientHeight);
      if (!width || !height) return false;
      // 内部解像度の上限: 4K + 高DPRでもバッファが際限なく大きくならないよう、
      // 実効 pixelRatio を「Canvas最大幅 / 表示幅」で頭打ちにする。
      // スプライトもこの実効 pixelRatio で作るため、自動的に同じ解像度へ揃う。
      let pixelRatio = window.devicePixelRatio || 1;
      if (config.canvasMaxWidth > 0) {
        pixelRatio = Math.min(pixelRatio, config.canvasMaxWidth / width);
      }
      if (!Number.isFinite(pixelRatio) || pixelRatio <= 0) pixelRatio = 1;
      if (
        width === viewport.width &&
        height === viewport.height &&
        pixelRatio === viewport.pixelRatio
      )
        return false;

      viewport = { width, height, pixelRatio };
      canvas.width = Math.round(width * pixelRatio);
      canvas.height = Math.round(height * pixelRatio);
      applyDrawingSettings();
      return true;
    },

    resetLines() {
      // 破棄するコメントのスプライトはプールへ返し、カウンタもリセットする。
      core.releaseAllSprites();
      activeCommentTotal = 0;
      pendingComments.length = 0;
      const availableRows = availableLaneCount();
      const targetLines =
        config.maxLines === 0
          ? availableRows
          : Math.min(config.maxLines, availableRows);

      lines = Array.from({ length: targetLines }, () => []);
      laneLastAddedAt = Array(lines.length).fill(-Infinity);
      sequentialNextLaneIndex = 0;
      dirtyRows.clear();
      frameActiveRows.clear();
      needsFullClear = true;
    },

    // 動画部分のサイズ変更時に、流れているコメントを消さずに引き継ぐ。
    // 各コメントは「進んだ距離の割合 (進行割合)」を保ったまま、
    // 新しい画面幅での位置・速度・レーン判定の残り時間を計算し直す。
    // レーン数が減った場合だけ、はみ出したレーンのコメントを破棄する。
    remapCommentsAfterResize(oldViewport) {
      if (!lines.length || !(oldViewport.width > 0)) {
        core.resetLines();
        return;
      }
      const newWidth = viewport.width;
      const availableRows = availableLaneCount();
      const targetLines =
        config.maxLines === 0
          ? availableRows
          : Math.min(config.maxLines, availableRows);

      if (targetLines < lines.length) {
        for (let index = targetLines; index < lines.length; index += 1) {
          for (const record of lines[index]) {
            activeCommentTotal -= 1;
            core.releaseSprite(record.sprite);
            record.sprite = null;
          }
        }
        lines.length = targetLines;
        laneLastAddedAt.length = targetLines;
      }
      while (lines.length < targetLines) {
        lines.push([]);
        laneLastAddedAt.push(-Infinity);
      }

      const durationMs = config.duration * 1000;
      for (let index = 0; index < lines.length; index += 1) {
        const rowTop = laneAreaTop() + laneHeight * index;
        for (const record of lines[index]) {
          const oldTrackWidth = oldViewport.width + record.width;
          const progress = Math.min(
            1,
            Math.max(0, (oldViewport.width - record.left) / oldTrackWidth),
          );
          const newTrackWidth = newWidth + record.width;
          record.pixelsPerMs = newTrackWidth / durationMs;
          record.left = newWidth - progress * newTrackWidth;
          record.reveal =
            (record.left + record.width - newWidth) / record.pixelsPerMs;
          record.touch = record.left / record.pixelsPerMs;
          record.rowTop = rowTop;
          record.top =
            rowTop +
            (laneHeight - textAscent - textDescent) / 2 +
            textAscent;
        }
      }
      // Canvas はサイズ変更で消えているため、次フレームは全面消去から始める。
      dirtyRows.clear();
      frameActiveRows.clear();
      needsFullClear = true;
    },

    releaseAllSprites() {
      for (const row of lines) {
        for (const record of row) core.releaseSprite(record.sprite);
      }
    },

    releaseSprite(sprite) {
      if (!sprite) return;
      if (spritePoolCount >= SPRITE_POOL_LIMIT) return;
      const stack = spritePool.get(sprite.poolKey);
      if (stack) stack.push(sprite.surface);
      else spritePool.set(sprite.poolKey, [sprite.surface]);
      spritePoolCount += 1;
    },

    acquireSpriteSurface(logicalWidth, logicalHeight, scale) {
      // 幅はバケツ単位に切り上げてプールのヒット率を上げる。
      // 実際の描画は drawImage のソース矩形で論理サイズ分だけ切り出す。
      const bucketWidth =
        Math.ceil(logicalWidth / SPRITE_BUCKET_WIDTH) * SPRITE_BUCKET_WIDTH;
      const poolKey = `${bucketWidth}x${logicalHeight}x${scale}`;
      const stack = spritePool.get(poolKey);
      let surface;
      if (stack?.length) {
        surface = stack.pop();
        spritePoolCount -= 1;
      } else if (typeof OffscreenCanvas === "function") {
        surface = new OffscreenCanvas(
          Math.ceil(bucketWidth * scale),
          Math.ceil(logicalHeight * scale),
        );
      } else {
        surface = document.createElement("canvas");
        surface.width = Math.ceil(bucketWidth * scale);
        surface.height = Math.ceil(logicalHeight * scale);
      }
      return { surface, poolKey };
    },

    addStyle() {
      let style = document.getElementById(STYLE_ID);
      if (style) return;
      style = document.createElement("style");
      style.id = STYLE_ID;
      style.textContent = `
        canvas#${SCRIPT_NAME} {
          pointer-events: none;
          position: absolute;
          inset: 0;
          width: 100%;
          height: 100%;
          opacity: 1;
          z-index: 99999;
        }
        /* Kickコメントスクロール（API版）の設定パネルと同じ見た目にそろえる。 */
        dialog#${SCRIPT_NAME}Settings {
          position: fixed;
          top: 64px;
          right: 16px;
          margin: 0;
          color: #e8ecef;
          background: #1f2428;
          border: 1px solid #3a4249;
          border-radius: 10px;
          padding: 14px 16px;
          width: min(92vw, 320px);
          max-height: calc(100vh - 80px);
          overflow-y: auto;
          font: 13px/1.5 sans-serif;
          box-shadow: 0 8px 28px rgba(0, 0, 0, .5);
        }
        dialog#${SCRIPT_NAME}Settings::backdrop { background: rgba(0, 0, 0, .25); }
        #${SCRIPT_NAME}Settings form { display: grid; gap: 6px; }
        #${SCRIPT_NAME}Settings h2 { font-size: 14px; font-weight: bold; margin: 0 0 4px; }
        #${SCRIPT_NAME}Settings label {
          display: flex;
          align-items: center;
          justify-content: space-between;
          gap: 10px;
          min-height: 26px;
        }
        #${SCRIPT_NAME}Settings input, #${SCRIPT_NAME}Settings select {
          box-sizing: border-box;
          width: 110px;
          flex: none;
          font: inherit;
          background: #12161a;
          color: #e8ecef;
          border: 1px solid #3a4249;
          border-radius: 6px;
          padding: 4px 6px;
          text-align: right;
        }
        #${SCRIPT_NAME}Settings input[type="text"] { width: 160px; text-align: left; }
        #${SCRIPT_NAME}Settings input[type="color"] { width: 64px; height: 26px; padding: 2px; }
        #${SCRIPT_NAME}Settings input[type="checkbox"] { width: 16px; height: 16px; margin: 0; padding: 0; }
        #${SCRIPT_NAME}Settings .${SCRIPT_NAME}-buttons {
          display: flex;
          justify-content: flex-end;
          gap: 8px;
          margin-top: 10px;
        }
        #${SCRIPT_NAME}Settings .${SCRIPT_NAME}-buttons button {
          background: #2c343b;
          color: #e8ecef;
          border: 1px solid #3a4249;
          border-radius: 6px;
          padding: 5px 10px;
          font: inherit;
          cursor: pointer;
        }
      `;
      (document.head || document.documentElement).appendChild(style);
    },

    attachComment(parts) {
      if (!config.show) return;
      if (!parts.length) return;
      if (!core.passesCommentFilters(parts)) return;
      if (
        config.maxActiveComments > 0 &&
        core.activeCommentCount() >= config.maxActiveComments
      )
        return;

      const width = parts.reduce((total, part) => total + part.width, 0);
      if (!width || !Number.isFinite(width)) return;

      // 速度と寿命 (pixelsPerMs / life / reveal / touch) は、配置が
      // 決まる時点で tryPlaceComment が計算する。待ち行列で待つ間に
      // リサイズがあっても、置かれた時点の画面幅で計算される。
      const record = {
        parts,
        width,
        life: 0,
        left: viewport.width,
        pixelsPerMs: 0,
        reveal: 0,
        touch: 0,
        queuedAt: 0,
        top: 0,
        sprite: null,
        imageLoadBound: false,
        spriteRebuildQueued: false,
        hasAnimatedStamp: parts.some(
          (part) => part.type === "image" && part.animated,
        ),
      };

      const now = performance.now();
      if (core.tryPlaceComment(record, now, false)) return;

      if (config.overflowMode === "overlap" && config.overflowGraceSec <= 0) {
        // 猶予なしの「重ねて流す」は、その場で重ね配置を試みる。
        if (core.tryPlaceComment(record, now, true)) return;
      }

      if (config.overflowMode === "wait" || config.overflowGraceSec > 0) {
        // 「空くまで待つ」、または猶予つきの「捨てる／重ねて流す」:
        // 待ち行列へ入れて毎フレーム再試行する (placePendingComments)。
        // 猶予を過ぎても置けないときの扱いは overflowMode に従う。
        // 上限を超えた分は古いものから捨てる。
        record.queuedAt = now;
        pendingComments.push(record);
        if (pendingComments.length > PENDING_COMMENTS_LIMIT)
          pendingComments.shift();
        core.startAnimation();
        return;
      }
      // 猶予なしの "drop" のときはここで破棄される (従来通りの間引き)。
    },

    // コメントのレーン配置を試みる。配置できたら true。
    // allowOverlap が true で通常配置が全滅したときは、一番早く空く
    // レーン (最後のコメントの残り寿命が一番短いレーン) へ重ねて流す。
    // 衝突回避と最小投入間隔は重ね配置では無視するが、レーンごとの
    // 最大数だけは上限として守る。
    tryPlaceComment(record, now, allowOverlap) {
      // 速度と寿命は、配置を試みる時点の画面幅と設定で計算する。
      // 衝突回避の判定が record.pixelsPerMs / touch を参照するため、
      // レーン走査より前に済ませる。再試行のたびに計算し直すので、
      // 待ち行列で待つ間にリサイズがあっても置かれた時点の値になる。
      const durationMs = config.duration * 1000;
      record.left = viewport.width;
      record.pixelsPerMs = (viewport.width + record.width) / durationMs;
      record.life = durationMs;
      record.reveal = record.width / record.pixelsPerMs;
      record.touch = viewport.width / record.pixelsPerMs;

      const placeIntoLane = (index) => {
        record.rowTop = laneAreaTop() + laneHeight * index;
        record.top =
          record.rowTop +
          (laneHeight - textAscent - textDescent) / 2 +
          textAscent;
        core.rasterizeComment(record);
        lines[index].push(record);
        activeCommentTotal += 1;
        laneLastAddedAt[index] = now;
        if (config.placement === "sequential" && lines.length > 0)
          sequentialNextLaneIndex = (index + 1) % lines.length;
        core.startAnimation();
      };

      const isLaneAvailable = (index) => {
        const row = lines[index];
        const previous = row.at(-1);
        if (
          config.maxCommentsPerLane > 0 &&
          row.length >= config.maxCommentsPerLane
        )
          return false;
        if (now - laneLastAddedAt[index] < config.minLaneInterval * 1000)
          return false;
        return (
          !previous ||
          (previous.reveal <= 0 && previous.pixelsPerMs > record.pixelsPerMs) ||
          (previous.life < record.touch &&
            previous.pixelsPerMs < record.pixelsPerMs)
        );
      };

      if (config.placement === "spread") {
        // 置けるレーンの中で、直前コメントの末尾が一番左にある
        // (＝最も空いている) レーンを選ぶ。空レーンが最優先で、
        // 同点なら上を優先する。コメントに間が空くと上のレーンが
        // 先に空くため、一番下まで行かず自然に上へ戻る。
        let bestIndex = -1;
        let smallestTail = Infinity;
        for (let index = 0; index < lines.length; index += 1) {
          if (!isLaneAvailable(index)) continue;
          const previous = lines[index].at(-1);
          const tail = previous ? previous.left + previous.width : -Infinity;
          if (tail < smallestTail) {
            smallestTail = tail;
            bestIndex = index;
          }
        }
        if (bestIndex >= 0) {
          placeIntoLane(bestIndex);
          return true;
        }
      } else if (config.placement === "sequential") {
        // 前回置いたレーンの一つ下から順に探し、一番下の次は
        // 一番上へ戻る。置けないレーンは飛ばす。
        if (lines.length > 0) {
          const firstIndex = sequentialNextLaneIndex % lines.length;
          for (let offset = 0; offset < lines.length; offset += 1) {
            const index = (firstIndex + offset) % lines.length;
            if (!isLaneAvailable(index)) continue;
            placeIntoLane(index);
            return true;
          }
        }
      } else {
        for (const index of core.getLaneOrder()) {
          if (!isLaneAvailable(index)) continue;
          placeIntoLane(index);
          return true;
        }
      }

      if (!allowOverlap) return false;

      let bestIndex = -1;
      let bestRemainingLife = Infinity;
      for (let index = 0; index < lines.length; index += 1) {
        const row = lines[index];
        if (
          config.maxCommentsPerLane > 0 &&
          row.length >= config.maxCommentsPerLane
        )
          continue;
        const previous = row.at(-1);
        const remainingLife = previous ? previous.life : 0;
        if (remainingLife < bestRemainingLife) {
          bestRemainingLife = remainingLife;
          bestIndex = index;
        }
      }
      if (bestIndex < 0) return false;
      placeIntoLane(bestIndex);
      return true;
    },

    // 待ち行列から、置けるようになったコメントを先頭から順にレーンへ
    // 出す。先頭が置けなければ後ろも待たせる (順番を保つため)。
    // overflowMode が "wait" のときは空くまで待ち続ける。"drop" /
    // "overlap" のときは overflowGraceSec の猶予だけ待ち、過ぎたら
    // 捨てる／重ねて流す。同時表示数の上限もここで守る。
    placePendingComments() {
      if (!pendingComments.length) return;
      const now = performance.now();
      const graceMillis = config.overflowGraceSec * 1000;
      while (pendingComments.length) {
        if (
          config.maxActiveComments > 0 &&
          core.activeCommentCount() >= config.maxActiveComments
        )
          break;
        const record = pendingComments[0];
        if (core.tryPlaceComment(record, now, false)) {
          pendingComments.shift();
          continue;
        }
        if (config.overflowMode === "wait") break;
        if (now - record.queuedAt < graceMillis) break;
        // 猶予を過ぎた先頭コメントを、モードに従って処分する。
        if (config.overflowMode === "drop") {
          pendingComments.shift();
          continue;
        }
        // "overlap": 重ね配置でも入らない (全レーンが最大数) ときは、
        // あきらめず次フレームで再試行する。
        if (!core.tryPlaceComment(record, now, true)) break;
        pendingComments.shift();
      }
    },

    getLaneOrder() {
      // "spread" / "sequential" は tryPlaceComment 側で扱うため、ここでは扱わない。
      // 使い回しバッファへ書き込み、呼び出し側は直ちに走査する前提で返す。
      laneOrderBuffer.length = lines.length;
      if (config.placement === "top") {
        for (let index = 0; index < lines.length; index += 1)
          laneOrderBuffer[index] = index;
        return laneOrderBuffer;
      }
      if (config.placement === "bottom") {
        for (let index = 0; index < lines.length; index += 1)
          laneOrderBuffer[index] = lines.length - index - 1;
        return laneOrderBuffer;
      }

      let write = 0;
      const leftCenter = Math.floor((lines.length - 1) / 2);
      const rightCenter = Math.ceil((lines.length - 1) / 2);
      for (let offset = 0; write < lines.length; offset += 1) {
        const left = leftCenter - offset;
        const right = rightCenter + offset;
        if (left >= 0) laneOrderBuffer[write++] = left;
        if (right < lines.length && right !== left)
          laneOrderBuffer[write++] = right;
      }
      return laneOrderBuffer;
    },

    activeCommentCount() {
      // カウンタ参照のみ (O(1))。増減は投入時と寿命切れ除去時に行う。
      return activeCommentTotal;
    },

    passesCommentFilters(parts) {
      const text = parts
        .filter((part) => part.type === "text")
        .map((part) => part.text)
        .join("")
        .trim();
      if (text.length < config.minCommentLength) return false;
      if (
        config.ignoreEmojiOnly &&
        !text &&
        parts.some((part) => part.type === "image")
      )
        return false;
      if (config.ignoreCommands && text.startsWith("!")) return false;
      if (config.ignoreLinks && /(?:https?:\/\/|www\.)/i.test(text))
        return false;

      return !blockedWordFilters.some((word) => text.includes(word));
    },

    // 読み込み済みの画像があれば、その自然サイズからアスペクト比を
    // 確定して表示幅へ反映する。取り込み時点で比率が分からなかった
    // 画像 (読み込み中だったもの) のための後追い処理。
    syncImageAspects(record) {
      let changed = false;
      for (const part of record.parts) {
        if (part.type !== "image") continue;
        if (
          !part.image.complete ||
          !part.image.naturalWidth ||
          !part.image.naturalHeight
        )
          continue;
        const aspect = part.image.naturalWidth / part.image.naturalHeight;
        if (Math.abs(aspect - part.aspect) > 0.01) {
          part.aspect = aspect;
          part.width = stampDisplayWidth(part.size, aspect);
          changed = true;
        }
      }
      if (changed) core.relayoutRecord(record);
    },

    // 部品幅の変化に合わせて、部品オフセットとコメント全体の幅・
    // 速度・残り時間を計算し直す (現在位置はそのまま維持する)。
    relayoutRecord(record) {
      let offset = 0;
      for (const part of record.parts) {
        part.offset = offset;
        offset += part.width;
      }
      if (offset === record.width) return;
      record.width = offset;
      const durationMs = config.duration * 1000;
      record.pixelsPerMs = (viewport.width + record.width) / durationMs;
      record.reveal =
        (record.left + record.width - viewport.width) / record.pixelsPerMs;
      record.touch = record.left / record.pixelsPerMs;
      record.life = (record.left + record.width) / record.pixelsPerMs;
    },

    rasterizeComment(record) {
      core.syncImageAspects(record);
      const previousSprite = record.sprite;
      record.sprite = core.createCommentSprite(record);
      if (previousSprite) core.releaseSprite(previousSprite);
      if (record.imageLoadBound) return;
      record.imageLoadBound = true;
      // 画像の読み込み完了を監視する。静止画はスプライトの焼き直し、
      // アニメーションスタンプは表示幅 (アスペクト比) の確定が目的。
      // 複数画像が相次いで読み込まれても、再ラスタライズは rAF で
      // フレームあたり1回にまとめる。
      const scheduleRebuild = () => {
        if (record.life <= 0 || record.spriteRebuildQueued) return;
        record.spriteRebuildQueued = true;
        requestAnimationFrame(() => {
          record.spriteRebuildQueued = false;
          if (record.life > 0) core.rasterizeComment(record);
        });
      };
      record.parts
        .filter((part) => part.type === "image" && !part.image.complete)
        .forEach((part) => {
          part.image.addEventListener("load", scheduleRebuild, { once: true });
          part.image.addEventListener("error", scheduleRebuild, { once: true });
        });
    },

    createCommentSprite(record) {
      const padding = Math.ceil(
        (config.outlineWidth > 0 ? context.lineWidth / 2 : 0) + 2,
      );
      const width = Math.ceil(record.width + padding * 2);
      const height = Math.ceil(laneHeight);
      const scale = viewport.pixelRatio;
      const { surface, poolKey } = core.acquireSpriteSurface(
        width,
        height,
        scale,
      );
      const spriteContext = surface.getContext("2d");
      spriteContext.setTransform(1, 0, 0, 1, 0, 0);
      spriteContext.clearRect(0, 0, surface.width, surface.height);
      spriteContext.setTransform(scale, 0, 0, scale, 0, 0);
      spriteContext.font = context.font;
      spriteContext.fillStyle = config.color;
      spriteContext.strokeStyle = config.outlineColor;
      spriteContext.lineWidth = context.lineWidth;
      spriteContext.globalAlpha = 1;

      let left = padding;
      const baseline = record.top - record.rowTop;
      for (const part of record.parts) {
        if (part.type === "text") {
          if (config.outlineWidth > 0)
            spriteContext.strokeText(part.text, left, baseline);
          spriteContext.fillText(part.text, left, baseline);
        } else if (
          part.animated ||
          (part.image.complete && part.image.naturalWidth)
        ) {
          // アニメーションスタンプはスプライトへ焼き込むと静止画になるため、
          // ここでは空白だけ確保し、drawComment で毎フレーム直接描く。
          if (!part.animated) {
            spriteContext.drawImage(
              part.image,
              left,
              (height - part.size) / 2,
              part.width,
              part.size,
            );
          }
        }
        left += part.width;
      }
      return { surface, width, height, padding, poolKey, scale };
    },

    bindVideoPlayback() {
      const onPlay = () => core.startAnimation();
      video.addEventListener("play", onPlay);
      removeVideoListeners = () => {
        video?.removeEventListener("play", onPlay);
      };
    },

    startAnimation() {
      if (animationFrame || !video || !core.shouldAnimate()) return;
      lastFrameAt = null;
      const frame = (now) => {
        if (!canvas || !context || !core.shouldAnimate()) {
          animationFrame = null;
          lastFrameAt = null;
          return;
        }
        if (lastFrameAt === null) lastFrameAt = now;
        const elapsed = now - lastFrameAt;
        lastFrameAt = now;
        // requestAnimationFrame は画面のリフレッシュレートに同期する。
        try {
          core.drawFrame(elapsed);
        } catch (error) {
          // 1フレームの描画失敗でループ自体を止めない。例外を放置すると
          // 次フレームが予約されず、二度と流れなくなる (Kick版の教訓)。
          console.warn(
            `${SCRIPT_NAME}: 描画中にエラーが発生しました`,
            error,
          );
        }
        if (core.shouldAnimate()) animationFrame = requestAnimationFrame(frame);
        else {
          animationFrame = null;
          lastFrameAt = null;
        }
      };
      animationFrame = requestAnimationFrame(frame);
    },

    stopAnimation() {
      if (animationFrame) cancelAnimationFrame(animationFrame);
      animationFrame = null;
      lastFrameAt = null;
    },

    hasActiveComments() {
      return activeCommentTotal > 0;
    },

    shouldAnimate() {
      // 待ち行列に残りがあれば、表示中がゼロでも再試行のために回し続ける。
      return core.hasActiveComments() || pendingComments.length > 0;
    },

    clearCanvas() {
      if (!context) return;
      const previousAlpha = context.globalAlpha;
      context.globalAlpha = 1;
      context.clearRect(0, 0, viewport.width, viewport.height);
      context.globalAlpha = previousAlpha;
      dirtyRows.clear();
      frameActiveRows.clear();
      needsFullClear = false;
    },

    clearCommentRows() {
      if (!context) return;
      context.globalAlpha = 1;
      if (needsFullClear) {
        context.clearRect(0, 0, viewport.width, viewport.height);
        needsFullClear = false;
        dirtyRows.clear();
        return;
      }
      // 前フレームの行と今フレームの行を消す。合併用の Set は作らず、
      // 重複行は片側だけで消して二重消去を避ける。
      for (const index of dirtyRows) {
        context.clearRect(
          0,
          laneAreaTop() + index * laneHeight,
          viewport.width,
          laneHeight,
        );
      }
      for (const index of frameActiveRows) {
        if (dirtyRows.has(index)) continue;
        context.clearRect(
          0,
          laneAreaTop() + index * laneHeight,
          viewport.width,
          laneHeight,
        );
      }
    },

    drawFrame(elapsed) {
      context.globalAlpha = 1;
      frameActiveRows.clear();

      for (let index = 0; index < lines.length; index += 1) {
        const row = lines[index];
        // filter で新配列を作らず、同じ配列内で生存コメントを前に詰める。
        let writeIndex = 0;
        for (let readIndex = 0; readIndex < row.length; readIndex += 1) {
          const record = row[readIndex];
          record.life -= elapsed;
          record.reveal -= elapsed;
          record.touch -= elapsed;
          record.left -= record.pixelsPerMs * elapsed;
          if (record.life > 0) {
            row[writeIndex] = record;
            writeIndex += 1;
          } else {
            activeCommentTotal -= 1;
            core.releaseSprite(record.sprite);
            record.sprite = null;
          }
        }
        row.length = writeIndex;
        if (writeIndex > 0) frameActiveRows.add(index);
      }

      core.clearCommentRows();
      context.globalAlpha = config.opacity;
      if (config.show) {
        for (const index of frameActiveRows) {
          for (const record of lines[index]) {
            core.drawComment(record);
          }
        }
      }
      // 今フレームの行集合を次フレームの消去対象として使い回す。
      const previousDirtyRows = dirtyRows;
      dirtyRows = frameActiveRows;
      frameActiveRows = previousDirtyRows;
      // 空いたレーンへ、待ち行列のコメントを順に出す。
      core.placePendingComments();
    },

    drawComment(record) {
      const sprite = record.sprite;
      if (sprite) {
        // プールの表面は論理サイズより大きいことがあるため、
        // ソース矩形で論理サイズ分だけを切り出して描く。
        context.drawImage(
          sprite.surface,
          0,
          0,
          sprite.width * sprite.scale,
          sprite.height * sprite.scale,
          record.left - sprite.padding,
          record.rowTop,
          sprite.width,
          sprite.height,
        );
      }
      if (!record.hasAnimatedStamp) return;
      // アニメーションスタンプは、デコード済みフレームから現在時刻に合う
      // ものを選んで描く。Image 要素を drawImage するだけでは Chrome では
      // アニメーションが進まず1フレーム目で止まることがあるための対策。
      // 対象はアニメーション入りコメントだけなので件数は限られる。
      for (const part of record.parts) {
        if (part.type !== "image" || !part.animated) continue;
        const left = record.left + part.offset;
        const top = record.rowTop + (laneHeight - part.size) / 2;
        const entry = animatedStampCache.get(part.url);
        if (entry) {
          // 描画に使っている間は最新扱いにして、追い出し対象から外す。
          animatedStampCache.delete(part.url);
          animatedStampCache.set(part.url, entry);
        }
        if (entry?.ready && entry.frames.length) {
          let elapsedInLoop = performance.now() % entry.totalDuration;
          let frame = entry.frames[entry.frames.length - 1];
          for (const candidate of entry.frames) {
            if (elapsedInLoop < candidate.duration) {
              frame = candidate;
              break;
            }
            elapsedInLoop -= candidate.duration;
          }
          context.drawImage(frame.image, left, top, part.width, part.size);
        } else if (part.image.complete && part.image.naturalWidth) {
          // デコード前・失敗時は従来どおり Image をそのまま描く (静止画化)。
          context.drawImage(part.image, left, top, part.width, part.size);
        }
      }
    },

    installControls() {
      const deadline = performance.now() + 5000;
      const install = () => {
        const controls = core.getVisibleElement(
          screen?.querySelectorAll(
            ".player-controls__right-control-group",
          ) || [],
        );
        const nativeSettingsButton = core.getVisibleElement(
          controls?.querySelectorAll(
            'button[data-a-target="player-settings-button"]',
          ) || [],
        );
        if (!controls) return false;

        let button = document.getElementById(`${SCRIPT_NAME}ChatButton`);
        if (!button) {
          const wrapper = document.createElement("div");
          wrapper.dataset.from = SCRIPT_NAME;
          const nativeWrapper = nativeSettingsButton?.closest(
            ".player-controls__right-control-group > div",
          );
          if (nativeWrapper) wrapper.className = nativeWrapper.className;

          button = document.createElement("button");
          button.id = `${SCRIPT_NAME}ChatButton`;
          button.type = "button";
          button.title = "コメントスクロールを表示・非表示";
          button.setAttribute("aria-label", button.title);
          button.textContent = "💬";
          if (nativeSettingsButton)
            button.className = nativeSettingsButton.className;
          button.addEventListener("click", core.toggleComments);
          wrapper.appendChild(button);
          controls.insertBefore(wrapper, nativeWrapper || null);
        }
        core.updateChatButton();
        nativeSettingsButton?.removeEventListener(
          "click",
          core.showPlayerSettings,
        );
        nativeSettingsButton?.addEventListener(
          "click",
          core.showPlayerSettings,
        );
        return true;
      };

      const watch = () => {
        if (install() || performance.now() >= deadline) {
          controlsFrame = null;
          return;
        }
        controlsFrame = requestAnimationFrame(watch);
      };
      watch();
    },

    getVisibleElement(elements) {
      const candidates = Array.from(elements);
      return (
        candidates.find((element) => {
          const styles = window.getComputedStyle(element);
          return (
            styles.display !== "none" &&
            styles.visibility !== "hidden" &&
            styles.opacity !== "0" &&
            element.getClientRects().length > 0
          );
        }) || candidates[0] || null
      );
    },

    updateChatButton() {
      const button = document.getElementById(`${SCRIPT_NAME}ChatButton`);
      if (!button) return;
      button.style.opacity = config.show ? "1" : "0.5";
      button.setAttribute("aria-pressed", String(config.show));
    },

    toggleComments() {
      setConfig({ ...config, show: !config.show });
      saveSettings();
      core.resetLines();
      core.clearCanvas();
      core.updateChatButton();
    },

    showPlayerSettings() {
      if (menuFrame) cancelAnimationFrame(menuFrame);
      const deadline = performance.now() + 1000;
      const inject = () => {
        const menu = core.getVisibleElement(
          document.querySelectorAll(
            'div[data-a-target="player-settings-menu"]',
          ),
        );
        if (menu) {
          core.injectPlayerSettings(menu);
          menuFrame = null;
          return;
        }
        if (performance.now() < deadline)
          menuFrame = requestAnimationFrame(inject);
        else menuFrame = null;
      };
      menuFrame = requestAnimationFrame(inject);
    },

    injectPlayerSettings(menu) {
      if (menu.querySelector(`[data-from="${SCRIPT_NAME}"]`)) return;
      const template = menu.querySelector('[role="menuitem"]:last-of-type');
      if (!template) return;
      const separatorTemplate = menu.querySelector('[role="separator"]');
      if (separatorTemplate) {
        const separator = separatorTemplate.cloneNode(true);
        separator.dataset.from = SCRIPT_NAME;
        menu.appendChild(separator);
      }

      const addItem = (label, callback) => {
        const item = template.cloneNode(true);
        item.dataset.from = SCRIPT_NAME;
        item.querySelector("div")?.replaceChildren(label);
        item.addEventListener("click", callback);
        menu.appendChild(item);
      };
      addItem("コメントスクロール設定", core.openSettings);
    },

    resetSettings() {
      setConfig({ ...DEFAULT_SETTINGS });
      saveSettings();
      core.resizeCanvas();
      applyDrawingSettings();
      core.resetLines();
      core.clearCanvas();
      core.updateChatButton();
    },

    openSettings() {
      const openDialog = document.getElementById(`${SCRIPT_NAME}Settings`);
      if (openDialog) {
        openDialog.showModal?.();
        return;
      }
      const dialog = document.createElement("dialog");
      dialog.id = `${SCRIPT_NAME}Settings`;
      const form = document.createElement("form");
      form.noValidate = true;
      form.appendChild(makeHeading("コメントスクロール設定"));

      const fields = [
        ["color", "コメント色", "color"],
        ["outlineColor", "コメント縁取り色", "color"],
        [
          "outlineWidth",
          "コメント縁取りの太さ（比率）",
          "number",
          { min: 0, max: 1, step: 0.01 },
        ],
        [
          "opacity",
          "コメントの不透明度",
          "number",
          { min: 0, max: 1, step: 0.01 },
        ],
        [
          "fontSize",
          "文字サイズ（px）",
          "number",
          { min: 12, max: 200, step: 1 },
        ],
        [
          "fontFamily",
          "フォント名（例: Meiryo）",
          "text",
          { maxLength: 100, placeholder: "Meiryo" },
        ],
        [
          "maxLines",
          "コメント最大行数（0＝画面の縦幅に収まるまで無制限）",
          "number",
          { min: 0, max: 200, step: 1 },
        ],
        [
          "verticalMargin",
          "上下マージン（px、動画の上下端から開ける余白）",
          "number",
          { min: 0, max: 200, step: 1 },
        ],
        [
          "duration",
          "スクロール秒数",
          "number",
          { min: 0.5, max: 30, step: 0.1 },
        ],
        ["showStamps", "スタンプを表示する", "checkbox"],
        [
          "emojiSize",
          "絵文字の大きさ",
          "number",
          { min: 0.5, max: 4, step: 0.1 },
        ],
        [
          "emojiLimit",
          "絵文字の最大表示数",
          "number",
          { min: 0, max: 50, step: 1 },
        ],
        [
          "animateStamps",
          "アニメーションスタンプを動かす（対象コメントのみ毎フレーム描画）",
          "checkbox",
        ],
        [
          "canvasMaxWidth",
          "Canvas内部解像度の最大幅（px、0＝制限なし）",
          "number",
          { min: 0, max: 7680, step: 1 },
        ],
        [
          "placement",
          "コメント位置",
          "select",
          {
            options: [
              ["center", "中央優先"],
              ["spread", "均等に分散"],
              ["sequential", "上から順番"],
              ["top", "上から優先"],
              ["bottom", "下から優先"],
            ],
          },
        ],
        [
          "overflowMode",
          "レーンが埋まっているとき",
          "select",
          {
            options: [
              ["drop", "捨てる"],
              ["overlap", "重ねて流す"],
              ["wait", "空くまで待つ"],
            ],
          },
        ],
        [
          "overflowGraceSec",
          "捨てる／重ねるまでの猶予（秒）",
          "number",
          { min: 0, max: 5, step: 0.5 },
        ],
        [
          "maxActiveComments",
          "同時表示数（0＝制限なし）",
          "number",
          { min: 0, max: 300, step: 1 },
        ],
        [
          "maxCommentsPerLane",
          "レーンごとの最大数（0＝制限なし）",
          "number",
          { min: 0, max: 30, step: 1 },
        ],
        [
          "minLaneInterval",
          "同じレーンの最小投入間隔（秒、0＝制限なし）",
          "number",
          { min: 0, max: 10, step: 0.1 },
        ],
        [
          "minCommentLength",
          "最小文字数（0＝制限なし）",
          "number",
          { min: 0, max: 500, step: 1 },
        ],
        ["ignoreCommands", "「!」から始まるコメントを除外する", "checkbox"],
        ["ignoreLinks", "URLを含むコメントを除外する", "checkbox"],
        ["ignoreEmojiOnly", "絵文字だけのコメントを除外する", "checkbox"],
        ["blockedWords", "除外ワード（カンマまたは改行で区切る）", "text"],
        ["show", "コメントを表示する", "checkbox"],
      ];
      fields.forEach(([name, label, type, attributes]) =>
        form.appendChild(makeField(name, label, type, attributes)),
      );

      const buttons = document.createElement("div");
      buttons.className = `${SCRIPT_NAME}-buttons`;
      const cancel = document.createElement("button");
      cancel.type = "button";
      cancel.textContent = "キャンセル";
      cancel.addEventListener("click", () => dialog.close());
      const save = document.createElement("button");
      save.type = "submit";
      save.textContent = "保存";

      const reset = document.createElement("button");
      reset.type = "button";
      reset.textContent = "デフォルトに戻す";

      reset.addEventListener("click", () => {
        core.resetSettings();
        dialog.remove();
        core.openSettings();
      });

      buttons.append(reset, cancel, save);
      form.appendChild(buttons);

      form.addEventListener("submit", (event) => {
        event.preventDefault();
        const values = Object.fromEntries(new FormData(form));
        [
          "showStamps",
          "show",
          "ignoreCommands",
          "ignoreLinks",
          "ignoreEmojiOnly",
          "animateStamps",
        ].forEach((name) => {
          values[name] = form.elements[name].checked;
        });
        setConfig(normalizeSettings(values));
        saveSettings();
        core.resizeCanvas();
        // Canvas のサイズが同じでも、色・フォント・縁取りを直ちに反映する。
        applyDrawingSettings();
        core.resetLines();
        core.clearCanvas();
        lastFrameAt = null;
        core.updateChatButton();
        dialog.close();
      });
      dialog.addEventListener("close", () => dialog.remove());
      dialog.appendChild(form);
      document.body.appendChild(dialog);
      dialog.showModal();
    },
  };

  function makeHeading(text) {
    const heading = document.createElement("h2");
    heading.textContent = text;
    heading.style.margin = "0 0 4px";
    return heading;
  }

  function makeField(name, labelText, type, attributes = {}) {
    const label = document.createElement("label");
    const text = document.createElement("span");
    text.textContent = labelText;
    const { options = [], ...inputAttributes } = attributes;
    const input = document.createElement(
      type === "select" ? "select" : "input",
    );
    input.name = name;
    if (type !== "select") input.type = type;
    Object.assign(input, inputAttributes);
    if (type === "select") {
      options.forEach(([value, optionLabel]) => {
        const option = document.createElement("option");
        option.value = value;
        option.textContent = optionLabel;
        input.appendChild(option);
      });
    }
    if (type === "checkbox") input.checked = config[name];
    else input.value = config[name];
    label.append(text, input);
    return label;
  }

  // レーンを配置する領域の上端 (動画の上端から開けるマージン)。
  function laneAreaTop() {
    return config.verticalMargin;
  }

  // スタンプ画像の表示幅。表示の高さ (size) を基準に、元画像の
  // アスペクト比 (横÷縦) から決める。極端に横長・縦長の画像で
  // レイアウトが崩れないよう、比率は 0.25〜4 の範囲に丸める。
  function stampDisplayWidth(size, aspect) {
    const clampedAspect = Math.min(4, Math.max(0.25, aspect || 1));
    return size * clampedAspect;
  }

  // 上下マージンを除いた内側の高さに収まるレーン数。
  function availableLaneCount() {
    const rowHeight = Math.max(1, laneHeight);
    const innerHeight = Math.max(
      0,
      viewport.height - config.verticalMargin * 2,
    );
    return Math.max(1, Math.floor(innerHeight / rowHeight));
  }

  function applyDrawingSettings() {
    if (!context) return;
    fontSize = config.fontSize;
    context.setTransform(viewport.pixelRatio, 0, 0, viewport.pixelRatio, 0, 0);
    context.font = `bold ${fontSize}px ${canvasFontFamily(config.fontFamily)}`;
    // フォントが変わると文字幅も変わるため、計測キャッシュはここで捨てる。
    textMeasureCache.clear();
    context.fillStyle = config.color;
    context.strokeStyle = config.outlineColor;
    const outlineSize = fontSize * config.outlineWidth;
    // lineWidth=0 はCanvas APIで無効なため、縁取りなしは描画時に分岐する。
    context.lineWidth = Math.max(0.01, outlineSize);
    const metrics = context.measureText("Mg");
    textAscent = metrics.actualBoundingBoxAscent || fontSize * 0.8;
    textDescent = metrics.actualBoundingBoxDescent || fontSize * 0.2;
    const contentHeight = Math.max(
      textAscent + textDescent,
      config.showStamps ? fontSize * config.emojiSize : 0,
    );
    laneHeight = Math.ceil(contentHeight + outlineSize * 2 + 4);
  }

  // measureText の結果をキャッシュ付きで返す。
  // 「草」「www」のような高頻度断片の再計測を避けるためのもので、
  // 上限を超えたら古いものから捨てる (簡易LRU)。
  function measureTextCached(text) {
    const cached = textMeasureCache.get(text);
    if (cached !== undefined) {
      textMeasureCache.delete(text);
      textMeasureCache.set(text, cached);
      return cached;
    }
    const width = context.measureText(text).width;
    textMeasureCache.set(text, width);
    if (textMeasureCache.size > TEXT_MEASURE_CACHE_LIMIT) {
      textMeasureCache.delete(textMeasureCache.keys().next().value);
    }
    return width;
  }

  // スタンプがアニメーション画像かどうかをURLから判定する。
  // Twitch のアニメーションエモートはパスに /animated/ を含むものもあるが、
  // 現在のチャットが使う emotesv2 形式は /default/ で、これは
  // 「アニメーション版があればそれ、無ければ静止画」を返すURLのため、
  // URLだけでは判別できない。/default/ も候補に含め、最終判断は
  // ImageDecoder のフレーム数 (1フレームなら静止画) に委ねる。
  // 外部系 (7TV/BTTV等) は .gif / .apng / .webp のことが多い。
  // .webp は静止画もあるが、同様にフレーム数で確定するため問題ない。
  function isAnimatedStampSource(source, node) {
    const urls = [source, node?.currentSrc, node?.src].filter(Boolean);
    return urls.some(
      (url) =>
        /\/animated\//i.test(url) ||
        /\/emoticons\/v2\/[^/]+\/default\//i.test(url) ||
        /\.(?:gif|apng|webp)(?:[?#]|$)/i.test(url),
    );
  }

  // フレームを保持しているエントリだけを数え、上限を超えた分を
  // 古い順に破棄する。破棄時はフレームを close してから参照も空に
  // する (描画側はURLで引き直すため、破棄された時点で静止画に
  // フォールバックする)。Kick版 v0.16.4 と同じ数え方。
  function trimAnimatedStampCache() {
    let frameHoldingCount = 0;
    for (const entry of animatedStampCache.values()) {
      if (entry.frames.length) frameHoldingCount += 1;
    }
    if (frameHoldingCount <= ANIMATED_STAMP_CACHE_LIMIT) return;
    for (const [cachedUrl, entry] of animatedStampCache) {
      if (frameHoldingCount <= ANIMATED_STAMP_CACHE_LIMIT) break;
      if (!entry.frames.length) continue;
      entry.frames.forEach((frame) => frame.image.close?.());
      entry.frames = [];
      entry.ready = false;
      animatedStampCache.delete(cachedUrl);
      frameHoldingCount -= 1;
    }
  }

  // アニメーションスタンプを ImageDecoder でフレーム列にデコードする。
  // 結果はURL単位でキャッシュし、同じスタンプの再デコードを避ける。
  // ImageDecoder が無い環境やデコード失敗時は entry.failed が立ち、
  // 描画側は Image の直接描画 (静止画) にフォールバックする。
  function loadAnimatedStampFrames(url) {
    if (!url || typeof ImageDecoder === "undefined") return;
    const existing = animatedStampCache.get(url);
    if (existing) {
      // 使われた順を最新に寄せる (LRU)。表示中のスタンプが
      // 新着スタンプに押し出されて静止画化するのを防ぐ。
      animatedStampCache.delete(url);
      animatedStampCache.set(url, existing);
      return;
    }
    const entry = { ready: false, failed: false, frames: [], totalDuration: 0 };
    animatedStampCache.set(url, entry);
    (async () => {
      try {
        const response = await fetch(url);
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
        const data = await response.arrayBuffer();
        const type =
          response.headers.get("content-type")?.split(";")[0].trim() ||
          (url.includes(".gif")
            ? "image/gif"
            : url.includes(".webp")
              ? "image/webp"
              : "image/png");
        const decoder = new ImageDecoder({ data, type });
        await decoder.tracks.ready;
        const frameCount = decoder.tracks.selectedTrack?.frameCount ?? 1;
        if (frameCount <= 1) {
          entry.failed = true;
          decoder.close();
          return;
        }
        const count = Math.min(frameCount, ANIMATED_STAMP_MAX_FRAMES);
        let totalDuration = 0;
        for (let index = 0; index < count; index += 1) {
          const { image } = await decoder.decode({ frameIndex: index });
          // デコード中にキャッシュから退避されていたら、残りを打ち切る。
          if (animatedStampCache.get(url) !== entry) {
            image.close?.();
            decoder.close();
            return;
          }
          // VideoFrame.duration はマイクロ秒。短すぎる値はブラウザの
          // GIF最低遅延に寄せて 20ms を下限にする。
          const durationMs = Math.max(20, (image.duration ?? 100000) / 1000);
          entry.frames.push({ image, duration: durationMs });
          totalDuration += durationMs;
        }
        decoder.close();
        entry.totalDuration = totalDuration;
        entry.ready = true;
        // フレームを保持し始めたので、上限を超えていれば古い分を破棄する。
        trimAnimatedStampCache();
      } catch (error) {
        entry.failed = true;
      }
    })();
  }

  function loadSettings() {
    let stored = {};
    try {
      stored = GM_getValue(SETTINGS_KEY, {});
    } catch (error) {
      console.warn(`${SCRIPT_NAME}: 設定を読み込めませんでした`, error);
    }
    return normalizeSettings(stored);
  }

  function setConfig(nextConfig) {
    config = nextConfig;
    blockedWordFilters = parseBlockedWords(config.blockedWords);
  }

  function parseBlockedWords(value) {
    return value
      .split(/[\n,]/)
      .map((word) => word.trim())
      .filter(Boolean);
  }

  function saveSettings() {
    try {
      GM_setValue(SETTINGS_KEY, config);
    } catch (error) {
      console.warn(`${SCRIPT_NAME}: 設定を保存できませんでした`, error);
    }
  }

  function normalizeSettings(value) {
    const raw = value && typeof value === "object" ? value : {};
    return {
      color: validColor(raw.color, DEFAULT_SETTINGS.color),
      outlineColor: validColor(raw.outlineColor, DEFAULT_SETTINGS.outlineColor),
      outlineWidth: numberSetting(
        raw.outlineWidth,
        DEFAULT_SETTINGS.outlineWidth,
        0,
        1,
      ),
      opacity: numberSetting(raw.opacity, DEFAULT_SETTINGS.opacity, 0, 1),
      fontSize: numberSetting(
        raw.fontSize,
        DEFAULT_SETTINGS.fontSize,
        12,
        200,
        true,
      ),
      fontFamily: fontFamilySetting(
        raw.fontFamily,
        DEFAULT_SETTINGS.fontFamily,
      ),
      maxLines: numberSetting(
        raw.maxLines,
        DEFAULT_SETTINGS.maxLines,
        0,
        200,
        true,
      ),
      verticalMargin: numberSetting(
        raw.verticalMargin,
        DEFAULT_SETTINGS.verticalMargin,
        0,
        200,
        true,
      ),
      duration: numberSetting(raw.duration, DEFAULT_SETTINGS.duration, 0.5, 30),
      // 旧設定の emoji は、スタンプ表示設定として引き継ぐ。
      showStamps: booleanSetting(
        raw.showStamps ?? raw.emoji,
        DEFAULT_SETTINGS.showStamps,
      ),
      emojiSize: numberSetting(
        raw.emojiSize,
        DEFAULT_SETTINGS.emojiSize,
        0.5,
        4,
      ),
      emojiLimit: numberSetting(
        raw.emojiLimit,
        DEFAULT_SETTINGS.emojiLimit,
        0,
        50,
        true,
      ),
      animateStamps: booleanSetting(
        raw.animateStamps,
        DEFAULT_SETTINGS.animateStamps,
      ),
      canvasMaxWidth: numberSetting(
        raw.canvasMaxWidth,
        DEFAULT_SETTINGS.canvasMaxWidth,
        0,
        7680,
        true,
      ),
      show: booleanSetting(raw.show, DEFAULT_SETTINGS.show),
      placement: optionSetting(raw.placement, DEFAULT_SETTINGS.placement, [
        "center",
        "spread",
        "sequential",
        "top",
        "bottom",
      ]),
      overflowMode: optionSetting(
        raw.overflowMode,
        DEFAULT_SETTINGS.overflowMode,
        ["drop", "overlap", "wait"],
      ),
      overflowGraceSec: numberSetting(
        raw.overflowGraceSec,
        DEFAULT_SETTINGS.overflowGraceSec,
        0,
        5,
      ),
      maxActiveComments: numberSetting(
        raw.maxActiveComments,
        DEFAULT_SETTINGS.maxActiveComments,
        0,
        300,
        true,
      ),
      maxCommentsPerLane: numberSetting(
        raw.maxCommentsPerLane,
        DEFAULT_SETTINGS.maxCommentsPerLane,
        0,
        30,
        true,
      ),
      minLaneInterval: numberSetting(
        raw.minLaneInterval,
        DEFAULT_SETTINGS.minLaneInterval,
        0,
        10,
      ),
      minCommentLength: numberSetting(
        raw.minCommentLength,
        DEFAULT_SETTINGS.minCommentLength,
        0,
        500,
        true,
      ),
      ignoreCommands: booleanSetting(
        raw.ignoreCommands,
        DEFAULT_SETTINGS.ignoreCommands,
      ),
      ignoreLinks: booleanSetting(
        raw.ignoreLinks,
        DEFAULT_SETTINGS.ignoreLinks,
      ),
      ignoreEmojiOnly: booleanSetting(
        raw.ignoreEmojiOnly,
        DEFAULT_SETTINGS.ignoreEmojiOnly,
      ),
      blockedWords: stringSetting(
        raw.blockedWords,
        DEFAULT_SETTINGS.blockedWords,
        500,
      ),
    };
  }

  function numberSetting(value, fallback, min, max, integer = false) {
    const number = Number(value);
    if (!Number.isFinite(number)) return fallback;
    const clamped = Math.min(max, Math.max(min, number));
    return integer ? Math.round(clamped) : clamped;
  }

  function booleanSetting(value, fallback) {
    if (typeof value === "boolean") return value;
    if (value === "true" || value === "1" || value === 1) return true;
    if (value === "false" || value === "0" || value === 0) return false;
    return fallback;
  }

  function optionSetting(value, fallback, options) {
    return options.includes(value) ? value : fallback;
  }

  function stringSetting(value, fallback, maxLength) {
    return typeof value === "string" ? value.slice(0, maxLength) : fallback;
  }

  function fontFamilySetting(value, fallback) {
    if (typeof value !== "string") return fallback;
    const family = value
      .replace(/[\u0000-\u001F\u007F]/g, "")
      .trim()
      .slice(0, 100);
    return family || fallback;
  }

  function canvasFontFamily(value) {
    return `"${value.replace(/["\\]/g, "\\$&")}", sans-serif`;
  }

  function validColor(value, fallback) {
    if (typeof value !== "string") return fallback;
    const probe = document.createElement("span").style;
    probe.color = value;
    return probe.color ? value : fallback;
  }

  core.start();
})();
