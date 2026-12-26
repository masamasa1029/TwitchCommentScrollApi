# Twitchコメントスクロール（API版・試作）

Twitch のライブチャットとアーカイブのチャットリプレイをニコニコ風に動画上へ流す Tampermonkey スクリプトです。

コメントの取得にチャット欄の DOM を使わず、匿名 IRC（justinfan）で
チャンネルへ接続して新着コメントを直接受け取ります。
公式エモートに加え、7TV / BetterTTV / FrankerFaceZ のエモートも
各サービスの公開 API で取得した表から画像化します。

## インストール

Tampermonkey を入れたブラウザで、以下のリンクを開いてください。

https://raw.githubusercontent.com/masamasa1029/TwitchCommentScrollApi/main/TwitchCommentScrollApi.user.js

## 使い方

- Twitch の配信ページを開くと、コメントが動画の上を流れます
- 設定は Tampermonkey メニューの「コメントスクロール設定」から開けます

## 注意

- 匿名 IRC 接続と各エモートサービスの公開 API を使っているため、
  仕様変更で動かなくなることがあります
- 試作版です

## クレジット

描画・設定まわりは "Twitch Screen Comment Scroller"（knoa さん作）の
改修版を土台にしています。
