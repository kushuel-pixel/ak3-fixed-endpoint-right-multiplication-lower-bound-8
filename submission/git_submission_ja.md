# ACC-P000040 の提出記録と次回の Git 手順

## 今回の提出記録

**ACC-P000040** は、固定した始点 `S = (f, r)` から終点 `(a, b)` に到達する経路の右乗算下界8を示す。直接の先行結果は ACC-P000039。固定端点と関連する経路については本文で ACC-P000034 を参照した。 [投稿用英文](acc_followup_en.txt)

| 用途 | URL | ブランチ・SHA |
|---|---|---|
| 研究作業の push 先 | `https://github.com/kushuel-pixel/vesta-lean-verification.git` | `ak3-c0-band-exclusions` |
| 提出資料の push 先 | `https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8.git` | `main` |
| ACC の GitHub Repository link | `https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8` | `67fcdfbc14e70574dd05209465452440e37c7d3f` |

研究時点の証明スナップショットは `05bd0458ee0e580a48a7f15f7c836df7ba16992d`。ACC に記載した SHA は、コミットメール変更後の提出資料を指す。 [研究スナップショット](https://github.com/kushuel-pixel/vesta-lean-verification/commit/05bd0458ee0e580a48a7f15f7c836df7ba16992d) · [提出時の固定版](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/tree/67fcdfbc14e70574dd05209465452440e37c7d3f)

## 次の投稿で使う手順

1. 次の投稿用に GitHub でリポジトリを作る場合は、その Clone URL を取得し、専用の作業ディレクトリに clone する。以下の `NEW-REPOSITORY` はそのリポジトリ名に置き換える。

   ~~~sh
   git clone https://github.com/kushuel-pixel/NEW-REPOSITORY.git
   cd NEW-REPOSITORY
   git remote get-url --push --all origin
   ~~~

2. 原稿、証明ソース、再検算手順とログを揃えてコミットする。コミットメールを変更する場合は、このリポジトリの設定をコミット前に指定する。下の値は GitHub の設定画面で確認した自分の noreply アドレスに置き換える。

   ~~~sh
   git config --local user.email 'YOUR-GITHUB-NOREPLY-ADDRESS'
   git var GIT_AUTHOR_IDENT
   ~~~

3. 提出資料のコミットを `main` に送り、push 先の `main` と手元の SHA を照合する。以下はそのコミットをチェックアウトした状態で実行する。

   ~~~sh
   git remote get-url --push --all origin
   git push --set-upstream origin HEAD:refs/heads/main
   git rev-parse HEAD
   git ls-remote --exit-code origin refs/heads/main
   ~~~

4. ACC の **Repository link** にブラウザー用 URL（`https://github.com/kushuel-pixel/NEW-REPOSITORY`）、**Commit SHA** に push 済みの提出コミットの40桁の SHA を入れる。履歴を書き換えた場合は、提出用英文と原稿・PDF内の固定リンクも新しい SHA で照合する。非公開リポジトリの資料は閲覧権限のある人が開ける。

今回の投稿は **Proof of AC / Partial result**。References 欄には直接の先行結果 ACC-P000039 を選び、ACC-P000034 は Description に記載した。ACC-P000040 を直接発展させる次の投稿では、References 欄で ACC-P000040 を選べる。
