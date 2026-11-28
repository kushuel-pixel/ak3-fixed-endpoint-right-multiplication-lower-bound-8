# AK(3) 下界8の提出準備

ACC-P000039 の続報。著者は Hiromu Yasuno、参照先は ACC-P000039 と ACC-P000034。整数証明書と探索コードはこのリポジトリに収録した。 [英語原稿](manuscript_en.md) · [日本語原稿](manuscript_ja.md) · [研究時点の固定版](https://github.com/kushuel-pixel/vesta-lean-verification/commit/05bd0458ee0e580a48a7f15f7c836df7ba16992d)

ACC の各投稿欄に貼り付ける英文と、証明資料の固定コミットをまとめた。 [ACC 投稿用テキスト](acc_followup_en.txt)

公開 ID、push 先、固定 SHA と次回の投稿手順を記録した。 [ACC-P000040 の提出記録](git_submission_ja.md)

## 整数証明書と探索の再実行

この資料を含むリポジトリのルートで、Python 3.10 以上と C++20 対応の G++ を用いる。下のコマンドは面数上限、符号と帯数の絞り込み、全探索を実行し、残りがちょうど表1の5通りであることも照合する。並列数を省略すると順番に検査する。

~~~sh
python3 -E -B verify.py --jobs 4
~~~

最後の行は `Verified the integer bounds and all five final forward cases.` になる。個別の帯数と探索ノード数は保存ログでも読める。 [一括検算](../verify.py) · [再実行ログ](AK3SubmissionReplay.log) · [全探索ログ](../verified/AK3C0FinalBands.log)

## 先行定理と Lean での接続

先行資料はコミット `f778250bd0d4f8dd33f338599d0e1089e3e55b97` に固定する。925個のモジュールの検証と先行定理の公理監査は、同リポジトリの `verify.py` が行う。追加の Lean ファイルは、先行定理の二択と、受け先での共役積の不成立から下界8を導く。商での共役積の不成立は原稿の曲面論と上の整数検算が与える。 [先行資料](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/tree/f778250bd0d4f8dd33f338599d0e1089e3e55b97) · [下界への接続](AK3SubmissionReduction.lean)

先行資料の固定版には925モジュールの完了済みクリーンビルドと、自由群での端点の同値性を確認した別の実行ログがある。今回の Lean ログは、先行モジュールのビルド成果物を用いて、交互配置の帰着と下界への接続を Lean 4.35.0 で再ビルドした記録である。今回の補題は準同型と排除を仮定に取る。準同型の構成と曲面への帰着は原稿で証明し、入力の恒等式・整数重み・探索は同梱のプログラムで確認する。 [今回の Lean ログ](AK3SubmissionReduction.log) · [先行資料のクリーンビルド](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/research-clean.log) · [端点の同値性の監査](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/submission-import.log)

Lean 4.35.0 を使う。以下も本リポジトリのルートで開始する。先行資料の初回ビルドには時間がかかる。

~~~sh
ak3_source=$(pwd)
ak3_work=$(mktemp -d)
git clone https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication.git "$ak3_work/prior"
git -C "$ak3_work/prior" checkout --detach f778250bd0d4f8dd33f338599d0e1089e3e55b97
cd "$ak3_work/prior"
lake exe cache get
lake env python3 -E -B verify.py --build-dir "$ak3_work/objects" --jobs 2
cp "$ak3_source/verified/AK3AlternatingSharedTriple.lean" "$ak3_work/objects/"
cp "$ak3_source/submission/AK3SubmissionReduction.lean" "$ak3_work/objects/"
lake env sh -c '
    set -eu
    cd "$1"
    export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
    lean -o AK3AlternatingSharedTriple.olean AK3AlternatingSharedTriple.lean
    lean AK3SubmissionReduction.lean
' sh "$ak3_work/objects"
~~~

## PDF の生成

Pandoc と XeLaTeX を用いる。日本語版は Noto Serif CJK JP、Noto Sans CJK JP、DejaVu Sans Mono、Latin Modern Math を使う。

~~~sh
pandoc submission/manuscript_ja.md --pdf-engine=xelatex -o AK3_lower_bound_ja.pdf
pandoc submission/manuscript_en.md --pdf-engine=xelatex -o AK3_lower_bound_en.pdf
~~~
