# AK(3) の商 \(C_0\) における帯の排除

[最終証明メモ](verified/AK3C0FinalExclusion_ja.md)に、固定端点での交互6回の排除と右乗算の下界8を記録した。順方向で残っていた5通りは、三角形と四角形を使う位相付きの全探索で排除した。

[英語の概要](README.md) · [英語原稿 PDF](submission/AK3_lower_bound_en.pdf) · [日本語原稿 PDF](submission/AK3_lower_bound_ja.pdf) · [提出資料と再検算手順](submission/README_ja.md)

## 再検算

リポジトリのルートから以下を実行する。Python 3.10 以上と C++20 をサポートする G++ を使う。全探索には数分かかる。

~~~sh
python3 -E -B verify.py --jobs 4
~~~

帯の重みと端点の語を同梱した。Python の検算は端点の語を Lean ソースから文字列として読み取る。曲面への帰着は証明メモに記録している。 [一括検算ログ](submission/AK3SubmissionReplay.log) · [全探索ログ](verified/AK3C0FinalBands.log)

## 先行結果

- [両方向の方程式と帯分解](verified/AK3AlternatingPairedEquations_ja.md)
- [球面の切断と符号の制約](verified/AK3C0SphericalCuts_ja.md)
- [同符号の排除と面数の上限](verified/AK3C0CornerArea_ja.md)
- [指定境界による上限6枚と正負1枚ずつの排除](verified/AK3C0MarkedArea_ja.md)
- [枚数を問わない二つの不等式と3枚の検算](verified/AK3C0ThreeFaceBands_ja.md)
- [等号 \(p=2q\) の排除](verified/AK3C0NearEquality_ja.md)
- [端の重みによる最後の5通りへの絞り込み](verified/AK3C0TriangleAngles_ja.md)
