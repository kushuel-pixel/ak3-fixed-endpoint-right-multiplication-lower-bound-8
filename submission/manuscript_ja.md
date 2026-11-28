---
title: "AK(3) の固定端点に対する右乗算の下界"
author: "Hiromu Yasuno"
subtitle: "交互6回の排除による下界8"
fontsize: 11pt
papersize: a4
geometry: margin=26mm
mainfont: "Noto Serif CJK JP"
sansfont: "Noto Sans CJK JP"
monofont: "DejaVu Sans Mono"
mathfont: "Latin Modern Math"
header-includes:
  - '\XeTeXlinebreaklocale "ja"'
  - '\XeTeXlinebreakskip=0pt plus 1pt'
---

## 概要

階数2の自由群における特定の順序付き語対の間で、右乗算の回数を数える。先行の形式証明は、8回未満なら両成分を交互に更新する6回の右乗算が必要であることを示した。本稿ではこの二つの交互配置を排除する。有限群のアマルガムを受け先に選び、共役元三つの積に対する必要条件を穴あき球面の帯分解で調べる。整数重みによって任意の関係面数から有限個の図式に帰着し、最後の5通りを位相付きの全探索で排除する。

## 1. 問題設定

$F=F(x,y)$ とし、$X=x^{-1}$、$Y=y^{-1}$ と書く。対象とする始点は $(f,r)$、終点は $(a,b)$ である。四つの語を付録Aに掲載する。等号は自由簡約された語の順序付き対について取る。

許される操作は、片方の成分の反転、片方の成分を $x,X,y,Y$ のいずれかで共役する操作、および右乗算

$$
(u,v)\longmapsto (uv^{\pm1},v),\qquad
(u,v)\longmapsto (u,vu^{\pm1})
$$

である。前者の右乗算を A、後者を B と記す。変更しない成分は各式に示した通りであり、操作後は自由簡約する。14種類のうち、回数に算入するのは4種類の右乗算だけである。反転と共役は任意の位置に挿入できる。

**定理.** $(f,r)$ から $(a,b)$ に到達する任意の有限操作列は、AとBを合わせて少なくとも8回の右乗算を含む。

固定端点において、自由簡約語の対への到達と自由群の元の対への到達が同値であることは先行資料の Lean 検証に含まれる［1］。本稿の下界はどちらの定式化にも適用できる。到達の可否と8回での到達は未解決である。ACC-P000034 の $E_3$ との接続経路は右乗算数を変え得るため、本稿の対象は $S$ から $(a,b)$ への経路である。

Lean は共通商の任意の準同型像で成り立つ三共役元の必要条件と、先行の二択および共役積の排除から下界を導く含意を検証する［2］。後者の補題は準同型と排除を仮定として受け取る。第2節では準同型を構成し、正規形を計算して終点を短縮する。第3節の曲面への帰着は本文で証明し、第4・5節の排除には Python と C++ で再検算できる整数証明書と全探索を用いる［3］。

## 2. 商における共役積への帰着

先行定理 $\mathsf{fixed\_endpoint\_alternating\_or\_eight}$ によれば、到達列の右乗算が8回未満であれば、その順序は ABABAB または BABABA である［1］。

$C=\langle x,y\mid r,b\rangle$ を共通商とする。交互6回から得られる共役積の必要条件によれば、$C$ では $a$ が $f$ の正符号の共役元二つと $f^{-1}$ の共役元一つの積になる。この帰着は共役因子の積を保つ並べ替えを含んでおり、任意の準同型の像にも適用できる［2］。

受け先として

$$
M=\bigl\langle x,z\mid x^7=z^3=1,\ zxz^{-1}=x^4\bigr\rangle
 *_{\langle z\rangle}
 \bigl\langle y\mid y^{15}=1\bigr\rangle,
\qquad Q=M/\langle\!\langle b\rangle\!\rangle
$$

を取る。右側の頂点群では $z=y^5$ と同定する。左側は位数21のアフィン群で、$z^{-1}xz=x^2$ である。付録Aの $r$ は $x^2z^{-1}x^{-1}z$ なので $M$ で消える。従って $C\to Q$ が存在する。

$A=x^{-1}ax$ とし、$t_i=x^iy^6x^{-i}$ とする。添字は7を法として読む。$M$ において $A=Uz$、$x^6 b x^{-6}=UV$ である。$U,V$ は $t_i$ の非自明な冪をそれぞれ50個と21個並べた語である。$y=t_0z^{-1}$、$t_i^5=1$、$x^h z^s t_i (x^h z^s)^{-1}=t_{h+4^s i}$ により、アフィン群の因子を右へ送り、隣り合う同じ添字の冪をまとめると、$A$ からは $U$ と末尾の $z$、$x^6 b x^{-6}$ からは同じ $U$ と残りの $V$ が得られる。二つの恒等式は入力生成で検査する［3］。従って $Q$ では $A=A'=V^{-1}z$ となる。積全体を $x^{-1}$ で共役すると各因子は依然として同じ始点元の共役元なので、排除すべき式は $Q$ における

$$
(c_1fc_1^{-1})(c_2fc_2^{-1})(c_3 f^{-1}c_3^{-1})=A'
\tag{1}
$$

である。以下では $c_1,c_2,c_3$ を $Q$ の任意の元とする。

## 3. 曲面と帯

(1) が成立すると仮定し、共役元を $M$ に持ち上げる。$M$ での残差は $b$ の正負の共役元の有限積になる。これを球面から円板を除いた曲面への写像として表し、指定境界を $f,f,f^{-1},(A')^{-1}$、通常の境界を $p$ 本の $b$ と $q$ 本の $b^{-1}$ とする。基点から境界を結ぶ道に共役語を置き、切り開いた円板の境界積が恒等元であることから写像を延長する。こうした表示のうち $p+q$ が最小のものを選ぶ。

**補題3.1（弧で切った領域）.** 指定境界4本の場合と、指定境界 $f,(A')^{-1}$ の2本の場合を考える。切り口を結ぶ弧を帯に圧縮すると、円板領域は少なくとも3角を持ち、その縁の積は頂点群で恒等元となる。非円板領域の各縁は帯に接する。

**証明.** アマルガムを二つの頂点空間と辺の円筒からなるグラフ・オブ・スペースに実現する。各境界を巡回簡約形にし、音節間の切り口で円筒を一度横切らせる。写像を円筒中央に横断的に取ると、逆像は弧と円からなり、弧の両端では横切り方が反対になる。弧で切り、円は領域の内部に残す。領域の縁は中央の辺空間に写る弧と、片側の頂点空間を通る角を交互にたどる。弧を同じ側の半円筒を通して移すと縁全体が頂点空間に入る。円板の縁は内部に逆像の円があっても元の写像で $M$ の中で埋まり、頂点群の単射性により頂点群で恒等元となる。円板一角形なら唯一の音節が辺群に入ることになり、巡回簡約性に反する。

円板二角形の鎖を帯にまとめると、残る領域の角数は保たれる。鎖が閉じる場合、向き付けられた曲面内で円周上の区間束となり、両縁が元の境界全体である環帯を作る。連結性からこれが曲面全体を占める。圧縮後の円板二角形が同じ帯を二度たどる場合も、帯と二角形が環帯を閉じ、二つの元の境界がそれぞれ一本の帯の側で尽くされる。どちらの場合も元の境界はちょうど2本で切り口数が等しい。本稿で通常の関係面がゼロの2境界の場合、$f$ と $(A')^{-1}$ の巡回簡約長は4と42である。これで二角形が残る場合は尽くされた。元の全ての境界に切り口があるため、残る領域の各縁は帯に接する。

圧縮後の帯数を $E$、元の境界数を $n$ とする。補領域 $R$ の角数を $d_R$、Euler 標数を $\chi_R$ とすると

$$
\sum_R d_R=2E,\qquad \sum_R\chi_R=2-n+E,\qquad
\delta:=3(n-2)-E=\sum_R(d_R-3\chi_R)\ge 0.
\tag{2}
$$

第1式は各帯の両端を数えたもの、第2式は帯で切るごとに Euler 標数の和が1増えることによる。円板では $d_R\ge3$、その他の平面的な領域では $\chi_R\le0$ なので最後の不等式が従う。

**補題3.2（相殺できる境界の削除）.** 異なる二つの境界を結ぶ弧の位相が、一方の切り口から読む巡回語を他方の逆語に共役するなら、その二境界を削除できる。通常の正負境界では $p+q$ の最小性に反する。指定の $f$ と $f^{-1}$ の場合は、$Q$ での $f$ と $A'$ の共役性に帰着する。

**証明.** 二つの境界円とそれらを結ぶ弧の正則近傍は三つ穴球面である。三つ目の縁が読む積は、向きと基点をそろえると、弧で運んだ二つの巡回語の積になる。位相の条件でこれは $M$ の恒等元なので、この近傍を写像が延長できる円板で置き換える。曲面は連結かつ平面的なままで、他の境界語は保たれる。通常の境界を消すと $(p,q)$ は $(p-1,q-1)$ になる。指定境界を消すと $f,(A')^{-1}$ が残り、$Q$ で通常の関係境界を埋めれば共役性を表す環帯が得られる。第4節では、2指定境界の図式の中で改めて $p+q$ を最小にし、通常の境界の相殺だけを用いて共役性を排除する。

**補題3.3（同じ帯の両端の位相）.** 一本の帯の両端の位相は、一つの初期位相から決まる組として列挙される。

**証明.** 帯の両側では切り口を逆順に取る。二角形の縁を読むと、前後の弧の向きから $z^{s'}=Rz^sL$ となる。ここで $L,R$ は両側の音節、$z^s$ は前の弧の位相である。右辺が $\langle z\rangle$ に入るとき $s'$ は3を法として一意に決まる。各開始点と三つの初期位相からこの更新を続け、両端の外向きの読みを組にする。初期側では位相の逆を取る。これで実際の帯の両端が同じ組として列挙される。両境界を一周して初期位相に戻れば、切り口から読む巡回語 $w_1,w_2$ は $w_2 z^s w_1=z^s$ を満たす。これが補題3.2の逆語との共役条件である。図式の弧は切り口を対にするので、全帯で全切り口を重複なく覆う。

## 4. 整数証明書による有限化

帯の両側の切り口に整数重みを与え、それらの和を両端の整数重みの和以下にする。尺度 $D=600000$ の証明書では、$d$ 個の角を持つ円板の端の重みの和を $D(d-2)$ 以下に抑える。三〜五角形は頂点群の積を列挙して確認し、より長い円板と非円板には各端の上限 $2D/3$ を使う。このため、全ての領域で上限 $D(d_R-2\chi_R)$ が成立する。式 (2) を用いて全境界の切り口の総重みが $2D(n-2)$ 以下となる。境界の種類ごとに重みを固定し、通常の境界の同符号同士については代表を二つ用意する。一本の帯が使う境界は高々二つなので、これで任意の枚数の帯の不等式を検査できる。

指定境界が $f,(A')^{-1}$ の場合は $122924(p+q)\le-515260$ を得る。よって共役性が排除される。指定境界を元の4本とすると $220086p+220080q\le1449870$ となるため $p+q\le6$。もう一つの重みは $-906537p+722620q\le2351204$ を与え、$(1,5)$ を排除する。

0、1枚は球面を弧で切る漸化式で排除する。同符号だけの場合は一様重みで範囲を絞り、残る負2枚を探索で排除する。正負1枚ずつについても帯9〜12本を排除する。3枚以上の混合符号では、別の整数重みから

$$
12+24p-12q\le 4E,\qquad
B:=4E-(12+24p-12q)=12(1-p+2q)-4\delta\ge 0
$$

を得る。$B$ は各帯の旧重みの不足分の総和である。$p=2q+1$ なら $\delta=0$。この場合、全ての補領域が三角形である。三角形で恒等元を読む閉路に両端が入れる帯だけを残すと、境界の区間被覆に必要な帯の側は指定境界で計7、通常の境界では1本につき8以上となる。$p+q\ge3$ なら必要数 $7+8(p+q)$ が利用可能な $2E=6(p+q+2)$ を超える。

境界線 $p=2q$ では $B\ge0$ から $\delta\le3$。$p=2q-1$ では $\delta\le6$ である。帯ごとの旧重みの不足分が $B$ 以下であることを使って候補を絞り、三角形に入れない端の個数と新しい切り口の重みを同時に評価する。$p=2q$ ではこの検算が $q\ge2$ を排除し、$q=1$ の $(2,1)$ は帯13〜15本の探索で排除する。$p=2q-1$ では $q\ge2$ に対して $\delta=2,3$ のみが残り、後述の端の重みで両方とも排除する。$q=1$ の $(1,1)$ と合わせると、混合符号では $p\le2q-2$ が必要となる［3］。

新しい証明書は、各帯 $e$ の切り口の重みを $D+\theta_1+\theta_2+K d_e$ 以下にする。ここで $d_e$ は旧重みの不足分、$\theta_1,\theta_2$ は帯の端の重みである。三角形として閉じ得る候補の三つの端の重みは和が0以下で、各端の上限を $L$ とする。他の領域の角数は合計 $4\delta$ 以下だから、切り口の総重みは $DE+4L\delta+KB$ 以下となる。四角形以外の非三角形領域があれば、式 (2) と $4(d_R-3\chi_R)-d_R=3(d_R-4\chi_R)$ から $4\delta$ を $4\delta-3$ に置換できる。証明書の整数を照合すると $(1,3),(1,4),(2,4),(3,3)$ が帯数によらず排除される。残る符号の組で、全探索に入る前の帯数を以下に示す［3］。

| $(p,q)$ | 帯数 $E$ の範囲 | 範囲内の排除 | 残る帯数 |
|:---:|:---:|:---|:---:|
| $(1,2)$ | $11$〜$15$ | 3面探索で $11,12,15$、端の重みで $14$ | $13$ |
| $(2,2)$ | $13$〜$18$ | 端の重みで $15$〜$17$、全三角形の評価で $18$ | $13,14$ |
| $(2,3)$ | $15$〜$21$ | 端の重みで $15,18$〜$20$、全三角形の評価で $21$ | $16,17$ |

下限は切り口の重み、上限は式 (2) による。全三角形の排除は上の $\delta=0$ の評価を使う。残る5通りでも、非三角形領域に対する $(4\delta-3)L$ の評価により、全ての領域が三角形か四角形の円板に限られる。式 (2) から四角形は $\delta$ 個、三角形は $(2E-4\delta)/3$ 個である。

**表1　最後の全探索**

| $(p,q)$ | 帯数 $E$ | 三角形 | 四角形 | 結果 |
|:---:|---:|---:|---:|:---:|
| $(1,2)$ | 13 | 6 | 2 | 排除 |
| $(2,2)$ | 13 | 2 | 5 | 排除 |
| $(2,2)$ | 14 | 4 | 4 | 排除 |
| $(2,3)$ | 16 | 4 | 5 | 排除 |
| $(2,3)$ | 17 | 6 | 4 | 排除 |

## 5. 全探索と結論

各切り口を覆う帯候補のリストを作る。探索では一つの未被覆切り口を選び、それを覆い、既選択の帯と重複しない全候補に分岐する。残る帯数と重みで未被覆の各区間を覆えない場合を除く。巡回順序を保った部分グラフは球面に埋め込まれるので、種数が正になった枝も除く。

選択済みの帯端が閉じた領域を作った場合は、角数と頂点群での積を検査する。三角形・四角形のモードでは長さ3の未完の区間は新しい端一つで閉じる必要がある。二つ以上の未完区間を同一の円板に入れる場合は、区間ごとに少なくとも一つの新しい端が必要である。この数え上げで Euler 上の残量を越える枝を除く。各閉路の位相を試す段階では、同じ帯の両端の位相を一組として選ぶ。従って成立する図式があれば、その帯を全部選ぶ枝が残る。実行結果は表1の全てにおいて排除となった［3］。

よって式 (1) は成立せず、交互6回の二配置は双方とも不可能である。先行の二択から右乗算の下界8が従う。

## 検証資料

［1］ACC-P000039 の固定版。先行の二択と925モジュールのクリーンビルド、および固定端点での同値性の検証を収録している。 [先行定理](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/proof/MoveForcingTerminal.lean) · [クリーンビルドログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/research-clean.log) · [端点の同値性](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/proof/Review034.lean) · [同値性の監査ログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication/blob/f778250bd0d4f8dd33f338599d0e1089e3e55b97/evidence/submission-import.log)

［2］今回の Lean 検証では先行資料のビルド済み依存を用いた。 [三共役元への帰着](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/AK3AlternatingSharedTriple.lean) · [下界に接続する補題](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/submission/AK3SubmissionReduction.lean) · [今回の Lean ログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/submission/AK3SubmissionReduction.log)

［3］入力、整数証明書、帯の探索は Python と C++ で再検算できる。 [入力生成](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/export_shared_c0_triples.py) · [再検算手順](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/submission/README_ja.md) · [3面探索ログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/AK3C0ThreeFaceBands.log) · [端の重みのログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/AK3C0TriangleAngles.log) · [全三角形の評価ログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/AK3C0ExtremalBands.log) · [全探索ログ](https://github.com/kushuel-pixel/ak3-fixed-endpoint-right-multiplication-lower-bound-8/blob/b5e9e5aab5ef75f1009495537cad7dd6dd1346ef/verified/AK3C0FinalBands.log)

## 付録A　固定端点の語

各語の行を順に連結する。大文字の X、Y はそれぞれ x、y の逆元を表す。

$f$

~~~text
XyyyxYYYY
~~~

$r$

~~~text
xxYYYYYXyyyyy
~~~

$a$

~~~text
xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYX
yyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyy
yyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyy
yyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyy
yyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyX
YYYxxYYYXXyyyxYYYYYxyXX
~~~

$b$

~~~text
xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYX
yyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyy
yyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyy
yyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyy
yyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyX
YYYxxYYYXXyyyxYYYYYxyXyyyxYXyyyyyXYYYxxyyyXXyyyxYYYY
YxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxy
XyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYY
~~~
