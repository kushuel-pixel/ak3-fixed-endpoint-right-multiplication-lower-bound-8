"""Exact five-boundary band check for (b_f, b_A) = (1, 3).

The certificate weights are signed integers on the cuts immediately after
each syllable. Each band covers distinct cuts of the participating boundaries.
The inequalities below are checked by integer arithmetic, independently of
the linear program used to find the weights.

曲面への帰着

AK3ZeroFrameThreeTwoFaces.lean が取り出す積が自由積 C5 * C5 で 1 なら、
5穴球面を、二つの C5 の表示複体を線分でつないだ空間に写せる。
五つの境界には指定された向きでこの検算の語を載せる。基点から境界までの
道に共役語を載せ、切り開いてできる円板の境界が積 1 なので円板を埋める。
境界で各音節をその因子の複体に置き、音節の切れ目ごとに線分を横切る。
線分内部で写像を一般位置にすれば、中点の逆像の弧は切れ目を一度ずつ結ぶ。

境界を円板でふさぎ、円板を頂点とみなすと、弧は球面上の有限グラフを作る。
中点の逆像の円成分はこのグラフに含めない。弧を除いた円板領域内にある
円成分はすべて、その領域の内部の円板を囲む。最外の円成分を、線分内に
写る小さいカラーごと置き換えることで、境界の写像を保って除ける。
従って弧と境界片で囲まれた円板の境界ラベルは一つの C5 内で積 1 になる。
1辺の円板は一つの非零音節を囲むので生じない。2辺の円板では二つの
音節の指数の和が法5で0になる。このような2辺の円板で隣り合う弧を
束ねると、各束の両側は一方の境界を順方向、他方を逆方向にたどる。
束の内部にある連続音節は同じ因子で互いに逆であり、束の両端を含む
全切れ目は、元の弧に対応して重複なく覆われる。幅1の束については、
因子に関わらずすべての切れ目の組を検算に含める。

束が閉じると、両側はそれぞれ境界円を一周する。両側が入れ替わって
閉じる場合はメビウス帯を作るため、向き付け可能な球面では起きない。
一周する二側が同一境界を使うと切れ目が重複する。従って閉じた束には
同じ長さの別々の境界が必要で、今回の三入力では境界長がすべて異なる。
開いた束を一本の辺に圧縮する。円板の2辺領域を一つつぶすごとに、
隣の領域の境界歩行では消した辺を残した辺で置き換えられるため、
新しい1辺の円板は生じない。1本を往復する2辺の円板があれば、その
辺の両端は次数1であり、円板とその成分の近傍だけで球面が尽きる。
それは5頂点のグラフでは起きない。圧縮後は各円板領域が3辺以上を持つ。

グラフの正則近傍の外にある各領域 S の辺数を d(S) とすると、円板では
d(S) ≥ 3、それ以外では χ(S) ≤ 0 なので、いずれも d(S) ≥ 3χ(S)。
束が E 本なら、両側を数えて Σd(S) = 2E。正則近傍はグラフへ収縮
するので、Euler の加法性から Σχ(S) = 2 − 5 + E。従って E ≤ 9。
この計数はグラフが非連結でも成り立つ。整数表の上限 B は全候補の束に
ついて成り立つため、各切れ目を一度覆うと総重みは E B 以下になる。
三表とも総重みが 9B を超えるので、対応する5境界の積 1 は不可能。
"""

from collections import Counter
from pathlib import Path
import json
import re

from check_long_cycle_inputs import inverse, lean_list, read_word, reduce_tape


HERE = Path(__file__).resolve().parent
PAIRS = (((0, -1), (3, 1)), ((1, -1), (5, -1)), ((3, 1), (6, 1)))


def endpoint_tapes(word_file):
    data = word_file.read_text(encoding="utf-8-sig")
    tapes = []
    for definition, aligned in (("fWord", False), ("aWord", True)):
        found = re.search(rf'^def {definition} : Word := literal "([xXyY]+)"$', data, re.MULTILINE)
        if found is None:
            raise ValueError(f"Missing endpoint word {definition}")
        word = f"X{found[1]}x" if aligned else found[1]
        sheets = []
        for i in range(7):
            end, tape = read_word(word, i)
            assert end == 2 * i % 7
            sheets.append(reduce_tape(tape))
        tapes.append(sheets)
    return tapes


def words_for_pairs(words_file, data_file):
    f, a = endpoint_tapes(words_file)
    relators = lean_list(data_file.read_text(encoding="utf-8-sig"), "relatorRows")
    v = reduce_tape(a[3] + a[6] + a[5])
    w5 = reduce_tape(inverse(f[3] + f[6]) + v + inverse(f[5]))
    d = reduce_tape(inverse(a[6] + a[5]) + f[1] + f[2] + inverse(w5) + f[4] + inverse(a[3]))
    p = reduce_tape(f[1] + f[2] + f[4])
    for pair in PAIRS:
        signed = [relators[i] if sign == 1 else inverse(relators[i]) for i, sign in pair]
        words = [inverse(d), inverse(v), *signed, p]
        assert all(len(w) >= 2 and all(a[0] != b[0] for a, b in zip(w, w[1:] + w[:1])) for w in words)
        assert all(sum(e for w in words for f, e in w if f == factor) % 5 == 0 for factor in (0, 1))
        yield pair, words


def band_scores(words, weights):
    for f, left in enumerate(words):
        for g in range(f, len(words)):
            right = words[g]
            n, m = len(left), len(right)
            for i in range(n):
                for j in range(m):
                    cap = ((j - i) % n + 1) // 2 if f == g else min(n, m)
                    total = 0
                    for step in range(cap):
                        l = (i + step) % n
                        r = (j - step) % m
                        if step:
                            fl, el = left[l]
                            fr, er = right[(r + 1) % m]
                            if fl != fr or (el + er) % 5:
                                break
                        total += weights[f][l] + weights[g][r]
                        yield total


def main():
    cert = json.loads((HERE / "two-source-faces-weights.json").read_text(encoding="utf-8"))
    source = HERE.parent / "endpoint-source" / "proof"
    words = words_for_pairs(source / "AK3SSevenWords.lean", source / "AK3SSevenData.lean")
    for (pair, tapes), record in zip(words, cert, strict=True):
        assert record["pair"] == [list(entry) for entry in pair]
        weights = record["weights"]
        sizes = list(map(len, tapes))
        assert len(set(sizes)) == len(sizes)
        assert list(map(len, weights)) == sizes
        assert all(type(value) is int for row in weights for value in row)
        distribution = Counter(band_scores(tapes, weights))
        upper = max(distribution)
        total = sum(map(sum, weights))
        assert upper > 0 and total > 9 * upper
        minimum = (total + upper - 1) // upper
        print(f"{pair}: sizes {sizes}, {sum(distribution.values())} bands, "
              f"total {total}, max {upper}, at least {minimum} bands")


if __name__ == "__main__":
    main()
