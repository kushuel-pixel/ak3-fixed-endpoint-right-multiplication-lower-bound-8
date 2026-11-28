"""Exact band bounds for the three short comparisons in the (1, 3) family.

Each input is a list of oriented, cyclically reduced boundary tapes. Their
conjugates would have to multiply to one. The surface argument in
check_two_source_faces.py applies to n boundaries and gives at most 3n - 6
bands. A closed band would pair two inverse cyclic boundary tapes, which is
checked directly here even when some lengths are equal. Flipping a band's
two sides would give a Möbius strip. The band sides therefore carry opposite
boundary orientations.

Here is the argument when the lower bound attains 3n - 6. Every compressed
edge is incident to a vertex, and every vertex has an incident edge. Thus
each complementary region has positive boundary degree. Equality in
sum(d(S)) >= 3 sum(chi(S)) forces each region to be a disk of degree 3,
since a region with chi <= 0 would contribute strict inequality. In
particular, a band cannot give a one-edge face walk. On a triangular face
walk the three consecutive side changes come from single syllables, in
the same factor of the free product, and their exponents sum to 0 mod 5.
These tests are necessary for every spherical arrangement.

At a cut, the boundary crosses the midpoint of the connecting interval
from the previous syllable's factor to the next. Each proper arc of the
midpoint preimage is cooriented by the interval. The two ends of such an
arc have opposite crossing directions in the oriented boundary. The
cooriented enumeration uses this restriction even for width-one bands.

The optional search uses SciPy to discover one-stage weight certificates.
Replaying the saved certificate uses integer arithmetic and the Python
standard library alone. Pass --compare-lean with the JSON lines exported by
AK3ZeroFrameThreeBoundaryInputs.lean to compare the complete list of inputs.
"""

from itertools import accumulate, combinations, combinations_with_replacement
from pathlib import Path
import json
import sys

from check_long_cycle_inputs import inverse, lean_list, reduce_tape, rotations
from check_two_source_faces import HERE, endpoint_tapes


ROWS = ("difference", "source", "target")
CHARGES = {"difference": (0, 4), "source": (0, 1), "target": (0, 1)}
CERTIFICATE = HERE / "short-boundary-bands-weights.json"


def charge(words):
    return tuple(sum(exp for word in words for fac, exp in word if fac == f) % 5 for f in (0, 1))


def cyclic(tape):
    # Moving the first syllable to the end conjugates the boundary word.
    # Reducing each rotated tape uses only the two order-five relations.
    tape = reduce_tape(tape)
    while len(tape) > 1 and tape[0][0] == tape[-1][0]:
        tape = reduce_tape(tape[1:] + tape[:1])
    return tape


def inputs():
    source = HERE.parent / "endpoint-source" / "proof"
    f, a = endpoint_tapes(source / "AK3SSevenWords.lean")
    relators = lean_list((source / "AK3SSevenData.lean").read_text(encoding="utf-8-sig"), "relatorRows")
    signed = {(i, sign): word if sign == 1 else inverse(word)
              for i, word in enumerate(relators) for sign in (1, -1)}

    p = f[3] + f[6] + f[5]
    v = a[3] + a[6] + a[5]
    w = inverse(f[3] + f[6]) + v + inverse(f[5])
    l = f[3] + inverse(a[0]) + f[6] + f[5]
    d = inverse(a[6] + a[5]) + f[1] + f[2] + inverse(w) + f[4] + inverse(a[3])
    e = inverse(l) + a[1] + inverse(w) + a[2] + inverse(a[0]) + a[4]
    mn = a[3] + f[2] + l + f[4] + f[1] + a[6] + a[5]
    a_short, f_short = a[1] + a[2] + a[4], f[1] + f[2] + f[4]
    fixed = {
        "difference": ([inverse(mn), p, v], a_short),
        "source": ([inverse(d), inverse(v)], f_short),
        "target": ([inverse(e), inverse(p)], a_short),
    }
    return fixed, signed


def cases(specification):
    fixed, signed = inputs()
    for row, count in specification:
        prefix, suffix = fixed[row]
        for atoms in combinations_with_replacement(signed, count):
            relators = [signed[atom] for atom in atoms]
            if charge(relators) != CHARGES[row]:
                continue
            tapes = [cyclic(tape) for tape in [*prefix, *relators, suffix]]
            assert charge(tapes) == (0, 0)
            assert all(len(tape) >= 2 and len(tape) % 2 == 0 for tape in tapes)
            assert all(all(a[0] != b[0] for a, b in zip(tape, tape[1:] + tape[:1])) for tape in tapes)
            yield row, atoms, tapes


def bands(tapes, cooriented):
    """Yield flat cut indices for each candidate band."""
    first = 0
    for f, left in enumerate(tapes):
        second = first
        for g, right in enumerate(tapes[f:], f):
            n, m = len(left), len(right)
            for i in range(n):
                for j in range(m):
                    # A cooriented proper arc crosses the oriented boundary
                    # in opposite directions at its two ends.
                    if cooriented and left[i][0] == right[j][0]:
                        continue
                    cap = ((j - i) % n + 1) // 2 if f == g else min(n, m)
                    covered = []
                    for k in range(cap):
                        x, y = (i + k) % n, (j - k) % m
                        if k:
                            fac, exp = left[x]
                            other_fac, other_exp = right[(y + 1) % m]
                            if fac != other_fac or (exp + other_exp) % 5:
                                break
                        covered.extend((first + x, second + y))
                        yield tuple(covered)
            second += m
        first += len(left)


def name(row, atoms):
    return row + " " + " ".join(f"R{i}{'+' if sign > 0 else '-'}" for i, sign in atoms)


def key(row, atoms):
    return row + "/" + ",".join(f"{i}:{sign}" for i, sign in atoms)


def check_weights(tapes, weights, cooriented):
    assert len(weights) == sum(map(len, tapes)) and all(type(w) is int for w in weights)
    assert all(left not in rotations(inverse(right)) for left, right in combinations(tapes, 2))
    upper = max(sum(weights[i] for i in band) for band in bands(tapes, cooriented))
    total = sum(weights)
    limit = 3 * len(tapes) - 6
    assert upper > 0 and total > limit * upper
    return total, upper, (total + upper - 1) // upper, limit


def positive_cuts(tapes):
    return [start + (i + 1) % len(tape)
            for start, tape in zip(accumulate(map(len, tapes), initial=0), tapes)
            for i in range(len(tape))]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def exact_covers(options, n):
    # A solution uses one of the still-disjoint options covering the chosen
    # cut. Branching on every such option enumerates all possible covers.
    by_cut = [0] * n
    for j, band in enumerate(options):
        for i in band:
            by_cut[i] |= 1 << j
    overlaps = []
    covers = []
    for band in options:
        conflict = 0
        for i in band:
            conflict |= by_cut[i]
        overlaps.append(conflict)
        covers.append(sum(1 << i for i in band))

    def visit(available, missing, chosen):
        if not missing:
            yield chosen
            return
        pivot = min((available & by_cut[i] for i in bits(missing)), key=int.bit_count)
        for j in bits(pivot):
            yield from visit(available & ~overlaps[j], missing & ~covers[j], chosen + (options[j],))

    yield from visit((1 << len(options)) - 1, (1 << n) - 1, ())


def triangular_faces(cover, following, syllables):
    # A half-edge is represented by the first cut of its side, in positive
    # boundary order. A face walk crosses a band and takes the next side.
    mate, successor = {}, {}
    for band in cover:
        first, second = band[0], band[-1]
        mate[first], mate[second] = second, first
        successor[first], successor[second] = following[band[-2]], following[band[1]]
    remaining = set(mate)
    while remaining:
        start = next(iter(remaining))
        cut = start
        labels = []
        while cut in remaining:
            remaining.remove(cut)
            cut = successor[mate[cut]]
            labels.append(syllables[cut])
        assert cut == start
        if len(labels) != 3 or len({fac for fac, _ in labels}) != 1 or sum(e for _, e in labels) % 5:
            return False
    return True


def check_triangular(tapes, weights, disk_weights):
    assert all(left not in rotations(inverse(right)) for left, right in combinations(tapes, 2))
    following = positive_cuts(tapes)
    syllables = [s for tape in tapes for s in tape]
    n = len(syllables)
    assert all(len(w) == n and all(type(e) is int for e in w) for w in (weights, disk_weights))
    candidates = sorted(set(bands(tapes, cooriented=True)))
    top = max(sum(weights[i] for i in band) for band in candidates)
    limit = 3 * len(tapes) - 6
    assert top > 0 and sum(weights) > (limit - 1) * top

    no_monogons = [b for b in candidates if following[b[1]] != b[0] and following[b[-2]] != b[-1]]
    scores = [sum(disk_weights[i] for i in b) for b in no_monogons]
    top_disk = max(scores)
    total_disk = sum(disk_weights)
    assert top_disk > 0 and total_disk >= limit * top_disk
    if total_disk > limit * top_disk:
        return sum(weights), top, total_disk, top_disk, 0, 0

    tight = [b for b, score in zip(no_monogons, scores, strict=True) if score == top_disk]
    covers = 0
    for cover in exact_covers(tight, n):
        covers += 1
        assert len(cover) == limit
        assert not triangular_faces(cover, following, syllables)
    return sum(weights), top, total_disk, top_disk, len(tight), covers


def search(specification):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    saved = json.loads(CERTIFICATE.read_text()) if CERTIFICATE.exists() else {}
    for row, atoms, tapes in cases(specification):
        label = name(row, atoms)
        k = key(row, atoms)
        if k in saved:
            print(label, "already certified", flush=True)
            continue
        inverse_pair = any(left in rotations(inverse(right)) for left, right in combinations(tapes, 2))
        if inverse_pair:
            print(label, "inverse cyclic pair", flush=True)
            continue
        limit = 3 * len(tapes) - 6
        for cooriented in (False, True):
            candidates = list(set(bands(tapes, cooriented)))
            cut, band_id = zip(*((i, j) for j, band in enumerate(candidates) for i in band))
            n = sum(map(len, tapes))
            m = len(candidates)
            incident = csc_matrix((np.ones(len(cut)), (cut, band_id)), shape=(n, m))
            result = linprog(np.ones(m), A_eq=incident, b_eq=np.ones(n), method="highs")
            print(label, list(map(len, tapes)), "directed" if cooriented else "all",
                  result.fun, "vs", limit, flush=True)
            if not result.success or result.fun <= limit + 1e-8:
                continue
            for scale in (10, 100, 1000, 10_000, 100_000):
                weights = [round(scale * w) for w in result.eqlin.marginals]
                if sum(weights) > limit * max(sum(weights[i] for i in band) for band in candidates):
                    values = check_weights(tapes, weights, cooriented)
                    print("  exact", values, flush=True)
                    saved[k] = {"cooriented": cooriented, "weights": weights}
                    CERTIFICATE.write_text(json.dumps(saved, separators=(",", ":")) + "\n")
                    break
            else:
                continue
            break


def compare_lean(export):
    actual = {}
    for line in Path(export).read_text(encoding="utf-8").splitlines():
        row, (signs, words) = json.loads(line)
        atoms = tuple((i, -1 if negative else 1) for i, negative in signs)
        k = key(ROWS[row], atoms)
        assert k not in actual
        actual[k] = [cyclic([tuple(syllable) for syllable in word]) for word in words]
    expected = {key(row, atoms): tapes for row, atoms, tapes in
                cases([(r, n) for r in ROWS for n in (2, 3)])}
    assert actual.keys() == expected.keys()
    for k, tapes in expected.items():
        assert actual[k] == tapes, k
    print(f"Lean and Python agree on all {len(expected)} cases and "
          f"{sum(map(len, expected.values()))} cyclic boundary tapes.")


def replay(specification):
    saved = json.loads(CERTIFICATE.read_text())
    for row, count in specification:
        excluded = checked = 0
        for _, atoms, tapes in cases([(row, count)]):
            checked += 1
            label = name(row, atoms)
            record = saved.get(key(row, atoms))
            if record is None:
                print(f"{label}: no exclusion")
                continue
            if "disk_weights" in record:
                total, upper, disk_total, disk_upper, tight, covers = check_triangular(tapes, **record)
                print(f"{label}: {total}/{upper} forces {3 * len(tapes) - 6} bands, "
                      f"disks {disk_total}/{disk_upper}, {tight} tight bands, "
                      f"{covers} covers, no triangular arrangement")
            else:
                total, upper, minimum, limit = check_weights(tapes, **record)
                print(f"{label}: {total}/{upper}, at least {minimum} bands, cap {limit}")
            excluded += 1
        print(f"{row}, {count} uses: {excluded}/{checked} excluded")
        assert excluded == checked


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--compare-lean":
        compare_lean(args[1])
        args = args[2:]
    find = bool(args and args[0] == "--search")
    selection = [spec.split(":") for spec in args[find:]] or [(r, n) for r in ROWS for n in (2, 3)]
    selection = [(r, int(n)) for r, n in selection]
    (search if find else replay)(selection)
