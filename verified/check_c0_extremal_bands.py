"""Check forward Euler deficit bounds using triangle support of band ends."""

from functools import lru_cache
from itertools import accumulate
import json
from pathlib import Path

from check_c0_marked_area import check_case, marked_words
from check_c0_two_face_bands import phase_bands
from check_c0_uniform_bands import inverse_phases


HERE = Path(__file__).resolve().parent


def band_options():
    tapes, profiles = marked_words(4)
    offsets = list(accumulate(map(len, tapes), initial=0))
    marks = offsets[4]
    quotient = [
        (offsets[4 + profile] if f >= 4 else offsets[f]) + i
        for f, (tape, profile) in enumerate(zip(tapes, profiles))
        for i in range(len(tape))
    ]
    previous = [offset + (i - 1) % len(tape)
                for offset, tape in zip(offsets, tapes) for i in range(len(tape))]
    labels = [(kind, e % (7 if kind else 5), z)
              for tape in tapes[:6] for kind, e, z in tape]
    table = json.loads((HERE / "c0-uniform-band-weights.json").read_text())["forward"]["imbalance"]["+"]
    weights, scale = table["weights"], table["bound"]
    # At p = 2q + 1 these sums attain the Euler ceiling exactly.
    assert len(weights) == len(labels)
    assert all(type(w) is int for w in weights)
    assert (scale, sum(weights[:marks]), sum(weights[marks:offsets[5]]),
            sum(weights[offsets[5]:])) == (4, 12, 24, -12)

    @lru_cache(maxsize=None)
    def opposite(f, g, i, j):
        return tuple(inverse_phases(tapes[f], tapes[g], i, j))

    def ignore(f, g, i, j):
        if f in (0, 1) and g == 2:
            return opposite(f, g, i, j)
        if f >= 4 and g >= 4 and profiles[f] != profiles[g]:
            return opposite(4 + profiles[f], 4 + profiles[g], i, j)
        return ()

    tight, all_options = set(), set()
    for (a, b), pairs, phases in phase_bands(tapes, offsets, ignore):
        mass = sum(weights[quotient[i]] + weights[quotient[j]] for i, j in pairs)
        assert mass <= scale
        mate_a = next(i if j == a else j for i, j in pairs if a in (i, j))
        mate_b = next(i if j == b else j for i, j in pairs if b in (i, j))
        i, j, k, l = (quotient[c] for c in (previous[a], mate_a, previous[b], mate_b))
        if mass == scale:
            mask = sum(1 << c for pair in pairs for c in pair if c < marks)
        for s, t in phases:
            # Combine the phase of the corner itself with the phase of the arc.
            first = i, j, (labels[i][2] + s) % 3
            second = k, l, (labels[k][2] + t) % 3
            all_options.add((first, second, quotient[a], quotient[b], len(pairs)))
            if mass == scale:
                tight.add((first, second, mask))
    return labels, tight, all_options, offsets[:7], marks


def possible_triangle_ends(labels, ends):
    outgoing = [[0] * 3 for _ in labels]
    incoming = [[0] * 3 for _ in labels]
    exponents = {}
    for i, (kind, e, _) in enumerate(labels):
        exponents[kind, e] = exponents.get((kind, e), 0) | (1 << i)
    for i, j, s in ends:
        outgoing[i][s] |= 1 << j
        incoming[j][s] |= 1 << i

    supported = set()
    for i, j, s in ends:
        kind, e, _ = labels[i]
        other, f, _ = labels[j]
        assert other == kind
        modulus = 7 if kind else 5
        first_two = e + (pow(4, s, 7) if kind else 1) * f
        for t in range(3):
            # In a triangle, the third arc phase and third exponent are forced.
            u = (-s - t) % 3
            third = -first_two * (pow(4, u, 7) if kind else 1) % modulus
            if outgoing[j][t] & incoming[i][u] & exponents.get((kind, third), 0):
                supported.add((i, j, s))
                break
    return supported


def minimum_side_costs(labels, options, offsets):
    supported = possible_triangle_ends(labels, {end for a, b, *_ in options for end in (a, b)})
    costs = [{} for _ in labels]
    for a, b, start_a, start_b, width in options:
        # Charge the same number of unsupported ends to each side of the band.
        cost = 1 + 3 * (int(a not in supported) + int(b not in supported))
        for start in start_a, start_b:
            costs[start][width] = min(cost, costs[start].get(width, cost))

    minimum = []
    for start, stop in zip(offsets, offsets[1:]):
        length = stop - start
        cover = [[0] * length] + [[float("inf")] * length for _ in range(length)]
        for size in range(1, length + 1):
            for position, cut in enumerate(range(start, stop)):
                cover[size][position] = min(
                    (cost + cover[size - width][(position + width) % length]
                     for width, cost in costs[cut].items() if width <= size),
                    default=float("inf"),
                )
        minimum.append(min(cover[length]))
    return minimum


def main():
    # Removing inverse marked boundaries leaves a two-boundary problem.
    two_marks = json.loads((HERE / "c0-marked-area-weights.json").read_text())[0]
    assert two_marks["marks"] == 2
    slack, _ = check_case(two_marks)
    assert slack < 0
    labels, bands, options, offsets, marks = band_options()
    supported = possible_triangle_ends(labels, {end for a, b, _ in bands for end in (a, b)})
    after = {b for b in bands if b[0] in supported and b[1] in supported}
    coverage = 0
    for _, _, mask in after:
        coverage |= mask
    missing = [i for i in range(marks) if not coverage >> i & 1]
    assert missing
    print(f"Phased tight band options: {len(bands)}; triangle-supported at both ends: {len(after)}.")
    print(f"Uncovered marked cuts (zero-based): {missing}.")
    print("Forward equality p = 2q + 1 excluded independently of area.")

    costs = minimum_side_costs(labels, options, offsets)
    assert costs == [1, 1, 1, 4, 8, 8]
    print(f"All {len(options)} phased band options: minimum boundary side costs {costs}.")
    print("For delta = 3(p+q+2) - E: 2(p+q) - 5 <= 22 delta; hence 68 p <= 130 q + 71.")


if __name__ == "__main__":
    main()
