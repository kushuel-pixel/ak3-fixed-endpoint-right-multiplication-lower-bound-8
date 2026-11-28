"""Replay a signed-independent area bound in the ambient amalgam."""

import json
from functools import lru_cache
from itertools import accumulate, product
from pathlib import Path

from check_c0_ambient_bands import AFFINE, syllables
from check_c0_two_face_bands import phase_bands
from check_c0_uniform_bands import inverse_phases
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


HERE = Path(__file__).resolve().parent


def disk_weights(typ, table, residues=None):
    """Maxima over all zero-product closed walks of lengths three to five."""
    modulus = 7 if typ == AFFINE else 5
    if residues is None:
        residues = list(range(1, modulus)) * 2
    colors = len(residues)
    maxima = {d: None for d in range(3, 6)}
    advance = {}
    for residue, phase, color, shift in product(range(modulus), range(3), range(colors), range(3)):
        rotation = pow(4, phase, 7) if typ == AFFINE else 1
        next_residue = (residue + residues[color] * rotation) % modulus
        advance[(residue, phase, color, shift)] = next_residue, (phase + shift) % 3
    for first in range(colors):
        best = {(0, 0, first): 0}
        for degree in range(1, 6):
            new = {}
            for (residue, phase, color), w in best.items():
                for shift in range(3):
                    end = advance[residue, phase, color, shift]
                    for next_color in range(colors):
                        total = w + table[color][next_color][shift]
                        slot = (*end, next_color)
                        if slot not in new or total > new[slot]:
                            new[slot] = total
            best = new
            value = best.get((0, 0, first))
            if degree >= 3 and value is not None:
                former = maxima[degree]
                maxima[degree] = value if former is None else max(value, former)
    return maxima


def check_bands(tapes, weights, turns, caps):
    offsets = list(accumulate(map(len, tapes), initial=0))
    marks = offsets[4]
    assert len(weights) == marks + len(tapes[4]) + len(tapes[5])
    assert tapes[4] == tapes[6] and tapes[5] == tapes[7]
    profile = [
        offset + i if f < 4 else offsets[4 + (f - 4) % 2] + i
        for f, (offset, tape) in enumerate(zip(offsets, tapes))
        for i in range(len(tape))
    ]
    label = [word for tape in tapes for word in tape]
    sign = [(f - 4) % 2 for f, tape in enumerate(tapes) for _ in tape]
    previous = [o + (i - 1) % len(tape) for o, tape in zip(offsets, tapes) for i in range(len(tape))]

    @lru_cache(maxsize=None)
    def opposite(f, g, i, j):
        return tuple(inverse_phases(tapes[f], tapes[g], i, j))

    def cancelable(f, g, i, j):
        if f < 4 or g < 4 or (g - f) % 2 == 0:
            return ()
        return opposite(4 + f % 2, 4 + g % 2, i, j)

    def angle(i, j, shift):
        typ, left_exp, left_height = label[i]
        other, right_exp, right_height = label[j]
        assert typ == other
        if min(i, j) < marks:
            return caps[typ]
        assert left_height == right_height == 0
        modulus = 7 if typ == AFFINE else 5
        left = sign[i] * (modulus-1) + left_exp % modulus - 1
        right = sign[j] * (modulus-1) + right_exp % modulus - 1
        assert left_exp % modulus and right_exp % modulus
        return turns[typ][left][right][shift]

    tested = 0
    for (a, b), pairs, phases in phase_bands(tapes, offsets, cancelable):
        other_a = next(i if j == a else j for i, j in pairs if a in (i, j))
        other_b = next(i if j == b else j for i, j in pairs if b in (i, j))
        mass = sum(weights[profile[i]] + weights[profile[j]] for i, j in pairs)
        for p, q in phases:
            assert mass <= angle(previous[a], other_a, p) + angle(previous[b], other_b, q)
            tested += 1
    return tested


def main():
    table = json.loads((HERE / "c0-corner-area-weights.json").read_text())
    scale, turns, caps = (table[key] for key in ("scale", "turns", "marked_caps"))
    assert all(type(x) is int for plane in turns for row in plane for cell in row for x in cell)
    assert type(scale) is int and scale > 0 and all(type(c) is int for c in caps)
    for typ, (angles, cap) in enumerate(zip(turns, caps, strict=True)):
        upper = max(x for row in angles for cell in row for x in cell)
        assert 3 * upper <= 2 * scale
        assert 3 * cap <= scale and 2 * cap + upper <= scale
        maxima = disk_weights(typ, angles)
        assert all(w <= (degree - 2) * scale for degree, w in maxima.items())
        print(f"vertex type {typ}: angle cap {upper}; closed-walk maxima {maxima}.", flush=True)

    data = export()
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    for direction, basis, goal in (("forward", f, a), ("reverse", a, f)):
        tapes = list(map(syllables, (basis, basis, inverse(basis), inverse(goal), b, inverse(b), b, inverse(b))))
        weights = table["masses"][direction]
        assert all(type(w) is int for w in weights)
        verified = check_bands(tapes, weights, turns, caps)
        marks = sum(map(len, tapes[:4]))
        middle = marks + len(tapes[4])
        w0, wp, wm = map(sum, (weights[:marks], weights[marks:middle], weights[middle:]))
        gain = min(wp, wm) - 2 * scale
        assert gain > 0
        bound = (4 * scale - w0) // gain
        print(f"{direction}: {verified} phased bands; scale {scale}; masses {(w0, wp, wm)}; "
              f"least area <= {bound}.", flush=True)


if __name__ == "__main__":
    main()
