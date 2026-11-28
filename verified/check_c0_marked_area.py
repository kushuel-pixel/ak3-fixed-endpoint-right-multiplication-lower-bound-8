"""Check curvature weights that also use the labels at the marked boundaries."""

import json
from functools import lru_cache
from itertools import accumulate
from pathlib import Path

from check_c0_ambient_bands import AFFINE, syllables
from check_c0_corner_area import disk_weights
from check_c0_two_face_bands import phase_bands
from check_c0_uniform_bands import inverse_phases
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


HERE = Path(__file__).resolve().parent


def marked_words(count):
    data = export()
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    assert count in (2, 4)
    marked = (f, inverse(a)) if count == 2 else (f, f, inverse(f), inverse(a))
    profiles = ([2, 4] if count == 2 else [2, 2, 3, 4]) + [0, 1, 0, 1]
    return list(map(syllables, (*marked, b, inverse(b), b, inverse(b)))), profiles


def check_case(case):
    count, scale, masses, turns = (case[key] for key in ("marks", "scale", "masses", "turns"))
    screen = case["screen_marked_inverse"]
    assert type(scale) is int and scale > 0
    assert type(screen) is bool and (count == 4 or not screen)
    tapes, profiles = marked_words(count)
    offsets = list(accumulate(map(len, tapes), initial=0))
    assert tapes[-4:-2] == tapes[-2:]
    labels = [
        (typ, profile, e % (7 if typ == AFFINE else 5), z)
        for profile, tape in zip(profiles, tapes, strict=True)
        for typ, e, z in tape
    ]
    assert all(e != 0 for _, _, e, _ in labels)
    colors = [sorted({(p, e) for t, p, e, _ in labels if t == typ}) for typ in range(2)]
    assert colors == [list(map(tuple, row)) for row in case["colors"]]
    for typ, (table, palette) in enumerate(zip(turns, colors, strict=True)):
        assert len(table) == len(palette)
        assert all(len(row) == len(palette) and all(len(cell) == 3 for cell in row) for row in table)
        assert all(type(w) is int and 3 * w <= 2 * scale for row in table for cell in row for w in cell)
        maxima = disk_weights(typ, table, [e for _, e in palette])
        assert all(v <= (degree - 2) * scale for degree, v in maxima.items())

    color_ids = [{color: i for i, color in enumerate(palette)} for palette in colors]
    mass_tables = [masses, *case.get("alternative_masses", [])]
    cut_profiles = [
        (offset if f < count else offsets[count + profile]) + i
        for f, (offset, tape, profile) in enumerate(zip(offsets, tapes, profiles))
        for i in range(len(tape))
    ]
    cut_weights = []
    for table in mass_tables:
        assert len(table) == offsets[count + 2] and all(type(w) is int for w in table)
        cut_weights.append([table[i] for i in cut_profiles])
    previous = [offset + (i - 1) % len(tape)
                for offset, tape in zip(offsets, tapes) for i in range(len(tape))]

    @lru_cache(maxsize=None)
    def opposite(f, g, i, j):
        return tuple(inverse_phases(tapes[f], tapes[g], i, j))

    def ignore_phase(f, g, i, j):
        if screen and f in (0, 1) and g == 2:
            return opposite(f, g, i, j)
        if f >= count and g >= count and profiles[f] != profiles[g]:
            return opposite(count + profiles[f], count + profiles[g], i, j)
        return ()

    def angle(i, j, phase):
        typ, p, e, z = labels[i]
        t, q, f, _ = labels[j]
        assert typ == t
        ids = color_ids[typ]
        return turns[typ][ids[p, e]][ids[q, f]][(z + phase) % 3]

    bands = 0
    for (i, j), pairs, phases in phase_bands(tapes, offsets, ignore_phase):
        other_i = next(b if a == i else a for a, b in pairs if i in (a, b))
        other_j = next(b if a == j else a for a, b in pairs if j in (a, b))
        totals = [sum(weights[a] + weights[b] for a, b in pairs) for weights in cut_weights]
        for a, b in phases:
            bound = angle(previous[i], other_i, a) + angle(previous[j], other_j, b)
            assert all(total <= bound for total in totals)
            bands += 1
    constraints = []
    for table in mass_tables:
        marked, positive, negative = map(sum, (
            table[:offsets[count]],
            table[offsets[count]:offsets[count + 1]],
            table[offsets[count + 1]:],
        ))
        slack = 2 * scale * (count - 2) - marked
        gains = positive - 2 * scale, negative - 2 * scale
        constraints.append((slack, gains))
        outcome = ""
        if min(gains) > 0:
            outcome = "; excluded for all counts" if slack < 0 else f"; least area <= {slack // min(gains)}"
        print(f"{count} marks (inverse screen {screen}): {bands} phased bands; "
              f"{gains[0]} p + {gains[1]} q <= {slack}{outcome}.", flush=True)
    assert min(constraints[0][1]) > 0
    return constraints[0]


def main():
    tables = json.loads((HERE / "c0-marked-area-weights.json").read_text())
    assert tables[0]["marks"] == 2
    slack, _ = check_case(tables[0])
    assert slack < 0  # Justifies deleting fully inverse pairs of marked boundaries below.
    for case in tables[1:]:
        assert case["marks"] == 4
        check_case(case)


if __name__ == "__main__":
    main()
