"""Verify forward band certificates with signed weights on the turns of a disk."""

from collections import defaultdict
import json
from pathlib import Path

from check_c0_extremal_bands import band_options, possible_triangle_ends
from check_c0_marked_area import check_case
from check_c0_near_equality import interval_sums


HERE = Path(__file__).resolve().parent


def turn_colors(labels, offsets):
    # The first two marked boundaries carry the same word. Keep each other
    # marked boundary and each ordinary sign separate.
    colors = [(kind, max(0, face - 1), exponent)
              for face, (lo, hi) in enumerate(zip(offsets, offsets[1:]))
              for kind, exponent, _ in labels[lo:hi]]
    palette = sorted(set(colors))
    index = {color: i for i, color in enumerate(palette)}
    return palette, [index[color] for color in colors]


def check_triangles(palette, angles):
    outgoing = defaultdict(list)
    for a, b, phase in angles:
        assert palette[a][0] == palette[b][0]
        outgoing[a].append((b, phase))
    triangles = set()
    for a, b, s in angles:
        kind, _, e = palette[a]
        modulus = 7 if kind else 5
        first_two = e + (pow(4, s, 7) if kind else 1) * palette[b][2]
        for c, t in outgoing[b]:
            third = c, a, (-s - t) % 3
            if third not in angles:
                continue
            product = first_two + (pow(4, (s + t) % 3, 7) if kind else 1) * palette[c][2]
            if product % modulus == 0:
                triangle = tuple(sorted(((a, b, s), (b, c, t), third)))
                assert sum(angles[turn] for turn in triangle) <= 0
                triangles.add(triangle)
    return len(triangles)


def band_weights(labels, options, offsets, old, certificate):
    budget, scale, cap, price, weights, values = (
        certificate[key] for key in ("budget", "scale", "turn_cap", "deficit_price", "weights", "angles")
    )
    assert len(weights) == len(labels)
    assert all(type(x) is int for x in (budget, scale, cap, price, *weights, *values))
    assert scale > 0 and min(budget, cap, price) >= 0
    assert all(x <= cap for x in values)
    eligible = []
    turns = set()
    largest_deficit = 0
    for a, b, i, j, width in options:
        deficit = 4 - old[i][width] - old[j][width]
        assert deficit >= 0
        largest_deficit = max(largest_deficit, deficit)
        if deficit <= budget:
            eligible.append((a, b, i, j, width, deficit))
            turns.update((a, b))
    supported = possible_triangle_ends(labels, turns)
    palette, color = turn_colors(labels, offsets)
    representatives = {(a, b, s): (color[a], color[b], s) for a, b, s in supported}
    angles = dict(zip(sorted(set(representatives.values())), values, strict=True))
    triangle_count = check_triangles(palette, angles)
    costs = {turn: angles[key] for turn, key in representatives.items()}
    mass = interval_sums(weights, offsets)
    for a, b, i, j, width, deficit in eligible:
        upper = scale + costs.get(a, cap) + costs.get(b, cap) + price * deficit
        assert mass[i][width] + mass[j][width] <= upper
    print(f"Budget {budget}: {len(eligible)} phased bands, {triangle_count} colored triangles.")
    mark, positive = offsets[4:6]
    sums = sum(weights[:mark]), sum(weights[mark:positive]), sum(weights[positive:])
    return sums, largest_deficit


def check_line(certificate, sums, largest_deficit, claim):
    budget, scale, cap, price = (certificate[k] for k in ("budget", "scale", "turn_cap", "deficit_price"))
    marked, positive, negative = sums
    gap, delta = claim["gap"], claim["delta"]
    actual_budget = 12 * (1 + gap) - 4 * delta
    assert 0 <= actual_budget and min(actual_budget, largest_deficit) <= budget
    gain = 2 * positive + negative - 9 * scale
    allowance = ((6 - 3 * gap - delta) * scale + 4 * delta * cap
                 + actual_budget * price - marked + gap * positive)
    assert gain > 0
    print(f"  p=2q-{gap}, delta={delta}: {gain} q <= {allowance}.")
    assert allowance // gain <= claim["max_q"]


def check_split(certificate, sums, largest_deficit, claim):
    budget, scale, cap, price = (certificate[k] for k in ("budget", "scale", "turn_cap", "deficit_price"))
    marked, positive, negative = sums
    p, q = claim["split"]
    ceiling = 3 * (p + q + 2)
    weight = marked + p * positive + q * negative
    if "delta" in claim:
        delta = claim["delta"]
        actual_budget = 12 * (1 - p + 2 * q) - 4 * delta
        assert 0 <= actual_budget and min(actual_budget, largest_deficit) <= budget
        turns = 4 * delta
        scope = f"E={ceiling - delta}"
        if claim.get("other_region"):
            assert delta >= 2
            # Except for triangles and squares, a region of degree d has
            # 4(d - 3 chi) - d = 3(d - 4 chi) >= 3.
            turns -= 3
            scope += " with a region other than a triangle or square"
        limit = scale * (ceiling - delta) + turns * cap + actual_budget * price
    else:
        assert largest_deficit <= budget and 4 * cap <= scale and price == 0
        limit = scale * ceiling
        scope = "every band count"
    assert weight > limit
    print(f"  ({p},{q}), {scope}: {weight} > {limit}; excluded.")


def check_minimum_edges(certificate, sums, largest_deficit, claim):
    assert certificate["turn_cap"] == certificate["deficit_price"] == 0
    assert largest_deficit <= certificate["budget"]
    p, q = claim["split"]
    marked, positive, negative = sums
    total = marked + p * positive + q * negative
    minimum = -(-total // certificate["scale"])
    assert minimum >= claim["minimum"]
    print(f"  ({p},{q}): E >= {minimum} from the cut weights.")


def main():
    two_marks = json.loads((HERE / "c0-marked-area-weights.json").read_text())[0]
    assert two_marks["marks"] == 2 and check_case(two_marks)[0] < 0
    labels, _, options, offsets, _ = band_options()
    original = json.loads((HERE / "c0-uniform-band-weights.json").read_text())["forward"]["imbalance"]["+"]
    assert original["bound"] == 4
    old = interval_sums(original["weights"], offsets)
    data = json.loads((HERE / "c0-triangle-angle-weights.json").read_text())
    for certificate in data:
        sums, largest_deficit = band_weights(labels, options, offsets, old, certificate)
        for claim in certificate.get("lines", ()):
            check_line(certificate, sums, largest_deficit, claim)
        for claim in certificate.get("splits", ()):
            check_split(certificate, sums, largest_deficit, claim)
        for claim in certificate.get("minimum_edges", ()):
            check_minimum_edges(certificate, sums, largest_deficit, claim)


if __name__ == "__main__":
    main()
