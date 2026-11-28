"""Verify signed cut weights near the forward boundary p = 2q."""

from itertools import accumulate
import json
from pathlib import Path

from check_c0_extremal_bands import band_options, possible_triangle_ends
from check_c0_marked_area import check_case


HERE = Path(__file__).resolve().parent


def interval_sums(weights, offsets):
    """Sum every cyclic interval at each representative cut."""
    table = []
    for start, stop in zip(offsets, offsets[1:]):
        tape = weights[start:stop]
        n = len(tape)
        prefix = list(accumulate(tape + tape, initial=0))
        table.extend([prefix[i + width] - prefix[i] for width in range(n + 1)] for i in range(n))
    return table


def check(options, labels, offsets, bound, old, witness, gaps=(0, 1)):
    budget, scale, end_price, deficit_price, weights = (
        witness[key] for key in ("budget", "scale", "end_price", "deficit_price", "weights")
    )
    assert len(weights) == len(labels)
    assert all(type(x) is int for x in (budget, scale, end_price, deficit_price, *weights))
    assert scale > 0 and min(budget, end_price, deficit_price) >= 0
    current = interval_sums(weights, offsets)

    eligible = []
    turns = set()
    for a, b, i, j, width in options:
        deficit = bound - old[i][width] - old[j][width]
        assert deficit >= 0
        if deficit <= budget:
            eligible.append((a, b, i, j, width, deficit))
            turns.update((a, b))
    supported = possible_triangle_ends(labels, turns)
    tight = []
    for a, b, i, j, width, deficit in eligible:
        unmatched = int(a not in supported) + int(b not in supported)
        weight = current[i][width] + current[j][width]
        upper = scale + end_price * unmatched + deficit_price * deficit
        assert weight <= upper
        if weight == upper:
            tight.append((a, b, i, j, width))

    mark, positive, last = offsets[4:]
    assert last == len(weights)
    marked_sum, plus_sum, minus_sum = (sum(weights[:mark]), sum(weights[mark:positive]),
                                      sum(weights[positive:]))
    gain = 2 * plus_sum + minus_sum - 9 * scale
    print(f"Deficit budget {budget}: {len(eligible)} phased band options.")
    limits = []
    for gap in gaps:
        # For p = 2q - gap, the old weight margin is 12(1+gap) - 4 delta.
        delta, remainder = divmod(12 * (1 + gap) - budget, bound)
        if remainder or delta <= 0:
            continue
        allowance = ((6 - 3 * gap - delta) * scale + 4 * delta * end_price
                     + budget * deficit_price - marked_sum + gap * plus_sum)
        print(f"  gap={gap}, delta={delta}: {gain} q <= {allowance}.")
        limits.append((gap, delta, gain, allowance))
    return limits, tight


def intersect(ranges, limits):
    for gap, delta, gain, allowance in limits:
        lower, upper = ranges.get((gap, delta), (1, None))
        if gain < 0:
            lower = max(lower, -((-allowance) // gain))
        elif gain > 0:
            bound = allowance // gain
            upper = bound if upper is None else min(bound, upper)
        elif allowance < 0:
            upper = 0
        ranges[gap, delta] = lower, upper


def main():
    two_marks = json.loads((HERE / "c0-marked-area-weights.json").read_text())[0]
    assert two_marks["marks"] == 2 and check_case(two_marks)[0] < 0
    labels, _, options, offsets, _ = band_options()
    old = json.loads((HERE / "c0-uniform-band-weights.json").read_text())["forward"]["imbalance"]["+"]
    assert old["bound"] == 4
    intervals = interval_sums(old["weights"], offsets)
    data = json.loads((HERE / "c0-near-equality-weights.json").read_text())
    ranges = {}
    for witness in data["uniform"]:
        limits, _ = check(options, labels, offsets, old["bound"], intervals, witness)
        intersect(ranges, limits)

    case = data["gap_one_delta_four"]
    limits, tight = check(options, labels, offsets, old["bound"], intervals, case["equality"], (1,))
    assert (1, 4, 0, 0) in limits
    print(f"gap=1, delta=4 forces equality on every band: {len(tight)} phased options.")
    limits, _ = check(tight, labels, offsets, old["bound"], intervals, case["refinement"], (1,))
    assert all(row[:2] == (1, 4) for row in limits)
    intersect(ranges, limits)

    # The q=1 case on gap=0 was excluded by the earlier (2,1) search.
    assert all(ranges[0, delta][1] <= 1 for delta in (1, 2, 3))
    assert all(ranges[1, delta][1] <= 1 for delta in (1, 4, 6))
    lo, hi = ranges[1, 5]
    assert hi < lo
    print("Necessary ranges for q >= 1:")
    for (gap, delta), (lower, upper) in sorted(ranges.items()):
        if upper is None:
            result = f"q >= {lower}"
        elif lower <= upper:
            result = f"{lower} <= q <= {upper}"
        else:
            result = "excluded"
        print(f"  gap={gap}, delta={delta}: {result}.")


if __name__ == "__main__":
    main()
