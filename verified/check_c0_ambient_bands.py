"""Exact checks of four- and five-boundary surfaces in the ambient amalgam."""

from itertools import accumulate, product
import json
from pathlib import Path

from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import conjugate, inverse, multiply
from export_shared_c0_triples import export


CYCLIC, AFFINE = 0, 1


def syllables(element):
    """Write a cyclically reduced conjugate in Aff(21) *_{C3} C15."""
    word, shift, slope = element
    indices = [i for name, i, _, _ in word if name == "t"]
    assert len(indices) == len(word)
    first = indices[0]
    following = indices[1:] + [(shift + pow(4, slope, 7) * first) % 7]
    tape, factors = [], []
    for index, ((_, i, _, exponent), j) in enumerate(zip(word, following, strict=True)):
        delta = (j - i) % 7
        assert delta != 0
        phase = slope if index == len(word) - 1 else 0
        tape.extend(((CYCLIC, exponent, 0), (AFFINE, delta, phase)))
        factors.extend((kernel_word([(0, exponent)]), ([], delta, phase)))
    assert multiply(*factors) == conjugate(([], -first % 7, 0), element)
    return tape


def next_phase(left, right, phase):
    """Check the intervening bigon and advance its edge-group element."""
    kind, a, s = left
    other, b, t = right
    assert kind == other
    # The two vertex words run in opposite directions. The new phase is
    # right * z^phase * left, which must again lie in the edge group.
    residue = (b + a) % 5 if kind == CYCLIC else (b + pow(4, t + phase, 7) * a) % 7
    return (t + phase + s) % 3 if residue == 0 else None


def candidate_bands(tapes, ignore_phase=None):
    offsets = list(accumulate(map(len, tapes), initial=0))
    for f, left in enumerate(tapes):
        for g, right in enumerate(tapes[f:], f):
            n, m = len(left), len(right)
            for i, j in product(range(n), range(m)):
                if left[i][0] == right[j][0]:
                    continue
                cap = ((j - i) % n + 1) // 2 if f == g else min(n, m)
                pairs, phases = [], {0, 1, 2}
                for k in range(cap):
                    x, y = (i + k) % n, (j - k) % m
                    if k:
                        phases = {
                            after for phase in phases
                            if (after := next_phase(left[(x - 1) % n], right[y], phase)) is not None
                        }
                    if ignore_phase is not None:
                        phases.difference_update(ignore_phase(f, g, x, y))
                    if not phases:
                        break
                    pairs.append(tuple(sorted((offsets[f] + x, offsets[g] + y))))
                    # Only the cut pairing is needed for the topology check.
                    yield tuple(sorted(pairs))


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def disk_degrees(chosen, bands, next_cut):
    partner = {}
    for j in chosen:
        for i, k in bands[j]:
            partner[i], partner[k] = k, i
    remaining = set(partner)
    while remaining:
        start = cut = next(iter(remaining))
        degree = 0
        while cut in remaining:
            remaining.remove(cut)
            degree += 1
            cut = next_cut[partner[cut]]
        assert cut == start
        yield degree


def check_triangular_covers(tapes, weighted_bands, cap, budget):
    masks, costs, bands = [], [], []
    n = sum(map(len, tapes))
    lookup = [0] * n
    for pairing, cost in weighted_bands:
        if cost > budget:
            continue
        mask = sum(1 << i for pair in pairing for i in pair)
        option = 1 << len(bands)
        for i in indices(mask):
            lookup[i] |= option
        masks.append(mask)
        costs.append(cost)
        bands.append(pairing)
    conflicts = []
    for mask in masks:
        overlap = 0
        for i in indices(mask):
            overlap |= lookup[i]
        conflicts.append(overlap)
    next_cut = [
        start + (i + 1) % len(tape)
        for start, tape in zip(accumulate(map(len, tapes), initial=0), tapes)
        for i in range(len(tape))
    ]
    covers = 0

    def visit(available, missing, chosen, remaining_budget):
        nonlocal covers
        if not missing:
            assert len(chosen) == cap
            covers += 1
            degrees = list(disk_degrees(chosen, bands, next_cut))
            assert not (set(degrees) <= {2, 3} and degrees.count(3) == 2 * len(tapes) - 4)
            return
        if len(chosen) == cap:
            return
        choices = min((available & lookup[i] for i in indices(missing)), key=int.bit_count)
        for j in indices(choices):
            if costs[j] <= remaining_budget:
                visit(available & ~conflicts[j], missing & ~masks[j],
                      chosen + (j,), remaining_budget - costs[j])

    visit((1 << len(bands)) - 1, (1 << n) - 1, (), budget)
    return covers


def check_certificate(name, elements, table):
    tapes = [syllables(element) for element in elements]
    weights, bound = table["weights"], table["bound"]
    assert len(weights) == sum(map(len, tapes)) and bound > 0
    assert all(type(weight) is int for weight in weights)
    bands = sorted(set(candidate_bands(tapes)))
    weighted = [(pairs, bound - sum(weights[i] for pair in pairs for i in pair)) for pairs in bands]
    assert all(cost >= 0 for _, cost in weighted)
    cap = 3 * (len(tapes) - 2)
    total = sum(weights)
    if total > cap * bound:
        outcome = "band bound exceeds Euler cap"
    else:
        assert total > (cap - 1) * bound
        covers = check_triangular_covers(tapes, weighted, cap, cap * bound - total)
        outcome = f"{covers} exact covers, none has the required triangle degrees"
    print(f"{name}: lengths {list(map(len, tapes))}; weight {total}/{bound}, cap {cap}; {outcome}.")


def main():
    data = export()
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    forward = [f, f, inverse(f), inverse(a)]
    reverse = [a, a, inverse(a), inverse(f)]
    tables = json.loads(Path(__file__).with_name("c0-ambient-band-weights.json").read_text())
    cases = {
        "forward-zero": forward,
        "reverse-zero": reverse,
        "forward-positive": forward + [b],
        "reverse-negative": reverse + [inverse(b)],
    }
    for name, elements in cases.items():
        check_certificate(name, elements, tables[name])


if __name__ == "__main__":
    main()
