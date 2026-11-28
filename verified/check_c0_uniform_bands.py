"""Check band weights shared by any number of copies of a signed relation."""

from collections import Counter
from functools import lru_cache
import json
from math import gcd
from pathlib import Path

from check_c0_ambient_bands import candidate_bands, next_phase, syllables
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


def inverse_phases(left, right, i, j):
    """Phases for which an arc joins fully inverse cyclic boundary words."""
    assert len(left) == len(right)
    size = len(left)
    for phase in range(3):
        current = phase
        for k in range(size):
            current = next_phase(left[(i + k) % size], right[(j - k - 1) % size], current)
            if current is None:
                break
        if current == phase:
            yield phase


def constraints(direction, signs, data):
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    basis, goal = (f, a) if direction == "forward" else (a, f)
    words = (basis, basis, inverse(basis), inverse(goal))
    relators = {"+": b, "-": inverse(b)}
    names = ["one", "two", "three", "goal", *(sign for sign in signs for _ in range(2))]
    tapes = tuple(tuple(syllables(word)) for word in (*words, *(relators[s] for s in names[4:])))
    positions = {}
    cursor = 0
    for name, tape in zip(names, tapes, strict=True):
        if name not in positions:
            positions[name] = range(cursor, cursor + len(tape))
            cursor += len(tape)
    flatten = [i for name in names for i in positions[name]]

    @lru_cache(maxsize=None)
    def inverse_between(sign1, sign2, i, j):
        return tuple(inverse_phases(tapes[names.index(sign1)], tapes[names.index(sign2)], i, j))

    def cancelable(f, g, i, j):
        if f >= 4 and g >= 4 and names[f] != names[g]:
            return inverse_between(names[f], names[g], i, j)
        return ()

    # Two copies of a given sign cover both same-boundary and distinct-boundary bands.
    rows = {
        tuple(sorted(Counter(flatten[i] for pair in band for i in pair).items()))
        for band in candidate_bands(tapes, cancelable)
    }
    return positions, rows


def check(rows, positions, table):
    weights, bound = table["weights"], table["bound"]
    assert len(weights) == sum(map(len, positions.values()))
    assert type(bound) is int and bound > 0 and all(type(w) is int for w in weights)
    assert all(sum(weights[i] * multiplicity for i, multiplicity in row) <= bound for row in rows)
    marked = sum(weights[i] for name in ("one", "two", "three", "goal") for i in positions[name])
    ordinary = {sign: sum(weights[i] for i in positions[sign]) for sign in "+-" if sign in positions}
    return bound, marked, ordinary


def main():
    data = export()
    certificates = json.loads(Path(__file__).with_name("c0-uniform-band-weights.json").read_text())
    for direction, tables in certificates.items():
        for name, cases in tables.items():
            signs = "+-" if name == "imbalance" else name
            positions, rows = constraints(direction, signs, data)
            for label, table in cases.items():
                sign = label[0]
                bound, marked, ordinary = check(rows, positions, table)
                if name != "imbalance":
                    gain = ordinary[sign] - 3 * bound
                    assert gain > 0
                    threshold = max(1, (6 * bound - marked) // gain + 1)
                    result = f"excluded for {threshold} or more faces of sign {sign} alone"
                else:
                    opposite = "-" if sign == "+" else "+"
                    gain = ordinary[sign] - 3 * bound
                    cost = 3 * bound - ordinary[opposite]
                    slack = 6 * bound - marked
                    assert cost >= gain > 0
                    divisor = gcd(gain, cost, slack)
                    result = f"{gain // divisor} n({sign}) <= {cost // divisor} n({opposite}) + {slack // divisor}"
                print(f"{direction}/{sign}: {len(rows)} bounds; D={bound}, marked={marked}, "
                      f"relators={ordinary}; {result}.")


if __name__ == "__main__":
    main()
