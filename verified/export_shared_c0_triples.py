"""Export two affine cases for each constant-endpoint triple in C0."""

from collections import deque
from itertools import product
import json
import re
import sys

from export_c0_nonzero_systems import HERE, IDENTITY, conjugate, export as kernel_data
from export_c0_nonzero_systems import inverse, literal_word, multiply, variable


def projected_word(shift):
    return ([], shift, 0)


def hurwitz(signed_conjugators, at, basis):
    moved = list(signed_conjugators)
    (sign, first), (other_sign, second) = moved[at:at + 2]
    value = conjugate(first, basis if sign > 0 else inverse(basis))
    moved[at:at + 2] = [(other_sign, multiply(value, second)), (sign, first)]
    return moved


def normalize_shift(conjugator, basis):
    assert not conjugator[0]
    return multiply(conjugator, *([basis] * (-conjugator[2] % 3)))


def verify_affine_orbits():
    basis = ([], 0, 1)
    pairs = set(product(range(7), repeat=2))
    expected = {(0, 0): 1, (0, 1): 48}
    edges = {}
    for s, t in pairs:
        u = (2 * s + t) % 7
        configuration = [(1, projected_word(s)), (1, projected_word(t)), (-1, projected_word(u))]
        for v in range(7):
            last = conjugate(projected_word(v), inverse(basis))
            value = multiply(conjugate(projected_word(s), basis), conjugate(projected_word(t), basis), last)
            assert (value == basis) == (v == u)

        swap = hurwitz(configuration, 0, basis)
        double_swap = hurwitz(hurwitz(configuration, 1, basis), 1, basis)
        results = []
        for candidate in (swap, double_swap):
            assert [sign for sign, _ in candidate] == [1, 1, -1]
            i, j, k = [normalize_shift(c, basis)[1] for _, c in candidate]
            assert k == (2 * i + j) % 7
            results.append((i, j))
        assert results == [((4 * (s + t)) % 7, s), (s, (t - s) % 7)]
        edges[s, t] = results

    for index in (0, 1):
        assert {choices[index] for choices in edges.values()} == pairs
    reached = set()
    for origin, count in expected.items():
        pending = deque([origin])
        orbit = {origin}
        while pending:
            for image in edges[pending.popleft()]:
                if image not in orbit:
                    orbit.add(image)
                    pending.append(image)
        assert len(orbit) == count and not reached.intersection(orbit)
        reached.update(orbit)
    assert reached == pairs
    return list(expected)


def export():
    reps = verify_affine_orbits()
    data = (HERE.parent / "endpoint-source" / "proof" / "AK3SSevenWords.lean").read_text()
    raw = dict(re.findall(r'^def ([fa])Word : Word := literal "([xXyY]+)"$', data, re.MULTILINE))
    endpoints = {"source": literal_word(raw["f"]), "aligned_target": literal_word("X" + raw["a"] + "x")}
    assert all(endpoint[1:] == (0, 1) for endpoint in endpoints.values())
    assert multiply(endpoints["source"], inverse(endpoints["source"])) == IDENTITY
    out = kernel_data()
    target = endpoints["aligned_target"]
    target_tape = [(i, e) for _, i, _, e in target[0]]
    relator_index = 18  # the lift with shift 6 and slope 0
    relation = out["kernel_relators"][relator_index]
    assert len(target_tape) == 50 and relation[:len(target_tape)] == target_tape
    suffix = [("t", i, 0, exp) for i, exp in relation[len(target_tape):]]
    short_goal = multiply(inverse((suffix, 0, 0)), ([], 0, 1))
    assert len(short_goal[0]) == 21
    assert multiply(target, inverse(short_goal)) == ([("t", i, 0, e) for i, e in relation], 0, 0)

    systems = []
    for basis_name, goal_name in (("source", "aligned_target"), ("aligned_target", "source")):
        basis, goal = endpoints[basis_name], endpoints[goal_name]
        for s, t in reps:
            shifts = [s, t, (2 * s + t) % 7]
            first, second, third = [variable(name, shift) for name, shift in zip("cde", shifts, strict=True)]
            lhs = multiply(conjugate(first, basis), conjugate(second, basis),
                           conjugate(third, inverse(basis)))
            residual = multiply(lhs, inverse(goal))
            assert residual[1:] == (0, 0)
            systems.append({"basis": basis_name, "goal": goal_name, "shifts": shifts, "equation": residual[0]})
            if basis_name == "source" and (s, t) == (0, 1):
                short = multiply(lhs, inverse(short_goal))
                assert short[1:] == (0, 0) and len(short[0]) == 33
                out["shared_obstruction"] = {
                    "basis": basis_name, "goal": goal_name, "shifts": shifts,
                    "equation": short[0], "shortening_relator_index": relator_index,
                }
    out["systems"] = systems
    out["variables"] = ["c", "d", "e"]
    return out


def verify_abelian_solution(equation, values):
    """Check a solution in the free product's abelianization, before relator b."""
    sums = [0] * 7
    for name, shift, slope, exponent in equation:
        if name == "t":
            sums[shift] += exponent
        else:
            for i, e in enumerate(values[name]):
                sums[(shift + pow(4, slope, 7) * i) % 7] += exponent * e
    assert all(e % 5 == 0 for e in sums)


if __name__ == "__main__":
    if "--audit" in sys.argv[1:]:
        certificate = export()
        print("Affine shifts: 49 admissible triples, two orbits of sizes 1 and 48.")
        for system in certificate["systems"]:
            print(system["basis"], "->", system["goal"], system["shifts"], len(system["equation"]), "letters")
        short = certificate["shared_obstruction"]
        print(f"Shared obstruction: 50 -> 21 target syllables via lift {short['shortening_relator_index']}; "
              f"{len(short['equation'])} letters.")
        verify_abelian_solution(short["equation"], {
            "c": [0, 2, 4, 3, 0, 3, 0], "d": [3, 0, 4, 0, 0, 0, 0], "e": [0] * 7,
        })
        print("The shortened equation already has a solution in the abelianization before imposing b.")
    else:
        print(json.dumps(export(), separators=(",", ":")))
