"""Replay two-relator boundary searches with exact arithmetic."""

from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import subprocess
import sys
import tempfile
from itertools import accumulate, product
from pathlib import Path

from check_c0_ambient_bands import candidate_bands, next_phase, syllables
from check_c0_spherical_cuts import Search, input_class, state
from check_c0_uniform_bands import inverse_phases
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


HERE = Path(__file__).resolve().parent


def phase_bands(tapes, offsets, ignore_phase=None):
    """Return the two increasing sides and the phases at their outward ends."""
    for f, left in enumerate(tapes):
        for g, right in enumerate(tapes[f:], f):
            n, m = len(left), len(right)
            for i, j in product(range(n), range(m)):
                if left[i][0] == right[j][0]:
                    continue
                cap = ((j - i) % n + 1) // 2 if f == g else min(n, m)
                phases = {phase: phase for phase in range(3)}
                pairs = []
                for k in range(cap):
                    x, y = (i + k) % n, (j - k) % m
                    if k:
                        phases = {
                            start: after for start, current in phases.items()
                            if (after := next_phase(left[(x - 1) % n], right[y], current)) is not None
                        }
                    if ignore_phase is not None:
                        forbidden = ignore_phase(f, g, x, y)
                        phases = {start: end for start, end in phases.items() if end not in forbidden}
                    if not phases:
                        break
                    pairs.append(tuple(sorted((offsets[f] + x, offsets[g] + y))))
                    starts = offsets[f] + i, offsets[g] + y
                    # The reverse parameterization gives the same pairing.
                    if starts[0] < starts[1]:
                        yield starts, tuple(sorted(pairs)), tuple((-start % 3, end)
                                                                 for start, end in phases.items())


def native_input(tapes, scale, weights, min_edges=11, ignore_phase=None):
    offsets = list(accumulate(map(len, tapes), initial=0))
    ceiling = 3 * (len(tapes) - 2)
    budget = ceiling * scale - sum(weights)
    assert 6 <= len(tapes) <= 10 and offsets[-1] == len(weights)
    assert 0 < min_edges <= ceiling and 0 <= budget < (ceiling + 1 - min_edges) * scale
    labels = [
        (kind, exponent % (5 if kind == 0 else 7), phase,
         offset + (i + 1) % len(tape), offset + (i - 1) % len(tape), face)
        for face, (offset, tape) in enumerate(zip(offsets, tapes))
        for i, (kind, exponent, phase) in enumerate(tape)
    ]
    bands = []
    covered_pairings = set()
    for starts, pairs, phases in phase_bands(tapes, offsets, ignore_phase):
        covered_pairings.add(pairs)
        deficit = scale - sum(weights[i] for pair in pairs for i in pair)
        assert deficit >= 0
        if deficit <= budget:
            bands.append((*starts, len(pairs), deficit, len(phases), *(s for pair in phases for s in pair)))
    assert covered_pairings == set(candidate_bands(tapes, ignore_phase))
    rows = [(len(tapes), len(labels), len(bands), scale, budget), *labels, *bands]
    return "\n".join(" ".join(map(str, row)) for row in rows) + "\n"


def check_mixed(binary, f, a, b):
    words = (f, f, inverse(f), inverse(a), b, inverse(b))
    # These are what remain after removing either fully inverse pair.
    for reduced in (words[:4], (f, inverse(a), b, inverse(b))):
        assert not Search().visit(state(map(input_class, reduced)))
    tapes = list(map(syllables, words))

    @lru_cache(maxsize=None)
    def ignore(f, g, i, j):
        if (f in (0, 1) and g == 2) or (f, g) == (4, 5):
            return tuple(inverse_phases(tapes[f], tapes[g], i, j))
        return ()

    certificate = json.loads(HERE.joinpath("c0-mixed-two-face-weights.json").read_text())
    raw = native_input(tapes, certificate["bound"], certificate["weights"], 9, ignore)

    def check(edges):
        result = subprocess.run([str(binary), str(edges)], text=True, input=raw,
                                capture_output=True, check=True)
        assert result.stdout.startswith("excluded "), result.stdout
        return result.stdout

    with ThreadPoolExecutor(max_workers=4) as pool:
        for edges, result in zip(range(9, 13), pool.map(check, range(9, 13)), strict=True):
            print(f"forward/+- at {edges} bands: {result.strip()}", flush=True)


def main():
    data = export()
    f, a = shortened_endpoints(data)
    relation = kernel_word(data["kernel_relators"][0])
    tables = json.loads(HERE.joinpath("c0-uniform-band-weights.json").read_text())
    cases = (("forward", "-", f, a, inverse(relation)), ("reverse", "+", a, f, relation))
    with tempfile.TemporaryDirectory(prefix="ak3-two-faces-") as workdir:
        binary = Path(workdir) / "check"
        subprocess.run(
            ["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", str(Path(__file__).with_suffix(".cpp")),
             "-o", str(binary)],
            check=True,
        )
        if sys.argv[1:] == ["--mixed"]:
            check_mixed(binary, f, a, relation)
            return
        assert not sys.argv[1:]
        for direction, sign, basis, goal, relator in cases:
            tapes = list(map(syllables, (basis, basis, inverse(basis), inverse(goal), relator, relator)))
            certificate = tables[direction][sign][sign]
            weights = certificate["weights"] + certificate["weights"][-len(tapes[-1]):]
            print(f"{direction}/{sign * 2}: {list(map(len, tapes))}", flush=True)
            answer = subprocess.run(
                [str(binary)], input=native_input(tapes, certificate["bound"], weights),
                text=True, stdout=subprocess.PIPE, check=True,
            )
            print(answer.stdout, end="", flush=True)
            assert answer.stdout.startswith("excluded ")


if __name__ == "__main__":
    main()
