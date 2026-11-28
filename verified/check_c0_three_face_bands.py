"""Replay the two mixed three-relator cases in the forward direction."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import subprocess
import tempfile
from pathlib import Path

from check_c0_ambient_bands import syllables
from check_c0_extremal_bands import possible_triangle_ends
from check_c0_marked_area import check_case
from check_c0_spherical_cuts import Search, input_class, state
from check_c0_two_face_bands import native_input
from check_c0_uniform_bands import inverse_phases
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


HERE = Path(__file__).resolve().parent


def prepared_forward_bands(p, q):
    data = export()
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    marks = f, f, inverse(f), inverse(a)
    two_marks = json.loads((HERE / "c0-marked-area-weights.json").read_text())[0]
    assert two_marks["marks"] == 2 and check_case(two_marks)[0] < 0
    tapes = list(map(syllables, (*marks, *([b] * p), *([inverse(b)] * q))))

    @lru_cache(maxsize=None)
    def ignore(f, g, i, j):
        if f in (0, 1) and g == 2:
            return tuple(inverse_phases(tapes[f], tapes[g], i, j))
        if 4 <= f < 4 + p <= g:
            if (f, g) == (4, 4 + p):
                return tuple(inverse_phases(tapes[f], tapes[g], i, j))
            return ignore(4, 4 + p, i, j)
        return ()

    return marks, b, tapes, ignore


def replay_input(p, q):
    marks, b, tapes, ignore = prepared_forward_bands(p, q)
    residual = b if p > q else inverse(b)
    assert not Search().visit(state(map(input_class, (*marks, residual))))
    table = json.loads((HERE / "c0-three-face-band-weights.json").read_text())[f"{p},{q}"]
    scale, weights = table["bound"], table["weights"]
    assert type(scale) is int and scale > 0 and all(type(w) is int for w in weights)
    minimum = -(-sum(weights) // scale)
    print(f"forward ({p},{q}): weight {sum(weights)}, band bound {scale}, E in [{minimum},15].", flush=True)
    return minimum, native_input(tapes, scale, weights, minimum, ignore)


def triangle_input(raw):
    """Discard phases with an end that cannot belong to an identity triangle."""
    lines = raw.splitlines()
    holes, cuts, original, scale, budget = map(int, lines[0].split())
    rows = [tuple(map(int, line.split())) for line in lines[1:1 + cuts]]
    labels = [row[:3] for row in rows]
    options = []
    for line in lines[1 + cuts:]:
        a, b, width, deficit, nphase, *phases = map(int, line.split())
        assert len(phases) == 2 * nphase
        last_a, last_b = a, b
        for _ in range(width - 1):
            last_a, last_b = rows[last_a][3], rows[last_b][3]
        prev_a, prev_b = rows[a][4], rows[b][4]
        ends = [((s, t), (prev_a, last_b, (labels[prev_a][2] + s) % 3),
                 (prev_b, last_a, (labels[prev_b][2] + t) % 3))
                for s, t in zip(phases[::2], phases[1::2], strict=True)]
        options.append(((a, b, width, deficit), ends))

    while True:
        supported = possible_triangle_ends(labels, {end for _, ends in options for _, a, b in ends for end in (a, b)})
        surviving = []
        for band, ends in options:
            phases = [end for end in ends if end[1] in supported and end[2] in supported]
            if phases:
                surviving.append((band, phases))
        if surviving == options:
            break
        options = surviving

    print(f"E=15 all triangles: {original} -> {len(options)} band options.", flush=True)
    bands = [(*band, len(ends), *(x for phase, _, _ in ends for x in phase)) for band, ends in options]
    rows = [(holes, cuts, len(bands), scale, budget), *rows, *bands]
    return "\n".join(" ".join(map(str, row)) for row in rows) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=("2,1", "1,2"))
    parser.add_argument("edges", nargs="*", type=int)
    args = parser.parse_args()
    p, q = map(int, args.split.split(","))
    minimum, raw = replay_input(p, q)
    modes = args.edges or list(range(minimum, 16))
    assert all(minimum <= edges <= 15 for edges in modes)
    triangle_raw = triangle_input(raw) if 15 in modes else raw

    with tempfile.TemporaryDirectory(prefix="ak3-three-faces-") as workdir:
        binary = Path(workdir) / "check"
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
                        str(HERE / "check_c0_two_face_bands.cpp"), "-o", str(binary)], check=True)

        def check(edges):
            candidate_input = triangle_raw if edges == 15 else raw
            result = subprocess.run([str(binary), str(edges)], text=True, input=candidate_input,
                                    stdout=subprocess.PIPE, check=True)
            print(f"forward ({p},{q}) at {edges} bands: {result.stdout.strip()}", flush=True)
            return result.stdout.startswith("excluded ")

        with ThreadPoolExecutor(max_workers=4) as pool:
            assert all(pool.map(check, modes))


if __name__ == "__main__":
    main()
