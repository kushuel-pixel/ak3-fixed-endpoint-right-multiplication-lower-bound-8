"""Replay the five final forward diagrams whose regions are triangles and squares."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_c0_three_face_bands import HERE, prepared_forward_bands, replay_input
from check_c0_two_face_bands import native_input


REMAINING = {"1,2": (13,), "2,2": (13, 14), "2,3": (16, 17)}


def final_input(split):
    p, q = map(int, split.split(","))
    if split == "1,2":
        return replay_input(p, q)[1]
    # A least-area diagram has no opposite ordinary dipole. The marked
    # inverse pair is screened by prepared_forward_bands.
    _, _, tapes, ignore = prepared_forward_bands(p, q)
    table = json.loads((HERE / "c0-final-band-weights.json").read_text())[split]
    scale, weights = table["bound"], table["weights"]
    assert type(scale) is int and scale > 0 and all(type(w) is int for w in weights)
    minimum = -(-sum(weights) // scale)
    assert minimum <= min(REMAINING[split])
    print(f"forward ({split}): cut weight {sum(weights)}, band bound {scale}, E >= {minimum}.", flush=True)
    return native_input(tapes, scale, weights, minimum, ignore)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=REMAINING)
    parser.add_argument("edges", nargs="*", type=int)
    args = parser.parse_args()
    remaining = REMAINING[args.split]
    edges = args.edges or remaining
    if any(edge not in remaining for edge in edges):
        parser.error(f"the remaining band counts for ({args.split}) are {remaining}")
    raw = final_input(args.split)
    with TemporaryDirectory(prefix="ak3-final-bands-") as workdir:
        binary = Path(workdir) / "check"
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
                        str(HERE / "check_c0_two_face_bands.cpp"), "-o", str(binary)], check=True)
        for edge in edges:
            result = subprocess.run([str(binary), str(edge), "--squares"], input=raw, text=True,
                                    stdout=subprocess.PIPE, check=True)
            assert result.stdout.startswith("excluded "), result.stdout
            print(f"forward ({args.split}) at {edge} bands: {result.stdout.strip()}", flush=True)


if __name__ == "__main__":
    main()
