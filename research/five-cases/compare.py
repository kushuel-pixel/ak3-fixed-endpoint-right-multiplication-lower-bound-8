"""Compare every projected phased band to the input enumerator of ACC-P000040."""
from pathlib import Path
import sys

from generate import CASES
from check_c0_three_face_bands import prepared_forward_bands
from check_c0_two_face_bands import phase_bands
from itertools import accumulate


def key(a, b, width):
    x, y = sorted((a, b))
    return (*x, *y, width)


def submitted(p, q):
    _, _, tapes, ignored = prepared_forward_bands(p, q)
    offsets = list(accumulate(map(len, tapes), initial=0))
    # Project each ordinary copy onto the representative of its sign.
    folded = [(offsets[f] if f < 4 else (54 if f < 4 + p else 196)) + j
              for f, tape in enumerate(tapes) for j in range(len(tape))]
    prev = [base + (j-1) % len(tape) for base, tape in zip(offsets, tapes) for j in range(len(tape))]
    heights = [z for tape in tapes for _, _, z in tape]
    result = set()
    for (i,j), pairs, phases in phase_bands(tapes, offsets, ignored):
        partner = {k: v for a,b in pairs for k,v in ((a,b),(b,a))}
        for s,t in phases:
            a = folded[prev[i]], folded[partner[i]], (heights[prev[i]]+s) % 3
            b = folded[prev[j]], folded[partner[j]], (heights[prev[j]]+t) % 3
            result.add(key(a, b, len(pairs)))
    return result


def main(path):
    computed = set()
    with path.open() as source:
        for line in source:
            i,j,s,k,l,t,w = map(int, line.split())
            computed.add(key((i,j,s), (k,l,t), w))
    print(f"Lean catalogue: {len(computed)} projected phased bands")
    for p,q in sorted({(p,q) for p,q,_ in CASES}):
        original = submitted(p, q)
        missing = original - computed
        if missing:
            raise ValueError(f"Missing band at {(p,q)}: {min(missing)}")
        print(f"({p},{q}): covered all {len(original)} submitted projected phased bands; "
              f"{len(computed-original)} additional bands in the relaxation")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
