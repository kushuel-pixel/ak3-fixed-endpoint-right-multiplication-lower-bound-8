"""Replay the integer and search steps of the AK(3) lower-bound proof."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import subprocess
import sys


VERIFIED = Path(__file__).resolve().parent / "verified"
FINAL_CASES = {"1,2": (13,), "2,2": (13, 14), "2,3": (16, 17)}


def band_results(split, counts):
    return tuple(f"forward ({split}) at {count} bands: excluded " for count in counts)


STEPS = (
    (("check_c0_spherical_cuts.py", "0", "1"),
     ("forward/zero: excluded", "forward/+: excluded", "forward/-: excluded")),
    (("check_c0_uniform_bands.py",), (
        "excluded for 1 or more faces of sign + alone",
        "excluded for 3 or more faces of sign - alone",
        "1 n(+) <= 2 n(-) + 1",
    )),
    (("check_c0_two_face_bands.py",), ("forward/--:",)),
    (("check_c0_two_face_bands.py", "--mixed"),
     tuple(f"forward/+- at {count} bands: excluded " for count in range(9, 13))),
    (("check_c0_marked_area.py",), (
        "122924 p + 122924 q <= -515260",
        "220086 p + 220080 q <= 1449870",
        "-906537 p + 722620 q <= 2351204",
    )),
    (("check_c0_extremal_bands.py",), (
        "Forward equality p = 2q + 1 excluded",
        "2(p+q) - 5 <= 22 delta",
    )),
    (("check_c0_three_face_bands.py", "2,1"), band_results("2,1", (13, 14, 15))),
    (("check_c0_three_face_bands.py", "1,2", "11", "12", "15"), band_results("1,2", (11, 12, 15))),
    (("check_c0_near_equality.py",), ("Necessary ranges for q >= 1:",)),
    (("check_c0_triangle_angles.py",),
     ("p=2q-1, delta=2:", "p=2q-1, delta=3:")),
    (("check_c0_annular_split.py",), ("63 boundary partitions excluded.",)),
    *((("check_c0_final_bands.py", split), band_results(split, counts))
      for split, counts in FINAL_CASES.items()),
)


def replay(step):
    command, expected = step
    label = " ".join(command)
    print(f"Running {label}", flush=True)
    result = subprocess.run([sys.executable, "-E", "-B", *command], cwd=VERIFIED,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or any(fragment not in result.stdout for fragment in expected):
        raise RuntimeError(f"Replay failed for {label}:\n{result.stdout}")
    return label, result.stdout


def check_case_coverage(angle_output):
    # Bounds independent of band count. The (1,5) exclusion is from the
    # marked-area inequality, and the remaining claims are checked in replay.
    excluded_splits = {(1, 5)}
    excluded_edges = {(1, 2, edge) for edge in (11, 12, 15)}
    triangles_and_squares = set()
    minima = {(1, 2): 11}
    lines = set()
    for table in json.loads((VERIFIED / "c0-triangle-angle-weights.json").read_text()):
        lines.update((claim["gap"], claim["delta"], claim["max_q"])
                     for claim in table.get("lines", []))
        for claim in table.get("splits", []):
            p, q = claim["split"]
            if "delta" not in claim:
                assert f"({p},{q}), every band count:" in angle_output
                excluded_splits.add((p, q))
            else:
                edge = 3 * (p + q + 2) - claim["delta"]
                if claim.get("other_region"):
                    assert f"({p},{q}), E={edge} with a region other than a triangle or square:" in angle_output
                    triangles_and_squares.add((p, q, edge))
                else:
                    assert f"({p},{q}), E={edge}:" in angle_output
                    excluded_edges.add((p, q, edge))
        for claim in table.get("minimum_edges", []):
            p, q = claim["split"]
            minimum = claim["minimum"]
            assert f"({p},{q}): E >= {minimum} from the cut weights." in angle_output
            minima[p, q] = minimum
    assert {(1, 2, 1), (1, 3, 1)} <= lines
    # Only positive p and q survive the single-sign tests. At area >= 3,
    # the Euler ceiling itself was excluded by the extremal-band check.
    remaining = {}
    for q in range(1, 6):
        for p in range(1, min(6 - q, 2 * q - 2) + 1):
            if (p, q) in excluded_splits:
                continue
            counts = tuple(edge for edge in range(minima[p, q], 3 * (p + q + 2))
                           if (p, q, edge) not in excluded_edges)
            assert all((p, q, edge) in triangles_and_squares for edge in counts)
            remaining[f"{p},{q}"] = counts
    assert remaining == FINAL_CASES, remaining


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not __debug__:
        parser.error("run the replay with assertions enabled")
    outputs = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for job in as_completed([pool.submit(replay, step) for step in STEPS]):
            label, output = job.result()
            outputs[label] = output
            print(f"Passed {label}", flush=True)
    check_case_coverage(outputs["check_c0_triangle_angles.py"])
    for split in FINAL_CASES:
        for line in outputs[f"check_c0_final_bands.py {split}"].splitlines():
            if line.startswith(f"forward ({split}) at "):
                print(line)
    print("Verified the integer bounds and all five final forward cases.")


if __name__ == "__main__":
    main()
