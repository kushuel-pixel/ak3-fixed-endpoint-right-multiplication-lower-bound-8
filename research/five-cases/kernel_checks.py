"""Generate and kernel-check bounded intervals of the five finite certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import subprocess

CASES = ("c12e13", "c22e13", "c22e14", "c23e16", "c23e17")
HEADER = """import KernelBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace AK3.Final

"""


def intervals(lo, hi, width):
    return [(a, min(a+width, hi)) for a in range(lo, hi, width)]


def joined(parts):
    """Join adjacent half-open intervals with explicit, kernel-checked bounds."""
    if len(parts) == 1:
        return parts[0][2]
    k = len(parts)//2
    start, mid, end = parts[0][0], parts[k][0], parts[-1][1]
    return (f"(spanJoin (start := {start}) (n := {mid-start}) (m := {end-mid}) "
            f"{joined(parts[:k])} {joined(parts[k:])})")


def band_module(start, end):
    lines = [HEADER]
    rows = []
    for i in range(start, end):
        pieces = []
        for a,b in intervals(0,338,32):
            name = f"band_{i}_{a}"
            lines.append(f"private theorem {name} : Span (jointBand {i}) {a} {b-a} := "
                         "spanOfCheck (by decide +kernel)")
            pieces.append((a,b,name))
        name = f"row_{i}"
        lines.append(f"private theorem {name} : Span jointRow {i} 1 := "
                     f"spanSingle (rowOfSpan {joined(pieces)})")
        rows.append((i,i+1,name))
    lines.append(f"theorem bandRows{start} : Span jointRow {start} {end-start} := {joined(rows)}")
    return "\n".join([*lines, "end AK3.Final", ""])


def other_module(case):
    lines = [HEADER]
    for label, predicate, size, width in (
        ("triangles", f"triangleCheck inputs {case}Prices", 38, 1),
        ("squares", f"squareCheck inputs {case}Prices", 338, 4),
        ("marks", f"(fun i => decide ((cutsOf {case}).count i ≤ 1))", 54, 4),
    ):
        parts = []
        for a,b in intervals(0,size,width):
            name = f"{label}_{a}"
            lines.append(f"private theorem {name} : Span ({predicate}) {a} {b-a} := "
                         "spanOfCheck (by decide +kernel)")
            parts.append((a,b,name))
        lines.append(f"theorem {case}_{label} : Span ({predicate}) 0 {size} := {joined(parts)}")
    lines.append(f"theorem {case}_gap : strictGap {case}Prices {case} := by decide +kernel")
    return "\n".join([*lines, "end AK3.Final", ""])


def sources():
    spans = intervals(0,338,6)
    modules = {f"BandRows{a}": band_module(a,b) for a,b in spans}
    modules.update({f"Regions_{case}": other_module(case) for case in CASES})
    lines = [*(f"import {name}" for name in modules), "", "namespace AK3.Final"]
    lines.append("theorem kernelBands : Span jointRow 0 338 := " +
                 joined([(a,b,f"bandRows{a}") for a,b in spans]))
    for case in CASES:
        lines.append(f"""theorem {case}_checked : Checked inputs {case}Prices {case} where
  bands := bandsOfJoint kernelBands (by simp [prices])
  triangles := fun i hi => {case}_triangles i (by omega) (by exact hi)
  squares := fun i hi => {case}_squares i (by omega) (by omega)
  markedCuts := fun i hi => of_decide_eq_true ({case}_marks i (by omega) (by omega))
  gap := {case}_gap""")
    return modules, "\n".join([*lines, "end AK3.Final", ""])


def build(target, name):
    log = target / f"{name}.log"
    with log.open("w") as output:
        result = subprocess.run(["lean", "-j1", "-o", f"{name}.olean", f"{name}.lean"],
                                cwd=target, env={**os.environ, "LEAN_PATH": str(target)},
                                stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{name} failed ({result.returncode})\n{log.read_text()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    target = args.directory.resolve()
    modules, assembly = sources()
    for name, source in modules.items():
        (target/f"{name}.lean").write_text(source)
    (target/"KernelChecks.lean").write_text(assembly)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(build, target, name) for name in modules]
        for i, future in enumerate(as_completed(work), 1):
            future.result()
            print(f"Checked {i}/{len(work)} modules", flush=True)
    build(target, "KernelChecks")


if __name__ == "__main__":
    main()
