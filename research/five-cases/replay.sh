#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

case "${1-}" in
  '') ;;
  --compare-submitted) ;;
  *) echo "usage: replay.sh [--compare-submitted]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then exit 2; fi

objects=$(mktemp -d)
trap 'rm -rf -- "$objects"' EXIT
export LEAN_PATH="$objects${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Model Data Certificate KernelBounds; do
  lean -o "$objects/$module.olean" "$module.lean"
done
python3 -B kernel_checks.py "$objects" --jobs "${AK3_LEAN_JOBS:-2}"
lean -o "$objects/FiveCases.olean" FiveCases.lean
lean --stdin <<'LEAN'
import FiveCases
#check AK3.Final.five_cases_excluded
#print axioms AK3.Final.five_cases_excluded
LEAN

if [[ ${1-} == --compare-submitted ]]; then
  python3 -B generate.py --check
  lean --run CompareBands.lean >"$objects/bands.txt"
  lean --run CompareBands.lean --labels >"$objects/labels.txt"
  python3 -B compare.py "$objects/bands.txt" "$objects/labels.txt"
fi
