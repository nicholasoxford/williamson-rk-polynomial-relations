#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Invoke this with "lake env bash check.sh" after fetching the pinned dependencies.
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for file in Williamson Forest Elimination Replay Reductions Polynomials Analysis Boxes BoxCases Counting Tangent Endpoints Enumeration Bernstein AxisCertificates Paper; do
    echo "Checking $file"
    lean -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
bash check-boxes.sh "$out"
bash check-rank.sh "$out"
if [[ "${1:-}" == "--proofs-only" ]]; then exit 0; fi
lean -c "$out/Minors.c" "$PWD/Minors.lean"
leanc -O3 -o "$out/minors" "$out/Minors.c"
"$out/minors"
echo "Finished all Lean checks."
