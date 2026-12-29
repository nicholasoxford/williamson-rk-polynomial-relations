#!/usr/bin/env bash
# Run under lake env in the proof directory, with core modules available.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# == 0 ]]; then
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
else
  out=$1
fi
export LEAN_PATH="$out:${LEAN_PATH:-}"
for file in BoxEvaluator BoxVerified BoxJet BoxRun BoxBounds MatrixRoot RegularRoots ScalarBox Convolution LowPowers ScalarStep ScalarSigns BoxStability TreeRoots; do
  echo "Checking $file"
  lean -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo 'Verified the real roots, local dimensions, stability and exact tree orders for the five tables.'
