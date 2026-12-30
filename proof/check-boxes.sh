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
for file in TableFlow TableStep TableOrder OrderNecessity OrderBoxes FlowError SmoothTaylor TreeExpansion Children Directions SeriesTaylor SeriesStep SeriesFlow ClassicalOrder Shear ShearSeparation DirectShear; do
  echo "Checking $file"
  lean -DwarningAsError=true -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo 'Verified the nonlinear one-step criterion through degree eleven and exact classical order for the five tables.'
for file in ShortBase ShortData ShortPoly ShortFixed ShortFlow ShortRelations ShortChecks ShortOrder ShortFamilies; do
  echo "Checking $file"
  lean -DwarningAsError=true -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo 'Verified the 13- and 14-stage families and their exact classical order six.'
for file in Composition TripleJump Shift Grading Merge RaiseOrder NextChain BoundedTree PlanarSeries PlanarTaylor PlanarStep GeneralOrder Yoshida; do
  echo "Checking $file"
  lean -DwarningAsError=true -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo 'Verified the tree criterion at arbitrary order, symmetric composition, exact order twelve at 486 stages and target attainment at 905 stages.'
