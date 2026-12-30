#!/usr/bin/env bash
# Run under lake env in the proof directory, with the core modules already
# on LEAN_PATH. The caller can pass the scratch directory used by check.sh.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# == 0 ]]; then
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
else
  out=$1
fi
export LEAN_PATH="$out:${LEAN_PATH:-}"
case "$(uname -s)" in
  Darwin) ext=dylib ;;
  Linux) ext=so ;;
  *) echo 'Use macOS or Linux for the native rank replay.' >&2; exit 2 ;;
esac
echo "Compiling RankKernel from source"
lean -s 65536 -o "$out/RankKernel.olean" -c "$out/RankKernel.c" "$PWD/RankKernel.lean"
leanc -O3 -fPIC -DLEAN_EXPORTING -shared -o "$out/RankKernel.$ext" "$out/RankKernel.c"
for file in RankDet RankJet; do
  echo "Checking $file"
  lean -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo "Checking RankValues through order eleven"
lean --plugin="$out/RankKernel.$ext" -s 65536 -o "$out/RankValues.olean" "$PWD/RankValues.lean"
echo "Checking RankProof"
lean -s 65536 -o "$out/RankProof.olean" "$PWD/RankProof.lean"
echo "Checking RankAlgebra"
lean -s 65536 -o "$out/RankAlgebra.olean" "$PWD/RankAlgebra.lean"
echo "Checking TreeAlgebra"
lean -s 65536 -o "$out/TreeAlgebra.olean" "$PWD/TreeAlgebra.lean"
echo "Verified modular determinants and polynomial presentations for all eleven truncations."
for file in StageRank RelationIdeal ExactSpecialization RationalElimination RawIdeal; do
  echo "Checking $file"
  lean -DwarningAsError=true -s 65536 -o "$out/$file.olean" "$PWD/$file.lean"
done
echo 'Verified sharp full-rank thresholds, the relation ideals and exact specialization.'
echo 'Checking PaddingRank'
lean -DwarningAsError=true -s 65536 -o "$out/PaddingRank.olean" "$PWD/PaddingRank.lean"
echo 'Verified the rank bound at the padded order-eleven solution.'
