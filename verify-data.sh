#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/proof/data"
cp -r certificates "$tmp/"
python3 "$tmp/certificates/lean_data.py"
python3 "$tmp/certificates/box_data.py"
for f in children raw steps keep boxes; do
  cmp "proof/data/$f.txt" "$tmp/proof/data/$f.txt"
done
echo 'All five proof input files regenerated identically.'
