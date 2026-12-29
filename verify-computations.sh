#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash reproduce.sh
bash verify-data.sh
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 scripts/check_paper.py
python3 scripts/check_boxes.py certificates
python3 scripts/check_experiments.py certificates
python3 scripts/shorter.py
python3 scripts/compare.py
python3 scripts/averaged13.py
python3 scripts/yoshida486.py
