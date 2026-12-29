#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd certificates
python3 audit.py
python3 check.py
python3 stability.py
python3 tableau.py
python3 rank.py
python3 work.py
python3 test.py
