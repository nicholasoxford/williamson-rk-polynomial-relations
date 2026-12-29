#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash verify-computations.sh
(cd proof && lake env bash check.sh)
