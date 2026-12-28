#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${RATE_MATHLIB_READY:-}" ]]; then
  lake update
  lake exe cache get
  exec lake env env RATE_MATHLIB_READY=1 bash replay.sh
fi
sha256sum -c MANIFEST.sha256
work=$(mktemp -d)
echo "Release audit directory $work"
cp *.lean *.py "$work/"
mkdir "$work/logs"
cp logs/arb.txt "$work/logs/"
cd "$work"
export LEAN_NUM_THREADS=2
ulimit -s 524288 || true
python3 -B verify.py
