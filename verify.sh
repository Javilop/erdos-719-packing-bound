#!/usr/bin/env bash
# Project checks. Run from this directory.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
if [ -n "${PYTHONOPTIMIZE:-}" ]; then
  printf '%s\n' 'Run with assertions enabled.' >&2
  exit 2
fi
python3 -B -c 'import sys; sys.exit(sys.flags.optimize != 0)'
if command -v sha256sum >/dev/null; then
  sha256sum --quiet -c SHA256SUMS
else
  shasum -a 256 -c SHA256SUMS >/dev/null
fi
for f in colour geometry adaptive products
do
  python3 -B "$f.py"
done | diff -u certificate.txt -
printf '%s\n' 'Integrity, finite tests and negative controls passed.'
if [ "${WITH_LEAN:-0}" = 1 ]; then
  bash ci/check.sh
fi
