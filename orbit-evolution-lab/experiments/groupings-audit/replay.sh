#!/usr/bin/env bash
# Reproduce the published bytes with the original inputs and fixed assignments.
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=orbit-evolution-lab/experiments/groupings-audit
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
(
  cd "$here"
  shasum -a 256 -c RESULTS.sha256
  echo "767fdfc4c003cef5621508c3b5a4c7f0d258c21ee33809b73b9df4a6797d881c  frozen.json" | shasum -a 256 -c -
  python3 -B -S -m unittest discover -s . -p 'test_*.py'
  python3 -B -S prepare.py > "$cache/frozen.json"
  cmp frozen.json "$cache/frozen.json"
  python3 -B -S audit.py frozen.json fixture.json "$cache/results.csv"
  cmp results.csv "$cache/results.csv"
  python3 -B -S report.py "$cache"
  cmp records.csv "$cache/records.csv"
  cmp by_method.csv "$cache/by_method.csv"
)
lake build --wfail OELGrouping
lake env lean -R "$here" -j1 -s65536 -DmaxRecDepth=16384 -T10000000 \
  -DwarningAsError=true -o "$cache/WidthExample.olean" "$here/WidthExample.lean"
LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}" lake env leanchecker -v WidthExample
