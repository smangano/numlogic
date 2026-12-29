#!/usr/bin/env bash
# The optional directory preserves the oleans for the composition check.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
out=${1:-"$tmp"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$(dirname "$0")/../../../.."
here=orbit-evolution-lab/experiments/groupings-sixth/covers
for n in 80 65 88; do
    python3 -B -S "$here/build.py" "$n" > "$tmp/generated.lean"
    cmp "$here/Long$n.lean" "$tmp/generated.lean"
done
python3 -B -S "$here/build.py" --table > "$tmp/bytes"
sed -n 's/^private def packed : Nat := //p' "$here/FastScan.lean" | cmp - "$tmp/bytes"

lake build --wfail OELGroupingGuardPrefixes
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for module in FastScan CoverTree Long80 Long65 Long88; do
    echo "Checking $module"
    lake env lean -j1 -s65536 -T10000000 -DmaxRecDepth=16384 -DwarningAsError=true \
        -R "$here" -o "$out/$module.olean" "$here/$module.lean"
done
lake env leanchecker -v FastScan CoverTree Long80 Long65 Long88
