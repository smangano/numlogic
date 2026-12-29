#!/usr/bin/env bash
# Optional first argument is a scratch directory shared with the final bridge.
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=orbit-evolution-lab/experiments/groupings-sixth
if [[ $# == 0 ]]; then
    cache=$(mktemp -d)
    trap 'rm -rf "$cache"' EXIT
else
    cache=$1
fi
python3 -B -S "$here/graph.py" words > "$cache/SixthWords.lean"
python3 -B -S "$here/graph.py" tree > "$cache/SixthTree.lean"
for module in SixthWords SixthTree; do
    cmp "$cache/$module.lean" "$here/$module.lean"
done

lake build --wfail OELGroupingGuarded OELGroupingIndexedPrices
export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
modules=(SixthWords SixthTree GraphUpper GraphLower)
for module in "${modules[@]}"; do
    lake env lean -R "$here" -o "$cache/$module.olean" -j1 -s65536 \
        -T10000000 -DmaxRecDepth=16384 -DwarningAsError=true "$here/$module.lean"
done
lake env leanchecker -v OELGroupingIndexedPrices "${modules[@]}"
