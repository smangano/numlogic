#!/usr/bin/env bash
# Fresh replay of both pilot checks and all prerequisites of the bridge.
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=orbit-evolution-lab/experiments
here=$base/groupings-sixth
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
bash "$here/graph-replay.sh" "$cache"
bash "$base/groupings-guarded/replay.sh" "$cache"
bash "$here/covers/replay.sh" "$cache"

export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -R "$here" -o "$cache/Conditional.olean" -j1 -s65536 \
    -T10000000 -DmaxRecDepth=16384 -DwarningAsError=true "$here/Conditional.lean"
lake env leanchecker -v Conditional
