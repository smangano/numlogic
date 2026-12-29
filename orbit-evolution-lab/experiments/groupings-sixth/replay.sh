#!/usr/bin/env bash
# Rebuild the shared ceiling in a fresh directory. No historical SAT data is trusted.
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=orbit-evolution-lab/experiments
here=$base/groupings-sixth
case "${1:-}" in
    ''|--pilot|--keep) ;;
    *) echo "usage: $0 [--pilot|--keep]" >&2; exit 2 ;;
esac
cache=$(mktemp -d)
if [[ ${1:-} == --keep ]]; then
    echo "Retaining generated Lean sources and logs in $cache"
else
    trap 'rm -rf "$cache"' EXIT
fi
bash "$here/graph-replay.sh" "$cache"
bash "$base/groupings-guarded/replay.sh" "$cache"
bash "$here/covers/replay.sh" "$cache"

export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
check_module() {
    lake env lean -R "$1" -o "$cache/$2.olean" -j1 -s65536 \
        -T10000000 -DmaxRecDepth=16384 -DwarningAsError=true "$1/$2.lean"
    lake env leanchecker -v "$2"
}
check_module "$here" Conditional
if [[ ${1:-} == --pilot ]]; then exit 0; fi

# One state relabeling per code and one set of covers for all three.
lake build --wfail SmallMachineRemainder
lake env leanchecker -v SmallMachineRemainder
check_module "$here" ScannerStarts
check_module "$here" ShortCovers

# Test the fallback on a synthetic word with an empty penultimate layer.
# This certificate is deliberately absent from the imports of Complete.
(
    cd "$here/covers"
    python3 -B -S -m doctest fallback.py
    python3 -B -S - <<'PY' > "$cache/FallbackControl.lean"
import sys
from build import write_lean
from fallback import reachable
word = 'GGGGS'
write_lean(0, dict(word=word, min_width=9+len(word)), reachable(word), sys.stdout, full=True)
PY
)
check_module "$cache" FallbackControl
LEAN_NUM_THREADS=1 lake env python3 -B -S "$here/covers/batch.py" "$cache" \
    --jobs "${OEL_JOBS:-2}"
check_module "$here" Complete | tee "$cache/Complete.log"
grep -Fxq "'Sixth1494.sharedBound' depends on axioms: [propext, Quot.sound]" "$cache/Complete.log"
