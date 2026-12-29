#!/usr/bin/env bash
# Verify the released reader, exact two-input control, prefix cover and prices.
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=orbit-evolution-lab/experiments
here=$base/groupings-guarded
proof=$base/groupings-expanded/verified
# A caller assembling a larger proof may retain these modules in its scratch directory.
if [[ $# == 0 ]]; then
    cache=$(mktemp -d)
    trap 'rm -rf "$cache"' EXIT
else
    cache=$1
fi

python3 -B -S "$here/cover.py" > "$cache/RecordOneData.lean"
cmp "$here/RecordOneData.lean" "$cache/RecordOneData.lean"

lake build --wfail OELGroupingGuarded OELGroupingGuardPrices OELGroupingGuardPrefixes \
    OELGroupingMoves OELCoverageIndex
export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
compile_module() {
    lake env lean -j1 -s65536 -T10000000 -DmaxRecDepth=16384 -DwarningAsError=true \
        -R "$1" -o "$cache/$2.olean" "$1/$2.lean"
}
compile_module "$proof" Proof000
for module in Record52 RecordOneData RecordOne Bounds; do
    compile_module "$here" "$module"
done
lake env leanchecker -v SmallMachine1494Top OELGroupingExclusions OELGroupingGuarded \
    OELGroupingGuardPrices OELGroupingGuardPrefixes Proof000 Record52 RecordOneData RecordOne Bounds

# Tie the literal words to the published records. This is a provenance test.
# Neither the proof nor the checker takes any SAT result as a premise.
python3 -B -S - "$base/groupings-audit/fixture.json" <<'PY' | lake env lean -DwarningAsError=true --stdin
import json
import sys
from pathlib import Path
records = {r['id']: r for r in json.loads(Path(sys.argv[1]).read_bytes())}
def word(i):
    return [dict(G=1, S=-2)[m] for m in records[i]['word']]
if records[1]['min_width'] != 49 or records[52]['min_width'] != 17:
    raise ValueError('Historical thresholds changed')
print('import Bounds')
print('open Guarded1494')
for name, value in [('recordOne', word(1)), ('record52', word(52)),
                    ('fourWords', [word(i) for i in (7, 21, 22, 24)])]:
    print(f'example : {name} = {value} := by decide +kernel')
PY
