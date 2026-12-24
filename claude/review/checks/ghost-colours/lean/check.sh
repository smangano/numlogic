#!/bin/bash
# Regenerate the two Lean files, build them with warnings as errors, replay them in leanchecker and print their axioms.
# Run from this directory with lake, lean and leanchecker (Lean 4.29.0) on the PATH.   ./check.sh > check.log 2>&1
set -u
ROOT=$(cd ../../../../.. && pwd); HERE=$(pwd); T=$(mktemp -d)
lean --version
for c in 40374 13815; do
  python3 gen_price.py ../wdfa_$c.json $T/SmallMachine${c}Price.lean
  cmp $T/SmallMachine${c}Price.lean $ROOT/lean/SmallMachine${c}Price.lean && echo "lean/SmallMachine${c}Price.lean is the generator's output"
done
echo "escape hatches (sorry, native_decide, ofReduceBool, axiom, unsafe, implemented_by): $(cat $ROOT/lean/SmallMachine40374Price.lean $ROOT/lean/SmallMachine13815Price.lean | grep -c 'sorry\|native_decide\|ofReduceBool\|^axiom \|unsafe\|implemented_by')"
cd $ROOT
python3 -B tools/lake_roots.py --check; echo "lake_roots --check exit $?"
rm -rf .lake/build/lib/lean/SmallMachine40374Price.* .lake/build/lib/lean/SmallMachine13815Price.*
S=$(date +%s); lake build --wfail SmallMachine40374Price SmallMachine13815Price; echo "lake build --wfail exit $?, $(( $(date +%s) - S )) s"
export LEAN_PATH=$ROOT/.lake/build/lib/lean
for c in 40374 13815; do
  S=$(date +%s); leanchecker -v SmallMachine${c}Price; echo "leanchecker SmallMachine${c}Price exit $?, $(( $(date +%s) - S )) s"
  cat > $T/Ax.lean <<EOT
import SmallMachine${c}Price
open SmallMachineSlow SmallMachineBound
#check @SmallMachine${c}Price.cycles
#check @SmallMachine${c}Price.nonincrease
#check @SmallMachine${c}Price.run_bound
#print axioms SmallMachine${c}Price.cycles
#print axioms SmallMachine${c}Price.nonincrease
#print axioms SmallMachine${c}Price.run_bound
example : Cycles ${c} := SmallMachine${c}Price.cycles
EOT
  lean $T/Ax.lean; echo "axiom file exit $?"
done
