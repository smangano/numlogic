#!/usr/bin/env bash
# Replay only the synthetic controls and the public 14-state proof.
set -euo pipefail
cd "$(dirname "$0")/../../.."

lake build --wfail OELGroupingComposition OELGroupingMoves OELCoverageIndex
public=orbit-evolution-lab/experiments/groupings-reduction/verified
here=orbit-evolution-lab/experiments/groupings-composition
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
lake env lean -j1 -s65536 -T10000000 -DwarningAsError=true -R "$public" \
    -o "$cache/Proof001.olean" "$public/Proof001.lean"
export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DwarningAsError=true -R "$here" -o "$cache/Public1494.olean" "$here/Public1494.lean"
lake env leanchecker -v OELGroupingCycles OELGroupingExclusions OELGroupingComposition Proof001 Public1494
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import OELGroupingComposition
open OELGrouping.Exclusions
#print axioms states_size
#print axioms Checked.bound
#print axioms cycle_iff_checked
#print axioms bound_of_cycles
#print axioms Example.combined
#print axioms Example.halve
#print axioms Example.no_faster
LEAN
