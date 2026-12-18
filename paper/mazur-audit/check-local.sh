#!/usr/bin/env bash
# Run inside the combined Lake project, under "lake env bash".
set -eu
audit_dir=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$audit_dir/../.." && pwd)
objects=$(mktemp -d)
export LEAN_PATH="$objects:$LEAN_PATH"
for module in CollatzDescent CollatzRunDescent CollatzCoalescence CollatzMersenneReentry CollatzReentryDensity
do
  lean -R "$repo/lean" -o "$objects/$module.olean" "$repo/lean/$module.lean"
done
lean -R "$audit_dir" -o "$objects/StatementBridge.olean" "$audit_dir/StatementBridge.lean"
lean --stdin <<'LEAN'
import StatementBridge
#print axioms MazurStatementBridge.positive_density_ordinary_deadline
#print axioms MazurStatementBridge.fixed_targets
#print axioms MazurStatementBridge.exact_nine_criterion
LEAN
