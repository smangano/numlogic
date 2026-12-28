#!/usr/bin/env bash
# The replay and the witness search use the identical, pinned Lean tables.
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=orbit-evolution-lab/experiments
here="$base/groupings-joint"
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
lake build --wfail OELGroupingJoint OELGroupingMoves OELCoverageIndex
export LEAN_PATH="$cache${LEAN_PATH:+:$LEAN_PATH}"
lean_check() {
  lake env lean -j1 -s65536 -T10000000 -DwarningAsError=true "$@"
}

# All original files use Test1494. Change just the enclosing namespace.
reader() {
  local name="$1" src="$base/groupings-$2" expected="$3"
  if [[ $(git hash-object --no-filters "$src") != "$expected" ]]; then
    echo "Changed public input: $src" >&2
    exit 1
  fi
  sed -e "s/^namespace Test1494$/namespace $name/" -e "s/^end Test1494$/end $name/" \
    "$src" > "$cache/$name.lean"
  lean_check -R "$cache" -o "$cache/$name.olean" "$cache/$name.lean"
}
reader Reader14 reduction/verified/Proof001.lean f6726ccccab3ecb20b07748e20a71ba11177fa27
reader Reader27 matched/verified/Proof000.lean 4c8909d84327b206fefb01dce9cf4cecce6528f2
reader Reader29 expanded/verified/Proof013.lean b0d89cc16c08e9ba6863d65b9bc838c3a016fa07
reader Reader42 matched/verified/Proof002.lean 74ff2ae747421bafa9a1d9dbd4a11be2ade75e8e
lean_check -R "$here" -o "$cache/JointReaders.olean" "$here/JointReaders.lean"
case "${1:-verify}" in
  search) lean_check --run "$here/Search.lean" ;;
  verify)
    lean_check -R "$here" -o "$cache/JointResult.olean" "$here/JointResult.lean"
    lake env leanchecker -v OELGroupingJoint Reader14 Reader27 Reader29 Reader42 JointReaders JointResult
    ;;
  *) echo 'Usage: bash replay.sh [verify|search]' >&2; exit 2 ;;
esac
