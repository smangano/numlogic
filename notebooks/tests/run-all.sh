#!/bin/bash
# Runs every check for the notebooks: package tests, the comparison with the
# original notebooks, and the notebook build.  Run from the repository root.
status=0
for script in notebooks/tests/run-tests.wls notebooks/tests/compare-with-originals.wls notebooks/build-notebooks.wls; do
  if [ -f "$script" ]; then
    echo "=== $script"
    wolframscript -file "$script" || status=1
  fi
done
exit $status
