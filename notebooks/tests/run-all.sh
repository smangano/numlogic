#!/bin/bash
# Run from the repository root. Check the Atlas without overwriting its saved output.
status=0
run_check() {
  echo "=== $*"
  "$@" || status=1
}
run_check python3 -B tools/test_atlas_notebook.py
run_check wolframscript -file notebooks/build-atlas.wls check
run_check wolframscript -file notebooks/tests/research-atlas.wls
run_check wolframscript -file notebooks/tests/run-tests.wls
run_check wolframscript -file notebooks/tests/compare-with-originals.wls
run_check wolframscript -file notebooks/build-notebooks.wls
exit $status
