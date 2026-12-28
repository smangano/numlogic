#!/bin/sh
# Depth-16 rungs for budgets M = 12..15 (states excluded: M), with deterministic colouring with and without power conflicts.
# usage (from the repository root): sh claude/review/checks/rigidity/cheapest/rung16.sh RUNDIR [python] [jobs]
# SEARCH_SECS: CPU-time limit of each search (default 3000).
# RUNDIR must hold filter_16.txt (made by ladder.sh 16 ...). Writes RUNDIR/r16_M<M>.txt (search) and RUNDIR/r16_M<M>.verdicts.txt.
set -e
HERE=$(cd "$(dirname "$0")" && pwd); RUN=$1; PY=${2:-python3}; JOBS=${3:-6}
${CXX:-c++} ${CXXFLAGS:--O3 -std=c++17} -o "$RUN/cheapest_all_fixed" "$HERE/cheapest_all.cpp"
cd "$RUN"; test -s filter_16.txt
# SPECS: budgets as "M gap" pairs separated by commas (gap = floor(3M/2) - 2); default the four budgets 12..15
SPECS=${SPECS:-12 16,13 17,14 19,15 20}
OLDIFS=$IFS; IFS=,
for spec in $SPECS; do
  IFS=$OLDIFS; set -- $spec; M=$1; G=$2; LEN=$((1 + 16 * G)); C=$((M - 1))
  ALLW=1 ./cheapest_all_fixed filter_16.txt 16 $G $LEN ${SEARCH_SECS:-3000} $M > r16_M$M.txt
  grep -q "search complete" r16_M$M.txt || { echo "M $M: search NOT complete"; tail -1 r16_M$M.txt | cut -c1-120; continue; }
  grep '^W' r16_M$M.txt | cut -d' ' -f2 > r16_M$M.words
  echo "M $M gap $G length<=$LEN: $(grep -v '^W' r16_M$M.txt | tail -1 | cut -c1-110) | words listed $(wc -l < r16_M$M.words)"
  : > r16_M$M.verdicts.txt
  export PY HERE C; OUT=r16_M$M.verdicts.txt; export OUT
  xargs -P $JOBS -n 1 sh -c 'a=$(POW=2 "$PY" "$HERE/det_word.py" 16 $C "$1" | grep depth); b=$(POW=6 "$PY" "$HERE/det_word.py" 16 $C "$1" | grep depth); echo "$1 | $a | $b" >> "$OUT"' _ < r16_M$M.words
  echo "M $M, $C colours: words $(wc -l < r16_M$M.verdicts.txt); deterministic True (powers 2): $(grep -c 'powers to 2 .*deterministic True' r16_M$M.verdicts.txt || true); deterministic True (powers 6): $(grep -c 'powers to 6 .*deterministic True' r16_M$M.verdicts.txt || true); plain True (powers 2): $(grep -c 'powers to 2 [^|]*| [0-9]* colours: plain True' r16_M$M.verdicts.txt || true); plain True (powers 6): $(grep -c 'powers to 6 [^|]*| [0-9]* colours: plain True' r16_M$M.verdicts.txt || true)"
done
