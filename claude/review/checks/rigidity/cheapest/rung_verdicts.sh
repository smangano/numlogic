#!/bin/sh
# Resumable colouring verdicts for one rung, power conflicts to 6 only (cheapest first: words whose power clique already
# exceeds the colours need no solver). One line per word, appended; words already in the verdict file are skipped.
# usage (from the repository root): sh .../rung_verdicts.sh RUNDIR K M [python] [jobs]
# POWER: largest power used for conflicts (default 6; 2 = ordinary crossings only).
# needs RUNDIR/filter_K.txt and RUNDIR/r<K>_M<M>.words; writes RUNDIR/r<K>_M<M>.pow6.txt
set -e
HERE=$(cd "$(dirname "$0")" && pwd); RUN=$1; K=$2; M=$3; PY=${4:-python3}; JOBS=${5:-6}; C=$((M - 1))
cd "$RUN"; W=r${K}_M$M.words; P=${POWER:-6}; OUT=r${K}_M$M.pow$P.txt; touch "$OUT"
cut -d' ' -f1 "$OUT" | sort > .done_$M; sort "$W" | comm -23 - .done_$M > .todo_$M
echo "words $(wc -l < "$W"), already done $(wc -l < .done_$M), to do $(wc -l < .todo_$M)"
export PY HERE C K OUT P
xargs -P "$JOBS" -n 1 sh -c 'a=$(POW=$P "$PY" "$HERE/det_word.py" $K $C "$1" | grep depth); echo "$1 | $a" >> "$OUT"' _ < .todo_$M
echo "M $M, $C colours, powers to $P: words $(wc -l < "$W"); lines $(wc -l < "$OUT"); explicit deterministic False $(grep -c 'deterministic False' "$OUT" || true) (of which by clique $(grep -c 'by clique' "$OUT" || true)); deterministic True $(grep -c 'deterministic True' "$OUT" || true); lines with no verdict $(grep -vc 'deterministic' "$OUT" || true)"
