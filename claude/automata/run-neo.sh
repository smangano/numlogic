#!/usr/bin/env bash
# Neo runs.  Budget: 24 hours wall clock in total, then everything is killed.
# usage: nohup ./run-neo.sh > run-neo.log 2>&1 &
set -u
cd "$(dirname "$0")"
PY=${PY:-$HOME/collatz-automata/venv/bin/python}
CADICAL=${CADICAL:-$HOME/collatz-lenses/rewriting-collatz/cadical}
mkdir -p out
END=$(( $(date +%s) + 24*3600 ))

# (2) closed regular sets for the growers: sizes 1.. until one instance times out (6 h cap each)
far() { # code x0 perm
  for n in $(seq 1 24); do
    [ $(date +%s) -ge $END ] && break
    r=$($PY -B far.py $1 $2 $n $3 --cadical $CADICAL --time 21600)
    echo "$r $(date -u +%FT%TZ)" >> out/far-$1-$2.txt
    case "$r" in UNSAT*) ;; *) break;; esac
  done
}
for x in 11 16 17 20; do far 11286 $x --perm & done
for x in 4 5 6 8;    do far 23643 $x --perm & done
for x in 2 4 5 6;    do far 28724 $x --perm & done
for x in 4 5 6 7;    do far 1611 $x "" & done
for x in 10 15 16 19; do far 20358 $x "" & done

# (1) priced automata for the open fast machines, 315 last
for n in 1 2 3 4 5 6 7; do
  for g in 1 2 3; do
    for code in 23649 13820 40338 14031 40554 1494 13815 13814 40374 14247 315; do
      [ $(date +%s) -ge $END ] && break 3
      $PY -B wdfa.py $code $n $g 7 100 >> out/wdfa-$code.txt
    done
  done
done
echo "WDFA-END $(date -u +%FT%TZ)"
while [ $(date +%s) -lt $END ] && [ -n "$(jobs -r)" ]; do sleep 60; done
kill $(jobs -p) 2>/dev/null
pkill -u "$USER" -f "far.py" 2>/dev/null
echo "END $(date -u +%FT%TZ)"
