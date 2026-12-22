#!/usr/bin/env bash
# Extra grid (2026-12-22 14:50 UTC): the seven still-open fast machines at 4, 5 and 6 ticks, up to 6 states.
cd "$(dirname "$0")"
PY=$HOME/collatz-automata/venv/bin/python
for n in 1 2 3 4 5 6; do
  for g in 4 5 6; do
    for code in 40338 13814 14247 1494 14031 13815 40374; do
      nice $PY -B wdfa.py $code $n $g 7 60 >> out/gaps-$code.txt
    done
  done
done
echo "END $(date -u +%FT%TZ)"
