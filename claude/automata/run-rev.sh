#!/usr/bin/env bash
# Top-bit-first priced automata for the seven open fast machines: up to 6 states, 1 to 6 ticks.
# Starts when run-gaps.sh has finished.  60 workers, niced.
cd "$(dirname "$0")"
PY=$HOME/collatz-automata/venv/bin/python
while pgrep -u "$USER" -f run-gaps.sh > /dev/null; do sleep 30; done
for n in 1 2 3 4 5 6; do
  for g in 1 2 3 4 5 6; do
    for code in 40338 13814 14247 1494 14031 13815 40374; do
      nice $PY -B wdfa_rev.py $code $n $g 7 60 >> out/rev-$code.txt
    done
  done
done
echo "END $(date -u +%FT%TZ)"
