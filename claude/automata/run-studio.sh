#!/usr/bin/env bash
# Mac Studio run: runaway search on the five growers, 10 cores.
# Fixed grid: starts below 2^20, 3000 ticks, period up to 600, period growth up to 24.
# usage: nohup ./run-studio.sh > run-studio.log 2>&1 &
cd "$(dirname "$0")"
PY=${PY:-/Users/salmangano/ai/numlogic-work/venv/bin/python}
mkdir -p out
for code in 11286 23643 28724 1611 20358; do
  $PY -B bounce.py $code 1 1048576 3000 600 10 > out/bounce-$code.txt
done
echo "END $(date -u +%FT%TZ)"
