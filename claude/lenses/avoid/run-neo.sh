#!/usr/bin/env bash
# Census runs for the open classes mod 8.  Each run writes census-<class>-L<bits>.txt.
# usage: nohup ./run-neo.sh > run-neo.log 2>&1 &
set -u
cd "$(dirname "$0")"
g++ -O3 -fopenmp -o avoid avoid.cpp || exit 1
run() { # name mask L
  echo "START $1 L=$3 $(date -u +%FT%TZ)"
  ./avoid 3 "$2" "$3" 24 200 > "census-$1-L$3.txt.part" && mv "census-$1-L$3.txt.part" "census-$1-L$3.txt"
  echo "END   $1 L=$3 $(date -u +%FT%TZ)"
}
run 5mod8 32 36      # check: nodes=204668233 leaves=63245985
run 5mod8 32 48
run 7mod8 128 48
run 1mod8 2 48
run 0mod8 1 48
run 5mod8 32 56
run 5mod8 32 60
