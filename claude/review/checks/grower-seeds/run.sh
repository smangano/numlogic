#!/bin/sh
# Full run: for each of the three permutation machines, every seed below 2^LOG
# in blocks of 2^28, then the patterned seeds.  Resumable: a block whose "done"
# line is already in the log is skipped.
# Usage: ./run.sh THREADS [LOG=32] [BIN=./seedscan]
T=${1:?threads}; LOG=${2:-32}; BIN=${3:-./seedscan}
B=268435456
N=$((1 << (LOG - 28)))
for code in 11286 23643 28724; do
  i=0
  while [ $i -lt $N ]; do
    lo=$((i * B)); hi=$((lo + B)); [ $lo -eq 0 ] && lo=1
    if ! grep -q "^done code $code mode 0 range \[$lo,$hi)" scan.log 2>/dev/null; then
      $BIN $code 0 $lo $hi 3000 $T flagged.txt 215 240 >> scan.log
      date -u "+at %Y-%m-%dT%H:%M:%SZ" >> scan.log
    fi
    i=$((i + 1))
  done
  if ! grep -q "^done code $code mode 1 " scan.log 2>/dev/null; then
    $BIN $code 1 0 4000000000 3000 $T flagged.txt 215 240 >> scan.log
    date -u "+at %Y-%m-%dT%H:%M:%SZ" >> scan.log
  fi
done
echo "all done" >> scan.log
