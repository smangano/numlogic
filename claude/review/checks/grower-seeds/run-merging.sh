#!/bin/sh
# 1611 and 20358: every seed below 2^LOG in one invocation per machine (the key
# table lives for one invocation).  Not resumable inside a machine; a finished
# machine is skipped.  Memory: 8 bytes x 2^TABLOG (default 26 = 512 MB).
# Usage: ./run-merging.sh THREADS [LOG=36] [TABLOG=26] [BIN=./seedscan]
T=${1:?threads}; LOG=${2:-36}; TL=${3:-26}; BIN=${4:-./seedscan}
HI=$((1 << LOG))
for code in 1611 20358; do
  if ! grep -q "^done code $code mode 2 range \[1,$HI)" scan-merging.log 2>/dev/null; then
    $BIN $code 2 1 $HI 3000 $T flagged-merging.txt 190 225 64 $TL >> scan-merging.log
    date -u "+at %Y-%m-%dT%H:%M:%SZ" >> scan-merging.log
  fi
done
echo "all done" >> scan-merging.log
