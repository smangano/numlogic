#!/bin/bash
# Scan all seeds n = 3 mod 4 below 2^(34+log2(NCHUNKS)) in chunks of 2^34, PAR at a time.
# Finished chunks are skipped, so the script can be restarted or extended.
cd "$(dirname "$0")" || exit 1
NCHUNKS=${1:-65536}
PAR=${2:-120}
mkdir -p out
echo "START $(date -u +%FT%TZ) chunks=$NCHUNKS par=$PAR" >> progress.txt
seq 0 $((NCHUNKS - 1)) | xargs -P "$PAR" -I{} sh -c '[ -f out/chunk-{}.txt ] || ./reentry58 {} 1 out 34'
echo "END $(date -u +%FT%TZ)" >> progress.txt
