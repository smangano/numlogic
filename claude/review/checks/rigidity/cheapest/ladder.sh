#!/bin/sh
# One rung of the ladder at depth K. Run from the repository root:  sh claude/review/checks/rigidity/cheapest/ladder.sh K GAP BOUND [python]
# Builds the depth-K filter with Codex's symbolic_lifts.image (minutes to hours for K >= 16), lists every first-arrival word with record gaps <= GAP
# whose clique is below BOUND, and colours each. On a Mac without bits/stdc++.h pass CXXFLAGS="-std=c++17 -I<dir with a stand-in header>".
set -e
K=$1; GAP=$2; BOUND=$3; PY=${4:-python3}; D=claude/review/checks/rigidity/cheapest; W=${WORK:-/tmp/ladder}; mkdir -p $W
${CXX:-c++} -O3 ${CXXFLAGS:--march=native} -o $W/cheapest_all $D/cheapest_all.cpp
[ -s $W/filter_$K.txt ] || (cd experiments/rigidity1494 && $PY -B -c "
from symbolic_lifts import image
t,d=image($K); open('$W/filter_$K.txt','w').write('%d %d\n'%(len(t),d)+'\n'.join(' '.join(map(str,r)) for r in t)+'\n'); print('filter states',len(t))")
(cd $W && ALLW=1 ./cheapest_all filter_$K.txt $K $GAP $((1+GAP*K)) 86400 $BOUND > all_${K}_$GAP.txt; tail -1 all_${K}_$GAP.txt | cut -c1-120
 grep -q "search complete" all_${K}_$GAP.txt || { echo "SEARCH NOT COMPLETE: the list below the bound is not exhaustive, stopping"; exit 1; }
 words=$(grep '^W' all_${K}_$GAP.txt | cut -d' ' -f2 | tr '\n' ' '); [ -z "$words" ] && { echo "no word below the bound"; exit 0; }
 C0=$((BOUND-2)) $PY $OLDPWD/$D/chrom_word.py $K $words)
