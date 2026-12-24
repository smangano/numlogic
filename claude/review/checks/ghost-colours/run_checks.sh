#!/bin/bash
# Re-runs the quick checks quoted in the board entry of 2026-12-24 (ghost colours).  Run from this directory.
# Needs: g++, python3 with python-sat and scipy.  About 10 minutes on four cores.
set -u
g++ -O2 -o ghost ghost.cpp; g++ -O2 -o hill hill.cpp; g++ -O2 -o hill2 hill2.cpp
[ -f fam.txt ] || gunzip -k fam.txt.gz; [ -f sparse.txt ] || gunzip -k sparse.txt.gz
python3 seeds.py ex 14 > ex14.txt
HAND="2 001100000100 2111 00"; HAND_RULE="2 001100000100 2111"; V1="2 001100000000 2111 00"; S="2 110111010101 2121 00"
echo "== 0. first idea: width + zeros with a solver-found correction and hop (all tapes to 8 cells as samples); states 7 to 9 are in first_idea_sweep_*.log"
for n in 1 2 3 4 5 6; do python3 vgd_sat.py A 8 $n --E 8 --k 3 --check 16 | tail -1; done
for n in 4 5 6; do python3 vgd_sat.py A 8 $n --E 8 --k 3 --top --check 16 | tail -1; done
echo "== 1. counts on seeds: hand rule (ever held a one), one-tick memory, solver rule S"
for st in A C; do for f in ex14.txt fam.txt sparse.txt; do
  echo "[$st hand $f] $(./ghost $st $HAND < $f | sed 's/ at [^;]*//g')"
  echo "[$st one-tick $f] $(./ghost $st $V1 < $f | sed 's/ at [^;]*//g')"
  echo "[$st rule S $f] $(./ghost $st $S < $f | sed 's/ at [^;]*//g')"
done; done
echo "== 1b. seeds found by hill-climbing (kept in hA80.txt, hC80.txt) and a short hill-climb"
echo "[A hand hA80] $(./ghost A $HAND < hA80.txt | sed 's/ at [^;]*//g')"; echo "[C hand hC80] $(./ghost C $HAND < hC80.txt | sed 's/ at [^;]*//g')"
./hill A $HAND_RULE 30 6 4000 7 0 | cut -c1-70; ./hill C $HAND_RULE 30 6 4000 7 0 | cut -c1-70
./hill A 2 110111010101 2121 30 4 3000 7 0 | cut -c1-70; ./hill C 2 110111010101 2121 30 4 3000 7 0 | cut -c1-70
echo "== 2. SAT rule search: least swing R on the sample orbits"
for st in A C; do f=sample$st.txt
  for R in 5 4; do timeout 600 python3 rule_sat.py $st 2 $R $f 8 | grep -E "^start|SAT|^rule"; done
done
timeout 900 python3 rule_sat.py A 3 4 sampleA.txt 8 | grep -E "^start|SAT|^rule"
echo "== 3. window languages: closed under both machines for m = 4..8, not for m = 3"
python3 factors.py A 14 20 8; python3 factors.py C 14 20 8
for m in 3 4 5 6 7 8; do for st in A C; do python3 closure.py $st $m | tail -1; done; done
for st in A C; do python3 closure_bruteforce.py $st 4 13; python3 closure_bruteforce.py $st 8 13; done
echo "== 4. the return law (L): passes on seeds to width 13, fails on the hill-climb seeds"
python3 khop_round.py A hand 3 19 ex13; python3 khop_round.py C hand 2 15 ex13
python3 khop_round.py A hand 3 19 hA80.txt; python3 khop_round.py C hand 2 15 hC80.txt
echo "== 5. exact LP for weighted-window counts (all tapes of the language at once)"
for spec in "A 1 000000 4 1 1" "A 1 000000 6 1 1" "A 1 000000 5 4 1" "C 1 000000 5 4 1" \
            "A 2 001100000100 4 4 0 all" "A 2 001100000100 4 4 0 inv4" "A 2 001100000100 5 4 0 inv5" "A 2 001100000100 6 4 0 inv6" \
            "A 2 001100000100 6 1 1 inv6" "A 2 001100000100 4 4 1 inv4" "A 2 001100000100 6 8 0 inv6" \
            "C 2 001100000100 6 4 0 inv6" "C 2 001100000100 6 1 1 inv6" "C 2 001100000100 4 4 1 inv4"; do
  timeout 900 python3 wlp.py $spec | tail -1
done
echo "== 6. the obstruction: 18 real steps whose net effect is 8 cells of the pattern 1111111: and nothing else"
python3 window_dual.py A 6 4 6 coreA6.txt 8 | sed -n '/net width/,/lower-bound/p'
echo "== 7. max-plus width potential by SAT (controls first)"
for spec in "A 1 1 1 --table shift" "C 1 2 2 --table grow2" "A 1 3 2 --table grow2" "A 1 4 2 --table 13814" \
            "A 1 3 2" "A 1 4 2" "C 1 4 2" "A 2 2 2 free" "A 2 3 1 free" "C 2 2 2 free" "C 2 3 1 free"; do
  timeout 900 python3 arctic_bound.py $spec | head -1
done
echo "== 8. processed tapes: level tables and residual classes"
python3 deficit.py A | sed -n '1,6p;/^one marked/,$p'
timeout 900 python3 resid_K.py A 8 14 8 | tail -4
timeout 900 python3 resid_K.py C 8 14 8 | tail -2
timeout 900 python3 resid_K_top.py A 8 13 8 | tail -3
timeout 900 python3 deficit_K.py A 8 26 | tail -6
timeout 900 python3 deficit_K.py C 8 26 | tail -3
echo "== 9. the same checks with the clock counting in units of four cells"
for spec in "A 1 4 1 --table shift --unit 4" "C 1 4 1 --table grow2 --unit 4" "A 1 4 1 --table grow2 --unit 4" "A 1 5 1 --unit 4" "A 1 4 2 --unit 4" "C 1 5 1 --unit 4"; do
  timeout 900 python3 arctic_bound.py $spec | head -1
done
