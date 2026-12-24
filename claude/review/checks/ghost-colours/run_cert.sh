#!/bin/bash
# Priced automata for 13815 and 40374 (board entry of 2026-12-24): finds them again and checks the committed files.
# Run from this directory.  Needs python3 with scipy; fac_A.json and fac_C.json are committed (run_checks.sh rebuilds them).
# usage: ./run_cert.sh [section numbers]     no argument runs sections 1 to 10, about 25 minutes.
set -u
SECTIONS="${*:-1 2 3 4 5 6 7 8 9 10}"
want() { case " $SECTIONS " in *" $1 "*) return 0;; *) return 1;; esac; }
echo "== run_cert.sh, sections $SECTIONS, started $(date -u '+%Y-%m-%d %H:%M UTC')"
[ -f fam.txt ] || gunzip -k fam.txt.gz; [ -f sparse.txt ] || gunzip -k sparse.txt.gz
T=$(mktemp -d)
if want 1; then
echo "== 1. controls: the exact test finds counts for three machines that already have proofs, and none without a reader"
for spec in "23649 1 all - -" "23649 1 all lay1 -" "14252 2 all - -" "14252 2 all lay1 -" "14252 2 all - ones2" "9450 2 all - -" "9450 2 all ones2 -" "9450 2 all - ones2"; do
  python3 dlp.py $spec | tail -1; done
fi
if want 2; then
echo "== 2. the pair on ALL tapes: where a count appears"
for spec in "C 6 all - -" "C 6 all lay1 -" "C 6 all run4 -" "C 5 all run4+lay1 -" "C 6 all run4+lay1 -" "C 5 all clock4+lay1 -" "C 6 all clock4+lay1 -" \
            "C 4 all lay3 -" "C 5 all lay3 -" "C 4 all clock4+lay2 -" "C 5 all clock4+lay2 -" "C 3 all run4+lay3 -" \
            "A 6 all - -" "A 8 all lay1 -" "A 7 all clock4+lay1 -" "A 6 all run4+lay2 -" "A 5 all clock4+lay2 -" "A 6 all clock4+lay2 -" \
            "A 6 all lay3 -" "A 4 all lay4 -" "A 5 all lay4 -" "A 3 all lay4 -" "A 3 all run4+lay3 -" "A 3 all run4+lay4 -" "A 5 all clock4+run4+lay2 -"; do
  timeout 900 python3 dlp.py $spec | tail -1; done
fi
if want 3; then
echo "== 3. the committed certificates, checked by cert_check.py (integers only, shares no code with dlp.py)"
python3 cert_check.py cert_13815.json 16 || exit 1
python3 cert_check.py cert_40374.json 16 || exit 1
fi
if want 4; then
echo "== 4. the same certificates as priced automata, checked by claude/automata/check_wdfa.py (another thread's checker)"
python3 to_wdfa.py cert_13815.json $T/w13815.json --check; cmp -s $T/w13815.json wdfa_13815.json && echo "wdfa_13815.json is this automaton"
python3 to_wdfa.py cert_40374.json $T/w40374.json --check; cmp -s $T/w40374.json wdfa_40374.json && echo "wdfa_40374.json is this automaton"
fi
if want 5; then
echo "== 5. the same pipeline from scratch: LP, rounding to integers, checker"
python3 dlp_cert.py A 3 all run4+lay4 $T/a.json && python3 cert_check.py $T/a.json 14 | tail -1
python3 dlp_cert.py C 6 all run4+lay1 $T/c.json && python3 cert_check.py $T/c.json 14 | tail -1
cmp -s $T/a.json cert_13815.json && echo "regenerated 13815 certificate is identical to the committed file" || echo "regenerated 13815 certificate differs from the committed file (both were checked above)"
cmp -s $T/c.json cert_40374.json && echo "regenerated 40374 certificate is identical to the committed file" || echo "regenerated 40374 certificate differs from the committed file (both were checked above)"
python3 dlp_cert.py A 6 all clock4+lay2 $T/a2.json && python3 cert_check.py $T/a2.json 14 | tail -1
python3 dlp_cert.py C 6 all clock4+lay1 $T/c2.json && python3 cert_check.py $T/c2.json 14 | tail -1
fi
if want 6; then
echo "== 6. long real orbits from the seed on (seeds up to 200 cells, and the two seeds that broke the return law)"
python3 cert_orbits.py cert_13815.json hA80.txt; python3 cert_orbits.py cert_13815.json sparse.txt 10; python3 cert_orbits.py cert_13815.json fam.txt 40
python3 cert_orbits.py cert_40374.json hC80.txt; python3 cert_orbits.py cert_40374.json sparse.txt 10; python3 cert_orbits.py cert_40374.json fam.txt 40
fi
if want 7; then
echo "== 7. damaged certificates: verdicts of cert_check.py (a weight with slack can move by one and stay valid)"
python3 cert_mutate.py cert_40374.json 30 > $T/m1 & python3 cert_mutate.py cert_13815.json 30 > $T/m2 &
python3 cert_mutate.py cert_40374_K4.json 20 > $T/m3 & python3 cert_mutate.py cert_13815_K4.json 20 > $T/m4 &
wait; cat $T/m1 $T/m2 $T/m3 $T/m4
fi
if want 8; then
echo "== 8. the route through the invariant: on K4 (tapes without seed zeros whose 4-cell windows occur in reachable tapes) smaller counts exist"
for spec in "A 6 k4 clock4+lay1 -" "A 4 k4 clock4+lay2 -" "A 5 k4 clock4+lay2 -" "A 4 k4 clock4+lay3 -" "C 5 k4 clock4+lay1 -" "C 6 k4 clock4+lay1 -" "C 4 k4 clock4+lay2 -" "C 4 k4 run4+lay2 -" "C 5 k4 lay3 -"; do
  timeout 600 python3 dlp.py $spec | tail -1; done
python3 cert_check.py cert_13815_K4.json 20 || exit 1
python3 cert_check.py cert_40374_K4.json 20 || exit 1
python3 cert_orbits.py cert_13815_K4.json sparse.txt 10; python3 cert_orbits.py cert_40374_K4.json sparse.txt 10
fi
if want 9; then
echo "== 9. Gray-code readers on the pair (running parity of the ones below or above a cell), alone and with scanner copies"
for st in A C; do for spec in "6 all ones2 -" "6 all - ones2" "5 all ones2+lay1 -" "5 all lay1 ones2" "5 k4 ones2 -" "5 k4 - ones2"; do
  timeout 600 python3 dlp.py $st $spec | tail -1; done; done
echo "-- parity in place of the run counter, at the sizes of section 2 (compare the run4 and clock4 lines there)"
for spec in "C 6 all ones2+lay1 -" "C 6 all lay1 ones2" "C 6 all ones4+lay1 -" "C 3 all ones2+lay3 -" "A 6 all ones2+lay2 -" "A 3 all ones2+lay4 -" "A 5 all ones2+lay4 -"; do
  timeout 900 python3 dlp.py $spec | tail -1; done
fi
if want 10; then
echo "== 10. brute force on the two priced automata from the JSON files alone (numpy, no product graph): every x below 2^28"
python3 brute_wdfa.py wdfa_40374.json 28 > $T/b1 & python3 brute_wdfa.py wdfa_13815.json 28 > $T/b2 &
wait; cat $T/b1 $T/b2
fi
