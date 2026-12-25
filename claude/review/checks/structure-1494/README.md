# Checks for the structural note on machine 1494

These scripts back [notes/1494-structure.md](../../../../notes/1494-structure.md). Standard library Python and plain C only. Nothing here is a proof in Lean. Timings are from a 4-core cloud container.

| File | What it checks | Time |
|---|---|---|
| `scan.py` | The scan, the tick and the inverse scan on Python integers. `python3 scan.py X [TICKS]` prints an orbit. | |
| `identities.py` | Sections 1 and 2 of the note on finite ranges: the inverse scan as $(1+X)Y + X R(Y)$, the row recurrence, the charge at a cube root of unity, the cycle equation, the one-way automaton, the glider, the growth probabilities 4/7 and 13/21, and the section iteration $g_{t+1} = (a\,g_t)|_0$. Eight checks. | 5 s |
| `ring.c` | Cycle census. `./ring P CAP` runs the ring of P cells from all $2^P$ parity words for at most CAP steps and prints the histogram of death times (= largest width of the cycle). Add a third argument to list the dying words. | P = 24: 21 s, 27: 5 min, 30: 45 min |
| `ringlib.py`, `verify_ring.py` | Rebuild each cycle as an integer from its parity word and check it with the plain tick. | 1 s |
| `under.py` | For each cycle, the shorter cycle whose rows are the tops of its rows. | 5 s |
| `ringcfg.py`, `tree.c` | Backward tree of a ring configuration (used to see that a search for period 48 is out of reach). | |
| `glider_adversary.py` | Longest stretch of the glider's move pattern from a bare top bit when the scan may arrive from below in any state. Expect 45, 44, 47, 46 ticks for the four phases. | 3 s |
| `glider_adversary_narrow.py` | The same for rows of width 1 to 59, where the low end reaches the top column during the stretch. Expect 47. | 65 s |
| `glider_runs.c` | Longest such stretch in real orbits. `./glider_runs 20 400` gives 29. | 25 s |
| `drift.c` | Growth frequency and the tail of future climbs on 64 random inputs of N bits. `./drift 200000 SEED`. | 40 s |
| `order_levels.c` | Longest cycle of the scan on n-bit words, a lower bound for its order. | 35 s for n ≤ 26 |
| `automaton_number.py` | Number of the three-state automaton in the Bondarenko et al. numbering and its least equivalent. Expect 4396 and 2427. | |
| `group_levels.py` | Size of the group of the three states on the first tree levels (2, 8, 128, 8192, more than 3 million) and a test that it is not metabelian, so the states have no model as affine maps of a commutative ring. | 9 s |
| `top_autonomy.py` | Is the shared top of the wide cycles self-sustaining? Replaces the low part of the period-12 row. Expect 32 of 256 survivors for the low 8 bits, all falling back onto the period-12 cycle, and none for longer random low parts. | 6 s |
| `top_history.py` | Note 7.1, the top decides the past. Default: random ancestor chains of 3,000 random rows against the move word read from the top. `all N D`: every row of N bits against all its ancestors of depth D. | 55 s; 1 s; 2 s |
| `history_identity.py` | Note 7.2. `T N [DEPTH]`: for every word of T moves, the exact share of tops that spell it (a sum over tops of at most DEPTH bits), times $2^{T+h}$, against the count on all N-bit inputs. | 8 s for `3 20 44` |
| `fixed_cut.py` | Pairs and triples of scanner states that arrive at a fixed column on consecutive ticks, over all 18-bit inputs. Expect BC and CC missing, 7 of 9 pairs, 15 of 27 triples. | 2 s |
| `spelled_words.py` | `T N [DEPTH]`: the move words of length T spelled by tops, against the words seen in the orbits of all inputs below $2^N$. | 30 s for `6 14 30`; 3 min for `7 15 32` |
| `parity_blocks.py` | Note 7.4: the first 14 dropped bits are a bijection on 14-bit inputs; the blocks of dropped bits along 200 random orbits are pairwise different before the cycle. | 1 s |
| `basin.c` | Note 8, backward census. `./basin P [MAXDEPTH] [list]` lists level by level every configuration of the ring of P cells that ever dies, starting from the dead one, and counts those that are parity words. No cap on the width. Memory is two levels of 8-byte configurations. | P = 21: 55 s; 24: 32 min, 2.5 GB; 27: 4 min; 30: 12 min |
| `families.py` | Reads cycle lists (`ring ... list` or `basin ... list` output), groups the cycles by move word, reports the top bits shared inside each family and whether any cycle is exactly the top of another on every tick. | 5 s |

## Run

~~~sh
python3 -B identities.py
gcc -O3 -march=native -o ring ring.c
for p in 3 6 9 12 15 18 21 24; do ./ring $p 4096; done
./ring 24 4096 list > r24.txt
python3 -B verify_ring.py r24.txt 24      # 28 cycles of period 24, each checked with the plain tick
python3 -B under.py r24.txt               # all 28 sit under 0x2c51ad79ef1bf331b4d6ca2f8b
python3 -B glider_adversary.py
python3 -B glider_adversary_narrow.py
gcc -O2 -o glider_runs glider_runs.c && ./glider_runs 20 400
gcc -O3 -march=native -o drift drift.c && ./drift 200000 11
gcc -O2 -o order_levels order_levels.c && ./order_levels 26
python3 -B automaton_number.py
python3 -B group_levels.py
python3 -B top_autonomy.py
python3 -B top_history.py && python3 -B top_history.py all 12 5 && python3 -B top_history.py all 14 4
python3 -B history_identity.py 3 20 44
python3 -B fixed_cut.py
python3 -B spelled_words.py 6 14 30       # 7 15 32 takes 3 minutes
python3 -B parity_blocks.py
gcc -O3 -march=native -o basin basin.c
for p in 3 6 9 12 15 18 21; do ./basin $p 2>&1 | tail -1; done
for p in 12 18 21; do ./ring $p 4096 list > r$p.txt; done
python3 -B families.py r12.txt r18.txt r21.txt r24.txt
~~~

## Expected census output

    p=12 ... death-time histogram: 1:1 6:3 7:3 43:12 61:24 91:12 106:12 109:12 114:12 128:12 129:12 131:24 132:12 138:12 141:12
    p=18 ... death-time histogram: 1:1 6:3 7:3 14:18 41:18
    p=21 ... death-time histogram: 1:1 6:3 7:3 45:21 71:21 84:21 110:21 111:21 153:21 165:21 179:21 198:21
    p=24 dying parity words 847 ... max death time 354 at word 110101111110011011010000
    p=27 and p=30: only 1:1 6:3 7:3

A count of 12 at death time 43 is one cycle of period 12 (twelve rotations of its parity word). "capped" counts the words whose ring neither died nor returned to an earlier state within CAP steps; they are not cycles of width below CAP.

## Expected output of the second-pass checks

    checked 415029 ancestor moves on 3000 random rows; longest history read from a top: 132
    rows of 12 bits, depth 5: 2048 rows, top decides 1682, wrong 0; ancestors disagree on 224 rows, all among the 366 undecided
    rows of 14 bits, depth 4: 8192 rows, top decides 7893, wrong 0; ancestors disagree on 184 rows, all among the 299 undecided
    sum of the predicted forward probabilities: 1   largest gap to the count: 2.9e-06
    pairs that never occur: ['BC', 'CC']
    T = 6: words spelled by tops 43 of 64 ... seen but not spelled: []
    T = 7: words spelled by tops 72 of 128 ... seen but not spelled: [] ... windows whose last tick lands on the row 0, not spelled: ['GGGSSGS']

Backward census, dying configurations / deepest level / parity words:

    P=3: 61 / 12 / 7      P=6: 213 / 12 / 7        P=9: 1,087 / 12 / 7        P=12: 869,153 / 158 / 175     P=15: 127,976 / 23 / 7
    P=18: 8,576,907 / 67 / 43      P=21: 306,014,868 / 208 / 196      P=24: 10,193,612,673 / 437 / 847
    P=27: 340,004,446 / 36 / 7     P=30: 2,458,778,018 / 32 / 7

The parity-word counts are 1 (the fixed point) plus 3 per cycle of period 3, 12 per cycle of period 12 and so on, for each period dividing P. They agree with the forward census above.

## Limits

- The forward census (`ring.c`) finds cycles of width below CAP only. I used 4096. The widest cycle found has 354 bits. The backward census (`basin.c`) has no such limit and gives the same lists for every period up to 30, so those lists are complete.
- `top_history.py` and `history_identity.py` test the lemma and the identity of Section 7 on finite ranges. The lemma has a short proof in the note; the scripts are a check on the proof, not a replacement.
- "Spelled" in `spelled_words.py` means spelled by a top of at most DEPTH bits. A word that only longer tops spell would be missed; none shows up in the orbits.
- The 47-tick bound comes from an exhaustive search over an over-approximation (any state may arrive from below). It is a computation, not a hand proof. The two scripts share the scan code.
- The growth frequency and the climb tail are measurements.
