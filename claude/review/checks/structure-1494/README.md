# Checks for the structural note on machine 1494

These scripts back [notes/1494-structure.md](../../../../notes/1494-structure.md) and, for the third pass, [notes/1494-speed.md](../../../../notes/1494-speed.md). Standard library Python and plain C only, except the SAT scripts of the third pass, which need `pip install python-sat` (PySAT, with the solvers CaDiCaL 1.5.3 and Glucose 4 that it ships). Nothing here is a proof in Lean. Timings are from a 4-core cloud container.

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
| `satclimb.py` | Third pass. Exact questions about the first ticks, as SAT formulas. `word WORD WIDTH [free]`: longest prefix of a move word that some row follows. `rhythm`, `rhythmrange`: the same for the four phases of GGGS. `gain T WIDTH [free]`: largest gain after exactly T ticks, with a witness. `atleast T WIDTH GAIN [free]`: one question, two solvers. Default model: every input of exactly WIDTH bits. `free`: the top WIDTH bits of any wider row, with any scanner state arriving below them at every tick. `selftest` compares both models with plain enumeration. | selftest 40 s |
| `oneslip.sh` | The ten one-slip words $C_h$ in both models (note Section 4). | 5 min |
| `cegar.py` | Upper bound on the long-run speed by forbidden gap patterns: fastest cycle among the gap sequences that avoid every refuted word, refute that cycle, repeat. Appends each refuted word to a log. Stops when the fastest cycle is followed for the test length: after 91 words, at 1/6. | 20 min |
| `cegar_check.py`, `cegar-1494.log` | Independent check of the log: every word unsatisfiable again with another solver, automaton rebuilt naively, ceiling certified by a potential on every edge with exact fractions. | 1 to 2 min |
| `topsum.c`, `topsum_report.py` | Exact probabilities of all move patterns of T ticks for a wide random row, by enumeration of tops (note 7.2). The report prints how strongly the past changes the chance of a future pattern, the share of rows never below their starting width, and exponential moments. | 30 s for T = 8 |
| `topgame.py` | Side experiment on the five growers (1611, 11286, 20358, 23643, 28724): keep the top K bits, let the scan arrive in any state and let any bits come into view from below; least change of width over many ticks. The game holds two of them to 6 bits of growth and makes the other three shrink, so the top alone cannot show growth. `test` checks the game against real orbits. | seconds to 1 min |
| `qwidth.py`, `qwidth-1494.log` | Fourth pass ([notes/1494-budget.md](../../../../notes/1494-budget.md)). Longest stay on a periodic move word for every exact width in a range, by galloping and bisection on the exact model of `satclimb.py`. `check LOG LO HI` re-proves each upper bound of a log with Glucose 4. `replay LOG` replays every witness with a plain tick. The log holds the word $Q$ for widths 1 to 56. | widths 1 to 44: 2 min; 45 to 56: 20 min; check 31 to 56: 7 min |
| `qclass.c` | `./qclass N`: over all N-bit inputs, the longest stay on $Q$, and at every 18th tick the inputs still on $Q$ and the distinct rows they have become. | 24 bits: 2 s; 28: 45 s; 30: 3 min |
| `distinct.c` | `./distinct N TMAX`: the number of distinct rows $F^T(x)$ over all N-bit inputs $x$, for $T = 0, \ldots,$ TMAX. | 24 bits: 5 s; 28 bits: a few minutes, 2 GB |
| `qcost.py` | Chance that an infinitely wide random row follows a periodic word, by multilevel splitting on the exact chain of the top. `test` compares the chain with the exact values 4/7, 13/21 and the 8-tick figure of `topsum.c`. | 20,000 particles, 12 periods: 13 s; 400,000: 6 min |
| `chainclimb.c` | `./chainclimb SAMPLES BURN H SEED`: largest climb of the same chain during H ticks after BURN ticks, and the share of growth ticks (long-run value 0.6158). | 1.5 million samples: 26 min |
| `usedrows.c` | `./usedrows N SAMPLES H SEED`: largest climb during H ticks of $F^N(x)$ for random N-bit $x$ (all bits used), and of a fresh random row of the same width. | 1.5 million samples of 96 bits: 11 min |
| `sisters.py` | Tables 14031 and 18015 are 1494 with the scan started in state B and C (by renaming states), and a random test of the ceiling $w_t \le \max(w_0,143)+11+t/6$ on all three. | 15 s |
| `dual.py` | Column words: `X NCOLS [STEP]` simulates input X (hex) in fixed columns and checks the rule $\sigma_{c+1} = \Phi(\sigma_c)$ on every column that starts empty. | 1 s |
| `plainscan.py` | `T HMAX`: speed of the top under the plain scan (nothing dropped) for every odd start up to HMAX. | 45 s for 2048 255 |
| `hankel.py` | Singular values of the table of all T-move words of `topsum.c`, cut as past by future: a test for a finite-state description of the move sequence. | 80 s with `topsum 8 44` |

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

## Third pass: SAT checks

~~~sh
pip install python-sat
python3 -B satclimb.py selftest
python3 -B satclimb.py rhythm 8 16 free && python3 -B satclimb.py rhythm 40 48
python3 -B satclimb.py rhythmrange 1 50                # 9 min
sh oneslip.sh
python3 -B satclimb.py gain 60 8 free
python3 -B satclimb.py atleast 120 8 25 free           # the cap 1/5: both solvers must say IMPOSSIBLE, 4 min
python3 -B satclimb.py atleast 80 8 18 free && python3 -B satclimb.py atleast 80 100 17
python3 -B cegar_check.py cegar-1494.log
python3 -B satclimb.py word $(python3 -c "print('SGGSGGSGGGSGGGSGGG'*8)") 48
gcc -O3 -o topsum topsum.c && ./topsum 8 40 t8.bin && python3 -B topsum_report.py 8 40 t8.bin
python3 -B cegar.py cegar-1494.log 150                 # reruns the last round from the log: Q survives 150 ticks, 80 s
rm -f new.log && python3 -B cegar.py new.log 150      # the whole search from nothing, 91 rounds, 20 min
python3 -B topgame.py test && python3 -B topgame.py 1611 16 1024   # side experiment on the growers, 1 min
~~~

Expected:

    exact model against all inputs of widths 1 to 12, every word and every largest gain up to 7 ticks: pass
    free model against a plain enumeration (1 to 5 kept bits, gains to 10 ticks, words to 8): pass
    free model with one kept bit on the rhythm, phases GGSG GSGG GGGS: 45 44 46 (expected 45 44 46) pass
    free width 8: rhythm followed for 41 40 39 38 ticks from phases GGSG GSGG SGGG GGGS
    exact width 40: rhythm followed for 41 40 39 38 ticks from phases GGSG GSGG SGGG GGGS
    exact widths 1 to 30: longest runs 43 42 41 40 at widths 21 22 23 21 (phases GGSG GSGG SGGG GGGS)
    exact widths 31 to 50: longest runs 41 40 39 38
    C_1 .. C_10, both models: 17 36 36 41 49 33 37 41 45 42 ticks
    free width 8, 60 ticks: largest gain 15
    free width 8, 120 ticks, gain at least 25: cadical153 IMPOSSIBLE, glucose4 IMPOSSIBLE
    free width 8, 80 ticks, gain at least 18: IMPOSSIBLE twice;  exact width 100, 80 ticks, gain at least 17: possible twice
    exact width 48: followed for 125 of 144 ticks (gain 20), by x = 0xfb8efda90c9c
    91 refuted words: all unsatisfiable again (Glucose 4); longest 134 ticks; they apply to every row of at least 143 bits
    154 forbidden gap patterns, 515 states, 1253 edges
    ceiling 1/6 = 0.16667 bits per tick: certified by a potential on every edge (the potential varies by 4.3 bits)
    attained by the gap cycle 32233 (18 ticks, gain 3), which this list does not exclude
    T=8 D=40: undecided share of tops 1.791e-05; forward mass found 0.998768751 ... t= 8: share never below start so far 0.193552
    round 0: 91 refuted words, 515 states; fastest cycle 1/6 = 0.16667, gaps 33322 ... the cycle is followed for 150 ticks: candidate ceiling 1/6
    code 1611: 4000 random rows of 60 to 90 bits, 12 ticks: real change >= game value in every case (smallest margin 0)   (six such lines)
    code 1611 K 16 after 1024 ticks: least change of width over tops: min 0, max 6, tops with change >= 1: 31049 of 32768

## Fourth pass: how long n bits pay

```
python3 -B qwidth.py SGGSGGSGGGSGGGSGGG 1 44 > low.log        # 2 min; widths 45 to 56 take 20 min more
python3 -B qwidth.py check qwidth-1494.log 31 56              # 7 min
python3 -B qwidth.py replay qwidth-1494.log                   # 1 s, no solver
gcc -O3 -o qclass qclass.c && ./qclass 26                     # 9 s
gcc -O3 -o distinct distinct.c && ./distinct 24 48            # 5 s
python3 -B qcost.py test && python3 -B qcost.py SGGSGGSGGGSGGGSGGG 12 20000 7      # 13 s
gcc -O3 -o chainclimb chainclimb.c && ./chainclimb 1500000 60 300 1                # 26 min
gcc -O3 -o usedrows usedrows.c && ./usedrows 96 1500000 1500 1                     # 11 min
python3 -B sisters.py                                         # 15 s
python3 -B dual.py fb8efda90c9c 400 50 | head -1 && python3 -B plainscan.py 2048 255
gcc -O3 -o topsum topsum.c && ./topsum 8 44 t8.bin && python3 -B hankel.py 8 44 t8.bin
```

Expected:

    width 56: followed for 145 ticks, gain 22, witness 0xcc431e79725be3          (last line of qwidth-1494.log)
    width 56: 146 ticks: unsatisfiable again                                     (every line of the check ends so)
    55 witnesses follow the word for exactly the logged number of ticks / largest peak gain relative to the width: 22/50 = 0.44 (width 50, 137 ticks) / largest stay relative to the width: 137/50 = 2.74 / width 56: 145 ticks, peak gain 24, gain at the end 22
    n=26: longest stay 47 ticks (input 0x2d1098c) / after 18 ticks: 192488 inputs still on Q, 65 distinct rows / after 36 ticks: 2592 inputs still on Q, 1 distinct rows
    n=24: 8388608 4194304 2097167 1048712 525062 264789 137290 75997 46147 30489 21399 15725 12000 9473 7680 6372 5389 4662 4065 ... 2253 (tick 24) ... 772 (tick 48)
    P(G at tick 1) = 0.5712 (exact 4/7 = 0.5714);  P(G at tick 2) = 0.6209 (exact 13/21 = 0.6190);  never below start in 8 ticks: 0.1959 (exact 0.1936)
    period 1: cost 7.430 bits ... period 5: cost 1.998 bits; total 19.88 bits ... period 10: cost 1.727 bits; total 31.52 bits
    table 14031 is table 1494 with states renamed (2, 0, 1): its scan starts in state B of 1494
    table 18015 is table 1494 with states renamed (1, 2, 0): its scan starts in state C of 1494
    table 14031: 300 random rows of 143 to 220 bits, 400 ticks: largest w_t - (max(w_0,143) + 11 + t/6) = -7.00
    dual rule mismatches on zero columns: 0
    H=0x6b: top gain per tick 0.8882 ... slowest: H=0x9b: top gain per tick 0.8062
    past 4 future 4: singular values 1.26e-01 7.81e-02 6.86e-02 3.78e-02 1.43e-02 1.08e-02 7.91e-03 6.73e-03 4.69e-03 2.96e-03 2.32e-03 1.25e-03 4.52e-04 2.49e-05 ...

The outputs of `chainclimb` and `usedrows` are tables of counts; the note quotes them in Section 4.

## Fifth pass: column words

Note: [notes/1494-columns.md](../../../../notes/1494-columns.md).

```
python3 -B colrule.py 22                                      # under 1 s
python3 -B colbulk.py 24 hankel                               # 3 s, 0.3 GB
python3 -B colstrips.py orbit                                 # 1 s
python3 -B colstrips.py prefixes 30                           # 5 s
gcc -O2 -o wordfate wordfate.c && ./wordfate rule 1 24        # 9 s   (rule 25 30: 15 min more; all 1 16: 1 min)
gcc -O2 -o pow2 pow2.c && ./pow2 0 700 | awk '{print $8, $9}' | sort | uniq -c    # 2 s
python3 -B scan_vs_tick.py                                    # 3 s
gcc -O2 -o qstay qstay.c && ./qstay 2 36                      # 10 s  (37 42: 2.5 min more; 43 46: 20 min of one core); log in qstay-rule.log
python3 -B qwidth.py check qwidth-1494.log 57 59              # 13 min (Glucose 4)
```

Expected:

- `colrule.py 22`: `17007 words (5158 at column 22), rule violations 0, pairing-form mismatches 0`; `kappa grows by 1 mod 3 per column above the input: ... exceptions 0`; allowed words `[3, 7, 15, 29, 55, 103, 191, 353, 651, 1199, 2207, 4061]`; `growth at length 40: 1.83929`.
- `colbulk.py 24 hankel`: last table row `24   332530   16.6748   0.5565     9.269`; `h = 0.4866 bits per tick`; `gap rule on the 332530 words of 24 ticks: 0 violations`; ranks 14, 24, 44, 77, 87 for the five tables.
- `colstrips.py orbit`: seven lines ending in `= Q` (columns 56 to 202), then a line whose last wait is 5; `mismatches 0`.
- `colstrips.py prefixes 30`: 12, 356, 1604, 37236 prefixes at lengths 12, 18, 24, 30.
- `wordfate rule 1 24`: `capped 0` on every line; periods 3 and 18 only; at 24 letters `words 2779074 dead 818408 cycling 1960666 ... peak 40 (+16)`. At 30 letters: `words 107596160 dead 30920865 cycling 76675295 capped 0 peak 48 (+18)`, periods `3:60043307 18:16631988`. `wordfate all 16 16`: `words 28697814 dead 7157492 cycling 21540322 capped 0 peak 28 (+12)`.
- `pow2 0 700`: `196 dies`, `87 period 18`, `418 period 3`. For 0 to 2000: 551, 243, 1207, no line with `NOT RESOLVED`.
- `scan_vs_tick.py`: `comparisons 215527  tick top above plain-scan top: 82987  largest lead 36 ('0xec83f2d4', 95, 128, 92)`.
- `qstay 2 36`: last entry `W 36  survivors    878008  longest stay   91 ticks (2.53 W)` with counts `37:878008 55:90856 73:25864 91:13196`. Longest stays for W = 6 to 46 (`qstay-rule.log`): 9 9 11 21 21 19 21 24 29 22 22 22 35 37 39 39 37 37 37 53 47 55 55 55 71 65 65 55 89 71 91 91 83 73 89 91 109 89 125 143 127. They are never below the exact L(n) of `qwidth-1494.log`, equal it at 18 widths, and reach 3.18 W at 45 letters. The second line of each log entry counts the words that stay at least 1, 19, 37, ... ticks. Over the 70 periods that start after the word is eaten (W = 12 to 46) the largest share kept is 1.000 for one period (W = 37, 1808 words), 0.192 for two consecutive periods (W = 46) and 0.023 for three.
- `qwidth.py check ... 57 59`: `width 57: 128 ticks: unsatisfiable again`, `width 58: 144 ticks`, `width 59: 146 ticks`. `qwidth.py replay qwidth-1494.log` now reports 58 witnesses.

## Sixth pass: search by cases

Note: [notes/1494-columns.md](../../../../notes/1494-columns.md), Section 11.

```
python3 -B preimage.py 13                                     # under 1 s  (also 8, 11)
python3 -B deepimage.py 16 10                                 # under 1 s
gcc -O2 -Wall -o qmerge qmerge.c && ./qmerge 46 6 word detail > /tmp/q46.log    # 0.1 s
python3 -B qmerge_check.py /tmp/q46.log                       # under 1 s
./qmerge 76 6 word detail > qmerge-1494.log                   # 6.5 min, 5 GB (the committed log)
python3 -B qmerge_check.py qmerge-1494.log                    # under 1 s
python3 -B qcum.py qmerge-1494.log                            # under 1 s
python3 -B qword.py CACAAAACBACACBAAAAAABBBBACBBBACBBAAABBBAAAACBBACBBBACACAAABBBBBA   # replay one word
python3 -B qtops.py 0 32                                      # 7 s
./qmerge 64 30 word detail rows > /tmp/rows64.log             # 9 s
python3 -B qrows.py /tmp/rows64.log 36 qrows-two-periods.txt  # 35 s (the committed row file)
python3 -B qlayers.py qrows-two-periods.txt 60 54            # 7 s  (100 90: 1 s)
```

Expected:

- `preimage.py 13`: `length 13: 7471 rule words, 3613 classes (image, final bit), mismatches 0, class sizes [(1, 1573), (2, 1398), (4, 532), (8, 102), (16, 7)], skipped 1`. For 8 and 11: 221 and 1184 classes, no mismatch.
- `deepimage.py 16 10`: `k 0 ... beginnings of length {4: 14, 6: 48, 8: 162, 10: 548, 12: 1854}`, `k 5 ... {4: 11, 6: 32, 8: 85, 10: 219, 12: 555}`.
- `qmerge_check.py` on the 76-letter log: `compared with the enumeration: 41, disagreements: []`, `champion words replayed without merging: 71, mismatches: []`, `real rows behind the champions ...: 67, mismatches: []`, `widths where such a row beats the exact maximum of the solver (must be none): []`, `longest stay of a real row found this way: 173 ticks, width 76, peak gain 28, input 0xe97afd4786190787881`, `largest stay per letter: 245/64 = 3.83`, `cases and words at the whole periods against the review thread's enumeration (37 to 46 letters): compared 10, disagreements: []`, `two longest stays against the review thread's distributions (12 to 45 letters): compared 34, disagreements: []`, `lengths where the longest stay is at least 37 ticks above the next one ...: [(47, 109, 155), (64, 197, 245)]`. On the 46-letter log the same first lines with 41 words, and no length in the last list.
- `qcum.py`: first line `c = 2.045 bits per period, rho = 0.242:  W >= 6: -3.87 (W = 9, j = 1);  W >= 24: -7.55 (W = 27, j = 3); ...`, then `entries 278; entries with S_W(j) > 1.8393^W * 0.242^j (exact integers): []`, `first rate, largest value over j for each W >= 24: from -11.307 (W = 37) to -7.546 (W = 27)`, last line `... 7.74 W`. (Corrected on 26 December: the first version started j one period early when 18 divides W.)
- `qword.py` on the 64-letter word: `stay 245 ticks`.
- `qtops.py 0 32`: last depth `32:32246(12)`, then `tops of 32 bits that decide 12 moves: 14; their common beginning: '1110100101' (10 bits)`.

- `qrows.py` on the 30 to 64 letter rows: `rows checked: 336879; lengths 30 to 64`, both lists of disagreements empty, `distinct rows staying at least 36 ticks from a period start: 11034, widths 40 to 97`. The file `qrows-two-periods.txt` has one line per row: width, ticks on Q from the period start, row in hexadecimal. Stays in it: 37 (6,707 rows), 47 (773), 53 (1,375), 55 (1,419), 65 to 91 (722), 101 to 173 (38, the longest three of 76 bits and 173 ticks).

- `qlayers.py ... 60 54`: `760 rows staying at least 60 ticks`, then `16:1 17:1 18:1 19:1 20:1 21:13 22:13 23:13 24:24 25:24 26:24 27:30 28:37 29:39 30:106 35:195 40:297 50:426 60:510` and `word at depth 20: BAAAABBCBBAABACBBB...  (smallest period 18)`. With `100 90`: 38 rows, `20:1 21:14 ... 60:24`, the same word at depth 20.

Log format (`qmerge-1494.log`): one line per length W: number of cases and of words still on Q at tick W; with
`detail`, for every whole period after the word the cases alive, how many left Q and how many merged during that
period, and the words they carry; the longest and the second longest stay; one word with the longest stay. With
`rows`, also one line `ROW W tick words bits` per case at each whole period: the bits are S(x), the scan of the real
row x at that period start before its lowest bit is dropped, so x = Sinv(bits) (`qrows.py` does this and checks it).

## Limits

- The forward census (`ring.c`) finds cycles of width below CAP only. I used 4096. The widest cycle found has 354 bits. The backward census (`basin.c`) has no such limit and gives the same lists for every period up to 30, so those lists are complete.
- `top_history.py` and `history_identity.py` test the lemma and the identity of Section 7 on finite ranges. The lemma has a short proof in the note; the scripts are a check on the proof, not a replacement.
- "Spelled" in `spelled_words.py` means spelled by a top of at most DEPTH bits. A word that only longer tops spell would be missed; none shows up in the orbits.
- The 47-tick bound comes from an exhaustive search over an over-approximation (any state may arrive from below). It is a computation, not a hand proof. The two scripts share the scan code.
- The growth frequency and the climb tail are measurements.
- Third pass: the free model allows more than real rows do, so its answers are upper bounds; the note says "exact" only where an exact-model witness is given too. Unsatisfiable formulas were solved by two solvers, but no proof files were produced or checked. `cegar.py` is a search: the log is the result, and `cegar_check.py` is the proof of the ceiling for that log.
- Fourth pass: `qcost.py`, `chainclimb.c` and `usedrows.c` are Monte Carlo. The splitting estimate loses its diversity after about 7 periods with 20,000 particles and after 12 with 400,000 (a period that costs 0 bits is the sign), so costs beyond 10 periods are not measured. The upper bounds of `qwidth-1494.log` are UNSAT answers of two solvers for widths 31 to 56 and exhaustive runs for most widths up to 30; no proof certificates were kept.
- Fifth pass: `colbulk.py` works in floating point and drops words whose chance falls below 2^(-2T-30); the word counts agree with a dense computation over all 3^T words for T up to 10 (3, 7, 15, 27, 49, 87, 149, 257, 433, 703). The entropy rate 0.4866 is an extrapolation. `wordfate.c` and `pow2.c` detect a cycle by Brent's method, so "ticks" there is the time of detection, up to about twice the time of entry. The rows covered by `wordfate.c` are narrower than 49 bits and so lie inside the exhaustive search below 2^50 of `../merged-search/`.
- Sixth pass: above 46 letters the upper bounds (longest stays, counts) rest on `qmerge.c` alone. It agrees exactly with the plain enumeration for 6 to 46 letters and with the review thread's independent counts at the whole periods for 37 to 46; every lower bound (record word, real row) is replayed without merging. The cumulative bound of `qcum.py` is a check on the computed range, not a proof. `qtops.py` counts tops of a fixed depth; deeper tops can decide more moves.
- `qrows.py` takes the rows from the search by cases and checks them two ways (the best tick + stay equals the longest stay of the log; the survivors of each count, moved 18 plain ticks on, are exactly the next count's rows). Every stay in `qrows-two-periods.txt` is measured by plain ticks, so the file does not depend on the search being complete.
