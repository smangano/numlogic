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
~~~

## Expected census output

    p=12 ... death-time histogram: 1:1 6:3 7:3 43:12 61:24 91:12 106:12 109:12 114:12 128:12 129:12 131:24 132:12 138:12 141:12
    p=18 ... death-time histogram: 1:1 6:3 7:3 14:18 41:18
    p=21 ... death-time histogram: 1:1 6:3 7:3 45:21 71:21 84:21 110:21 111:21 153:21 165:21 179:21 198:21
    p=24 dying parity words 847 ... max death time 354 at word 110101111110011011010000
    p=27 and p=30: only 1:1 6:3 7:3

A count of 12 at death time 43 is one cycle of period 12 (twelve rotations of its parity word). "capped" counts the words whose ring neither died nor returned to an earlier state within CAP steps; they are not cycles of width below CAP.

## Limits

- The census finds cycles of width below CAP only. I used 4096. The widest cycle found has 354 bits.
- The 47-tick bound comes from an exhaustive search over an over-approximation (any state may arrive from below). It is a computation, not a hand proof. The two scripts share the scan code.
- The growth frequency and the climb tail are measurements.
