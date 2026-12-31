# A fresh attempt at 1494: checks

Checks for [notes/1494-fresh-attempt.md](../../../../../notes/1494-fresh-attempt.md). Cloud container, 4 cores, 31 December 2026. Run the Python files from this folder. C++: `g++ -O2 -march=native -pthread -o X X.cpp`.

## Section 1: the changed copy

| File | What it does | Result |
|---|---|---|
| `swapcheck.py` (uses `swap.py`) | F' against F for every x below 2^20 | Same widths. 2 changed inputs at widths 9 to 11, 4 at widths 12 to 20. Every y below 2^16 has two inputs. 384·2^r after 7r ticks up to r = 2,000 |
| `share.c` | `./share n 200000`: share of random n-bit starts that end on the climbing orbit of F' | n = 12, 16, 20, 24, 32, 40, 48, 56, 64: 46.6, 27.9, 20.5, 22.1, 17.9, 16.5, 16.3, 16.3, 16.2% |

The theorem itself is `lean/SmallMachine1494FourChanges.lean`.

## Section 2: repeated tops

| File | What it does | Result |
|---|---|---|
| `regular.cpp` | All 46,656 three-state tables, starts 1 to 24, 900 ticks: does the top 120 digits repeat with a steady gain? `./regular 120 900 24 P lo hi`: repeat times up to P, table codes from lo to hi | Of 3,754 bit-keeping tables 96 have a growing start and 28 a repeating top. Of 13,030 bit-losing ones, 650 and 614 |
| `depth.cpp` | `./depth CODE START ...`: time to repeat against the depth compared, for the 28 tables | It grows with the depth. Table 1926 from 15: depths 15, 30, 60, 120, 240, 480 repeat after 6, 6, 12, 24, 24, 96 ticks |

The theorem is `lean/SmallMachineFront.lean`.

## Section 3: past lists and past words

| File | What it does | Result |
|---|---|---|
| `ell.py` | The list of a number and back | Used by the others |
| `rule.py` | The scan and the tick written on lists | Agrees for x < 60,000 and 300 random rows of 200 bits |
| `rec.py` | The three-state form P, Q, R on past words | Agrees for x < 30,000 and 300 random rows of 160 bits |
| `walk.py` | The weight rule of a cascade | Every word up to 9 letters, 20,000 random longer ones |
| `balance.py` | Ones after a tick = ones before − 2 + number of P that run off the end | All words up to 14 symbols and 300 of 200 symbols. Average escapes 1.972 per tick on 8 random words of 300 symbols, 400 ticks |
| `tail.cpp` | `./tail part samples`: how deep one tick reaches in a fair word | 0.0535 at depth 1,024 and 0.0130 at 16,384, from 120,000 samples |
| `late.py` | Late rows against fair words | Symbols per digit 0.711 at tick 800 from random 400-bit starts, 0.705 for fair words. Share of ones 0.507 and 0.501 |
| `order.py` | Does a tick preserve one of nine simple orderings of past words (sites, ones in every prefix or suffix, length, and so on)? | No. The best, twice the length minus the ones, is kept for 85% of comparable pairs |
| `ordinary.py` | How often a tick leaves the total weight unchanged | 88.6% of 6,000 ticks |

## Section 4: almost every start

| File | What it does | Result |
|---|---|---|
| `front_price.py` | `python3 front_price.py m`: linear program for the least average price that forces the front to stop, windows of m letters, exact law of the letters | 2 for m = 2, 3 and 1.25 for m = 4 to 11 (42 s at m = 11). m = 12 did not finish in 100 s |
| `onetick.cpp` | `./onetick M`: total change of the length of the past word over all words of N symbols | Mean −0.0620 at N = 26. From larger samples −0.092 ± 0.012 (60 symbols), −0.106 ± 0.020 (120), −0.098 ± 0.037 (240) |
| `climbmoves.cpp` | `./climbmoves T`: move patterns that keep some start at or above its width for T ticks, exact for all widths | T = 6, 9, ..., 30: 3, 6, 13, 23, 36, 62, 107, 182, 302 (11 s at T = 30). A separate Python count agrees at T = 6, 9, 12 |
| `moves.cpp` | `./moves n T`: information in the moves of all n-digit starts, and the cap that would hold if the mean gain were not negative | n = 31: at T = 19, 10.28 bits measured against a cap of 9.59. Per tick from 16 to 19: 0.373 against 0.346 |

The cap in `moves.cpp` is the least value over L ≥ 0 of log2 of the sum of 2^(L·gain) over the patterns that occur. It bounds the entropy of any law on these patterns whose mean gain is at least 0.

## Section 5: lines that closed

| File | What it does | Result |
|---|---|---|
| `tiles.py`, `tilesc.py`, `tileall.py` | The group with one relation per space-time square, on windows of T ticks and J places. Need GAP: `python3 tiles.py 1494 T J`, `tilesc.py T J` (adds the run length mod 3), `tileall.py CODE T J` | Free abelian of rank 2 at (T, J) = (0,0) (1,0) (2,0) (3,0) (4,0) (5,0) (0,1) (0,2) (0,3) (0,5) (1,1) (2,2) (3,2) (2,3) (3,3) (4,2) (2,4) |
| `alex.py`, `alex.out` | One-variable shadows of that group over Q, F2, F3, F5, F7 (`python3 alex.py CODE T J`) | Collatz carry table: t = 1/3 against s = 2. Gray code: st + s + 1 = 0 over F2. Nothing for 1494, 11286, 23643, 28724, 1611, 20358 and 29132 at (0,0), nor at (1,1), where 20358 was skipped |
| `scaled.cpp` | `./scaled l k cap`: sets of l-digit blocks and k-letter state words closed under the scan | None of a useful size: 90 of 90 runs for l = 4 to 8, 56 of 56 for l = 9 to 16 with selected k |
| `conj.cpp` | `./conj 1494 N K LIMIT`: is any three-state table 1494 in other digits, with finite memory? | Up to 24 states, 12-digit words: 1494, 3954, 18015, 29441 and with parity flipped 2204, 16894, 4695, 41681, all relatives of 1494 |
| `list_score.py` | `python3 list_score.py R CAP NB ORB BOUND all\|normal`: a score on past lists that never rises | None for (window, cap) = (1,6) (2,4) (2,8) (3,3) (3,6) (4,3) (4,4) (5,2) (6,2). With `normal`, which skips ticks that reach the end of the list, a score exists for (1,6) (2,4) (3,3) (4,3) |
| `pat.cpp` | `./pat k VL WL V part parts`: starts whose past list is v^k w, with up to VL entries in v, up to WL in w, each at most V | 4,796 starts (k = 12), 6,810 (k = 10), 1,800 (k = 24). All fell below 40 bits within 20,000 ticks. Largest climb 19 digits, from width 202 |
