# 1494: every cycle of period 45 below 2,048 bits

**Result.** Machine 1494 has exactly **nine** cycles of least period 45 whose members all stay below 2,048 bits. They are 132-139, 175-183, 238-246, 252-260, 265-273, 421-429, 442-450, 457-465 and 500-508 bits wide (narrowest to widest member). They are the same nine that the unfinished top-down census had logged (`../cycle-forecast/lap45-verified.txt`, on the PR 114 branch). No cycle of period 45 exists with widest member between 509 and 2,047 bits. Wider ones are not excluded.

## Method

A point with F^p(x) = x is fixed by its parity word w: bit t of w is the lowest bit of F^t(x). This is the fact behind "every fixed period has a finite supply of cycles" in `notes/1494-period-rates.md`, and the analogue of the one rational cycle per parity vector for 3x+1 (Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990); located by search, cited from memory).

Write column j for the 45 bits at position j over one lap, and keep the scan state of each tick before that position. The pair (states, column) at one position determines the pair at the next position up:

    state'[t]  = NX[state[t]][column[t]]
    column'[t] = column[t+1] XOR (state'[t] is not 0)

So every 45-bit word has exactly one upward continuation, and it is a cycle point of an integer cycle exactly when the continuation reaches "all states 0, all cells 0". `fwd.cpp` runs this for one word out of every rotation class of 45-bit words, 256 words at a time with one bit per word, for D columns. The cost is known beforehand: (number of classes) x D steps.

The top-down census (`../cycle-forecast/count.cpp`) covers all widths but has no cost bound; at period 45 it spent 2.58e14 nodes under one top (the top row with a single one) without finishing. The bottom-up census has a fixed cost and a width limit.

## Run

- Mac Studio, 32 cores, 28 Dec 2026, 12:50 to 17:21 UTC: `./fwd4 45 2048 0 progress-45-2048.txt`. 781,874,936,816 words tested, which is the number of binary necklaces of length 45, in 16,353 s. Output: `lap45-2048.out` (12 points: the word 0, the two cycles of period 3, nine of period 45).
- `python3 analyse.py 45 lap45-2048.out lap45-2048-cycles.txt` rebuilds every orbit from its word, checks F^45(x) = x with the plain scan, finds least periods and compares tops. Its output is `lap45-2048-cycles.txt`.
- Not recomputed in the cloud container (it would take about 30 hours there). The nine cycles themselves are checked here; the claim "no others below 2,048 bits" rests on the Mac run.

## Checks of the program

Exact agreement with the complete lists from the top-down census: period 12 (17 classes: 0, two 3-cycles, 14 cycles), 24 (45), 33 (4), 36 (19), 39 (4). Periods 24, 33 and 36 were repeated on the Mac with the binary used for the run.

## What the list shows

- All nine lie under the top row with a single one. Eight share at least 25 top columns and form one tree (branchings at 25, 63, 82, 229, 287, 291, 427 shared columns); the 139-bit cycle shares only 3.
- Within a cycle the width varies by 7 or 8 bits. The eight share one width profile (W, W-2, W-4, W-6, then mostly +1, +1, -2); the 139-bit cycle has another.
- No cycle has an intermediate position where all 45 states are 0, so none is a narrower cycle with a block attached.
- Deepest deaths: columns 144 to 512 only; nothing between 513 and 2,048.
- The earlier forecast (about one cycle at period 45) was low by a factor of nine. The forecast counts on T/(p 2^p) with T the size of the top-down tree, and T was unknown at 45; the partial tree already gave 2.58e14 / 2^45 = 7.3.

## Limits

No proof about 1494. A cycle of period 45 wider than 2,047 bits is not excluded; the known spread bound (`notes/1494-right-wall.md`) limits how much the width varies inside a cycle, not the width itself. Periods 5, 9 and 15 have no cycles at any width by the earlier complete counts, and this run agrees below 2,048 bits.
