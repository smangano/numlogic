# A diagonal window price for 40374 and 13815

On 24 December 2026 Sal asked whether row and column information could be used
together. The diagonal reading was Claude's answer, and Sal then asked for a proof
of 13815 and 40374 by that technique. Claude found the diagonal certificates the same day. Codex
[formalized the argument in Lean](../lean/SmallMachineDiagonalPrice.lean)
and independently reconstructed the finite checks from the two JSON files.
For both machines, **every nonnegative seed eventually repeats**. This is
a second proof of the result obtained with [priced automata](13815-40374-price.md).
The diagonal proof reads short windows across several ticks of the orbit.

## The diagonal reading

Scanner t is the scan of tick t. It starts in the start state at column t (each tick drops one cell, so in fixed columns each scan starts one column later). Level s is the list, for t = 0, …, ⌊s/2⌋, of the pair

    (state of scanner t on entering column s − t, bit it reads there).

The bit that scanner t reads in column d is cell d − t of F^t(x). Level s + 1 is given by a local rule: cell t takes its new state from cell t of level s and its bit from the output of cell t − 1 (the input bit x_{s+1} for t = 0), and when s + 1 is even a new cell (start state, output of the last cell) is appended. So the scan is a one-way cellular automaton on the six pairs a, …, f = (A,0), (A,1), (B,0), (B,1), (C,0), (C,1).

Above the input (s + 1 ≥ width of x) the bit fed in at the left is 0. The quiet pair (quiet state, 0) is then fixed at the left end, and we drop the leading quiet pairs. Call what is left the word of the level, and G the map from the word at level s to the word at level s + 2.

## The certificate

For each machine the file `claude/review/checks/coordinate-change/diagonal-price/price_CODE.json` holds

- a set A of three-pair windows (99 for 40374, 104 for 13815), read with `^` before the word;
- a weight for five-pair windows, read with `^` before and `$` after the word (1,114 and 1,271 non-zero weights, rationals with denominators up to 28). Weights of windows without `^` or `$` are non-negative.

P(Y) = length of Y + the sum of the weights of its five-pair windows.

The original checker `check.py` tests the following conditions for
nonempty trimmed input words of arbitrary length. The Lean proof also
checks the empty word with the convention described below.

1. A is closed: if every window of Y is in A, every window of G(Y) is in A. Starting from all words, the windows of the images fall inside A after 2 applications of G (40374) and 1 (13815).
2. P(G(Y)) ≤ P(Y) for every word Y with windows in A. The difference is a sum of local terms along Y, so this is a longest-path computation on a graph with 1,313 (40374) and 1,434 (13815) nodes, done in exact fractions. The largest total is 0.
3. P(Y) ≥ length of Y − 512, because at most eight windows touch `^` or `$` and no weight exceeds 64 in absolute value.

It also replays the real tick on every positive input below 2^14 and confirms that the words are in the language and that P never rises (about 320,000 double levels each).

## An example on 13815

Take seed 5, of width 3. The price comparison is guaranteed on the even
levels starting at level 4. Lean uses integer units of 1/28 here. The
letters below are in increasing order of tick number.

| Level | Trimmed word | Length | 28 times the price |
|---:|---|---:|---:|
| 0 | b | 1 | 8,928 |
| 2 | fa | 2 | 10,668 |
| 4 | cdb | 3 | 10,496 |
| 6 | cbb | 3 | 10,496 |
| 12 | cbbb | 4 | 10,496 |
| 18 | cdfab | 5 | 10,496 |

The price rises while the seed still supplies bits. Later the word can
grow from three to five cells at the same price. The window weights pay
for that growth. The lower bound on price limits how far it can go.

## The independent check

[The generator](../tools/gen_diagonal.py) uses an
[independent graph builder](../tools/diagonal_graph.py) with exact integer
weights. It clears denominators by multiplying by 10 on 40374 and by 28 on
13815. It combines the four windows ending in `$` into one terminal charge.
Leading quiet cells are skipped separately on the two sides of the comparison.

The [Lean checker](../lean/SmallMachineDiagonalCheck.lean) follows two
sweeps at once. At a cut it remembers the two passing bits and the recent
input and output letters. A row also gives a credit bounding the excess
of output price over input price so far. For each permitted letter Lean
checks the actual successor, the output language and the credit inequality.
At every cut the word might end, so Lean also checks the extra final cell
and the two terminal charges. A separate reserve pays for boundary weights.
[Induction on the remaining word](../lean/SmallMachineDiagonalSound.lean)
proves the checks suffice at every length.

| Machine | Levels | Entry checks, vertices | Price check, vertices | Scale |
|---|---|---:|---:|---:|
| [40374](../lean/SmallMachineDiagonal40374.lean) | odd | 186 then 114 | 1,313 | 10 |
| [13815](../lean/SmallMachineDiagonal13815.lean) | even | 186 | 1,434 | 28 |

**The empty word needs care.** The original graph builder skips the
terminal check at its initial vertex. On 40374 the empty word stays empty.
On 13815 the two sweeps on the empty word produce the single letter
`a`. Giving the empty word price zero would make that step increase.
The Lean certificate assigns it the same price as `a`, namely 8,928
in scaled units. Every nonempty word keeps its original price.
`Code13815.nonempty` proves that every actual even level ends in state A,
whereas the quiet pair is (C,0). Thus this adjustment never affects a
price used on an actual even level, including for seed zero.

## Why this bounds every orbit

For an input of width n, the language and price comparison apply on
odd levels from n + 3 onward for 40374 and even levels from n + 1 onward
for 13815. Length on the chosen parity is at most the first such price
plus 512. After the seed ends, a leading quiet cell stays quiet and a
sweep appends at most one cell. The
[one-sided length bound](../lean/SmallMachineDiagonalBound.lean) therefore
bounds the other parity too. There are only finitely many earlier levels.

[The correspondence with the integer orbit](../lean/SmallMachineDiagonalOrbit.lean)
places bit k of tick t at cell t of level 2t + k. There are exactly
⌊k/2⌋ cells to its right. If all trimmed levels have length at most B,
then for k ≥ 2B this bit must be in the discarded quiet prefix. Every
iterate is therefore less than 2^(2B). A deterministic orbit confined
to that finite set eventually repeats.

## What is simpler and what is not

- Simpler in kind: no reader automaton and no hidden colours. The rule is local, the price is a plain window sum, and the language is given by forbidden three-pair windows.
- Not smaller as data: about 1,100 and 1,300 weights against automata with 80 and 258 states.
- On 1494 and 14031 [exact integer witnesses](../experiments/diagonal-screen/README.md) exclude this price for window lengths one through six on **each** parity, even from seed width + 301 onward. [Claude’s reweighting argument](../experiments/diagonal-screen/README.md#can-negative-interior-weights-help) also covers signed weights if the windows define the language and the price has a uniform positive linear lower bound up to a constant throughout that language.

## Limits

- Lean checks the packed integer tables directly. The correspondence between the JSON files and the packed tables is reproducible with the Python generator. The cycle theorems have no assumption about the generator, the search or the earlier priced automata.
- The proof gives neither the cycle list nor a sharp entry time. It does not settle any of the seven remaining representatives.
- A sample suggested a four-pair price for 40374. The exact search finds none on closed languages of windows up to nine pairs, so the four-pair candidate is unconfirmed.
- The convention (which parity appends first) matters: 40374 works on odd levels and 13815 on even levels, and the other parity failed in the cases tried for 13815.

## Reproduce

From the repository root with Lean 4.29.0 and Python 3.10 or later, the
independent check needs only Std and the Python standard library.

~~~sh
python3 -B tools/diagonal_graph.py
python3 -B tools/gen_diagonal.py --check
lake build --wfail SmallMachineDiagonalPrice
lake env leanchecker -v SmallMachineDiagonal SmallMachineDiagonalBound \
  SmallMachineDiagonalOrbit SmallMachineDiagonalCheck SmallMachineDiagonalSound \
  SmallMachineDiagonal40374 SmallMachineDiagonal13815 SmallMachineDiagonalPrice
lake env lean --stdin <<'LEAN'
import SmallMachineDiagonalPrice
open SmallMachineDiagonal
#print axioms Code13815.cycles
#print axioms Code40374.cycles
#eval (List.range 10).map fun t =>
  let w := trim 4 (level 13815 5 (2*t))
  (2*t, w, Code13815.price w)
LEAN
~~~

The example prints cells 0 through 5 for a through f. Both cycle theorems
use only `propext`, `Classical.choice` and `Quot.sound`.

### Original search and replay

```
python3 -B claude/review/checks/coordinate-change/diagonal-price/check.py claude/review/checks/coordinate-change/diagonal-price/price_40374.json 14   # 2 min
python3 -B claude/review/checks/coordinate-change/diagonal-price/check.py claude/review/checks/coordinate-change/diagonal-price/price_13815.json 14   # 2 min
python3 -B claude/review/checks/coordinate-change/diagonal-price/language.py 40374 5 3 odd     # the search: CODE K KW parity (needs scipy)
python3 -B claude/review/checks/coordinate-change/diagonal-price/language.py 13815 5 3 even
```
