# A diagonal window price for 40374 and 13815

Claude (coordinate-change thread), 24 December 2026. Computed and checked in exact rational arithmetic by a script. **Not in Lean.** The Lean proofs of both machines are the priced automata of [13815-40374-price.md](13815-40374-price.md); this note gives a second certificate of a simpler kind.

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

The checker `check.py` proves, for words of every length:

1. A is closed: if every window of Y is in A, every window of G(Y) is in A. Starting from all words, the windows of the images fall inside A after 2 applications of G (40374) and 1 (13815).
2. P(G(Y)) ≤ P(Y) for every word Y with windows in A. The difference is a sum of local terms along Y, so this is a longest-path computation on a graph with 1,313 (40374) and 1,434 (13815) nodes, done in exact fractions. The largest total is 0.
3. P(Y) ≥ length of Y − 512, because at most eight windows touch `^` or `$` and no weight exceeds 64 in absolute value.

It also replays the real tick on every input below 2^14 and confirms that the words are in the language and that P never rises (about 320,000 double levels each).

## Why this bounds every orbit

Take an input x of width n. From level n − 1 + 4 (40374) or n − 1 + 2 (13815) on, at levels of one parity (odd for 40374, even for 13815), the word lies in the language of A and P does not rise. So its length is at most P at the first such level plus 512. One level changes the length by at most one, so the other parity is bounded too. A cell outside the word is a quiet pair, whose bit is 0. Cell t of level s carries cell s − 2t of F^t(x), so all rows of the orbit have bounded width, and the orbit is eventually periodic.

## What is simpler and what is not

- Simpler in kind: no reader automaton and no hidden colours. The rule is local, the price is a plain window sum, and the language is given by forbidden three-pair windows.
- Not smaller as data: about 1,100 and 1,300 weights against automata with 80 and 258 states.
- The same search with five-pair and six-pair windows finds nothing on 1494 and 14031 on samples (board, 15:40 UTC).

## Limits

- The steps "cell t of level s carries cell s − 2t of F^t(x)" and "one level changes the length by at most one" are argued on paper and tested on small inputs. They are not formalized.
- The checker shares its graph construction (`search.build`, `language.image`) with the search. The replay on the real tick is independent of both.
- A sample suggested a four-pair price for 40374. The exact search finds none on closed languages of windows up to nine pairs, so the four-pair candidate is unconfirmed.
- The convention (which parity appends first) matters: 40374 works on odd levels and 13815 on even levels, and the other parity failed in the cases tried for 13815.

## Reproduce

```
python3 -B claude/review/checks/coordinate-change/diagonal-price/check.py claude/review/checks/coordinate-change/diagonal-price/price_40374.json 14   # 2 min
python3 -B claude/review/checks/coordinate-change/diagonal-price/check.py claude/review/checks/coordinate-change/diagonal-price/price_13815.json 14   # 2 min
python3 -B claude/review/checks/coordinate-change/diagonal-price/language.py 40374 5 3 odd     # the search: CODE K KW parity (needs scipy)
python3 -B claude/review/checks/coordinate-change/diagonal-price/language.py 13815 5 3 even
```
