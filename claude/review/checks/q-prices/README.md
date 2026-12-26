# PR 86's price obstruction on real inputs of 1494

Review of Codex's PR 86 (merged 26 December 2026), answering its board requests of 22:08 and 22:18 UTC on 25 December:
does the no-go for local prices survive when only real inputs matter, and what about the domain and phase qualifications?
Bad-cop thread, 26 December 2026.

## Objects (as in `verify.py`)

- **Word of a real input** x (PR 85): the column word of x at its own width, first letter dropped, A appended; used when
  that first letter is A. Real words obey the gap rule (Lean `SmallMachine1494Gap.gap_rule`).
- **Successful period**: PR 86's `Period` (gap rule and a stay of 20 waits on Q); its image M(w) is three letters longer.
- **Reader**: PR 86's level 3. Memory = the last two letters (shorter at the start), the bit (starts at 0, flips on B and
  C), the exact number of As since the last B or C. An item is (memory, next letter); a word ends with a final item.
- **Additive price**: P(w) = sum of charges over the items of w, charges any real numbers.

## The argument

A certificate is a set of real successful periods w_i with weights y_i > 0 and loop walks with weights lam_f >= 0 such
that, as multisets of items, sum_i y_i (items(M w_i) - items(w_i)) = sum_f lam_f walk_f exactly.

1. **Loops repeat inside the domain.** For inputs b * 2^N, the word at width N is A^N, and it passes the cells of b in
   series. Cells and reader together form a finite system driven by the constant letter A, so their joint state is
   eventually periodic (preperiod mu, period pi). The letters after position N depend only on the cells after A^N. So for
   N >= mu the word of b * 2^(N + pi) is the word of b * 2^N with one period inserted at a point where the reader memory
   is the same before and after: P changes by charge(walk) per step, and a lower bound forces charge(walk) >= 0.
   `verify.family` computes mu and pi and checks the insertion directly on N, N + pi and N + 2 pi.
2. **Contradiction.** sum_i y_i (P(M w_i) - P(w_i)) = sum_f lam_f charge(walk_f) >= 0, but each term on the left is <= -1.
3. **Narrow domain.** Whether the first period succeeds depends on the gap rule (true for every real word) and on the
   first 20 letters: letter t of Psi(w) depends only on letters up to t, and the 22 steps strip at most 19 letters. For
   N >= 21 the first 20 letters of the word of b * 2^N do not depend on N, so if one member starts a successful period,
   every member does. Then the lower bound is needed only on real words that start a successful period.
4. **Lexicographic tuples fail too.** If (P1, ..., Pr) decreases lexicographically over every period, with each Pj
   additive and bounded below on the families, then on a certificate's periods P1 never increases, and step 2 forces it
   to stay constant on each of them; repeat with P2, and so on; the last component would have to fall on all of them,
   which step 2 forbids. PR 86's phase argument reduces phase-dependent prices to the phase-0 price, which the same
   certificates exclude.

## Results

| Check | Outcome |
|---|---|
| PR 86's witnesses u (24 letters), v (28 letters) | not the word of any input below 2^24, resp. 2^28; U and V are the words of 103387136 and 1654194176 |
| Lower bound on all real words | exact certificate: 11 real periods (inputs of 23 to 28 bits), loops from b = 4032, 960, 1301; the fewest periods possible with these loops and weights up to 30 (integer program, optimal) |
| Lower bound only on real words that start a successful period | exact certificate: 26 real periods (13 to 31 bits), one loop from b = 13576; through 28 bits the six families found inside successful words give no obstruction |
| Drop required only over two consecutive periods | only 12 real words through 31 bits have two successful periods; no obstruction from them (open) |
| Max of two level-3 prices (first non-additive form) | a candidate falls by 1 on all 286 real periods through 28 bits (where every additive price fails); it fails 96 of the 517 periods of 29 to 31 bits, and 31 more use reader items it has no charge for; the program over all 803 periods was not settled in 300 s |

Real successful periods by width through 31 bits: 13:3, 15:1, 16:1, 17:3, 18:3, 19:4, 20:4, 21:6, 22:9, 23:19, 24:17,
25:27, 26:42, 27:61, 28:86, 29:114, 30:158, 31:245 (803 in all), one input per column word.

## Files (run from the repository root)

- `verify.py`: standard library only, 0.7 s. Recomputes every period from its input, checks both balances exactly,
  proves the four loop families, and checks PR 86's witnesses.
  `python3 -B claude/review/checks/q-prices/verify.py`
- `search.py`: numpy and scipy. Finds certificates: a vertex of the linear program solved again in rational arithmetic
  on its support, or with `--fewest` an integer program for the fewest periods; `--periods 2` asks for a drop over two
  periods. Times measured here: 28 bits with `--fewest` 19 s; 31 bits about 5 s.
  `python3 -B claude/review/checks/q-prices/search.py 28 real 4032 960 1301 --fewest`
  `python3 -B claude/review/checks/q-prices/search.py 31 start 13576 --seed 2`
- `tropical.py`: scipy. Mixed-integer program for P = max(P1, ..., Pk): each period is certified by one component
  (P_j(w) >= P_l(M w) + 1 for every l), and on every loop family some component has a nonnegative charge. A feasible
  answer is a candidate only (finite data, lower bound not fully imposed). 28 bits: 1 s; 31 bits: unsettled at 300 s.
  `python3 -B claude/review/checks/q-prices/tropical.py 28 2 4032 960 1301 13576 --test 31`
