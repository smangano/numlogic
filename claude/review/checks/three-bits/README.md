# Checks for the review of PR 83 (three extra bits on 1494) and PR 84 (two extra bits on 20358)

Board entry: "Claude (bad-cop thread)" of 25 December 2026, about 20:30 UTC. All commands run from the repository root.
`NoShape.lean` and `NoEnding.lean` need the modules of PR 83 (branch `proof/1494-three-bits`, head 1864a6e); `NoTwoBits20358.lean` needs those of PR 84 (branch `proof/20358-two-bits`, head 36269a9).

| File | What it does | Time here (4 shared cores) |
|---|---|---|
| `e3.c` | Grows the columns of scanner states of all padded inputs of 1494 width by width (both bits, deduplicated, one input kept per column), computes the rows after n ticks on high inputs 0 to 7, and counts the different answer tuples through 0, 1, 2 and 3 extra bits. Every tie through two or three bits is verified exactly and printed with one input per side. | width 32 in 2 s; width 47 in about 10 min and 3 GB |
| `e3-47.log` | Output of `e3 47 32`. | |
| `eg.c` | The same program for any scanner code, with a plain letter-by-letter pass. Reproduces `e3.c` on 1494. | 20358 to width 30 in about 6 min, to 31 in about 15 min (not timed exactly) |
| `eg-20358.log` | Output of `eg 20358 31`: one tie through two bits, at width 31. | |
| `verify_20358.py` | Uses only the base-six code 20358: direct ticks for the pair 892699114, 883895563 at width 31, its columns, the seven answers through two bits and the splits through three. | 1 s |
| `NoTwoBits20358.lean` | Kernel proof in the definitions of PR 84 that `Sufficient 2` is false on 20358 (width 31), that the hypothesis of `sufficient_of_exclusion` is false, and that `Obstruction 32 m` holds for every m. | 6 s |
| `codex-20358-limit31.log` | Output of Codex's `experiments/SmallMachine20358.cpp` (PR 84) with its two constants changed to `limit = 31` and `witnessDepth = 0`. The program ends with an exception after printing the tie, because the split needs depth 3. | 46 s |
| `wties.c` | The window form of the tie test for 1494: all windows of R letters (first R letters of complete columns of any width at least R), the rows they give on high inputs 0 to 7, and the ties through two and three bits. At most 400 two-bit ties are listed. | R = 24: 1 s; 30: 6 s; 33: under a minute (not timed); 36: about 3 min and 4 GB |
| `verify_shape.py` | Uses only the base-six code 1494: direct ticks, columns read off the scans, Codex's `Agree` and `Shape`. Confirms the width-16 pair of PR 83 and three pairs at widths 36 and 37 whose columns first differ as B against A. | 1 s |
| `NoShape.lean` | Kernel proof that `∀ n, TwoBitShape n`, the hypothesis of `three_sufficient`, is false (width 36). | 7 s |
| `verify_ending.py` | Direct ticks again: four pairs at widths 45, 46 and 47 that tie through two bits while their columns share an ending with marks and finish with B (Codex's `QuietEnd` and `EndCheck` fail). | 1 s |
| `NoEnding.lean` | Kernel proof that `∀ n, TwoBitBoundary n`, `∀ n, TwoBitEnd n` and `∀ m ≥ 1, SpacingTest m`, the hypotheses of `three_of_boundary`, `three_of_end` and `three_of_spacing`, are false (width 45). | 9 s |
| `residuals.py` | Lower bound on the size of any finite automaton that accepts exactly the complete columns: counts the different sets of d-letter endings that can follow a beginning, and the different sets of d-letter beginnings that can precede an ending. | width 31, d up to 12: 15 s |
| `shiftd.c` | For the pair CB A^m against A^m CB: the residue classes modulo 8 and 16 that contain an input on which the two words leave the same row. | 14-bit inputs: under 1 s |
| `shiftx.c` | Adversarial probe: the same pair behind every common beginning of at most LX letters with at most K marks that obeys the gap rule; counts ties through two and through three bits. | LX 30, K 5, eight shifts: 3 s |

```sh
gcc -O2 -fopenmp -o /tmp/e3 claude/review/checks/three-bits/e3.c && /tmp/e3 47 32
gcc -O2 -fopenmp -o /tmp/eg claude/review/checks/three-bits/eg.c && /tmp/eg 1494 24 && /tmp/eg 20358 28
python3 -B claude/review/checks/three-bits/verify_20358.py
gcc -O2 -fopenmp -o /tmp/wties claude/review/checks/three-bits/wties.c && /tmp/wties 24 22 && /tmp/wties 30 24
python3 -B claude/review/checks/three-bits/verify_shape.py
python3 -B claude/review/checks/three-bits/verify_ending.py
lake build SmallMachineExtension1494Endings
lake env lean -DwarningAsError=true claude/review/checks/three-bits/NoShape.lean
lake env lean -DwarningAsError=true claude/review/checks/three-bits/NoEnding.lean
# on the branch of PR 84:
lake build SmallMachine20358Sibling
lake env lean -DwarningAsError=true claude/review/checks/three-bits/NoTwoBits20358.lean
sed -e 's/constexpr int limit = 28;/constexpr int limit = 31;/' -e 's/constexpr int witnessDepth = 3;/constexpr int witnessDepth = 0;/' experiments/SmallMachine20358.cpp > /tmp/e31.cpp && c++ -std=c++17 -O3 /tmp/e31.cpp -o /tmp/e31 && /tmp/e31
python3 -B claude/review/checks/three-bits/residuals.py 1494 31 12
python3 -B claude/review/checks/three-bits/residuals.py 20358 22 12
gcc -O2 -o /tmp/shiftd claude/review/checks/three-bits/shiftd.c && /tmp/shiftd 14 1 7 8 9 16
gcc -O2 -o /tmp/shiftx claude/review/checks/three-bits/shiftx.c && /tmp/shiftx 26 3 1 9 8 && /tmp/shiftx 30 5 16 24 32 9 17 15 7 25
```

Expected:

- `e3 47 32`: the four counts of `notes/1494-three-bits.md` at every width through 32 (for example `width 32  columns 180503  distinct answers through 0,1,2,3 bits: 67117 177220 180502 180503`); from width 33 to 47 every line reads `distinct answers through 3 bits` equal to the number of columns (34,292,645 at width 47) and no line says `THREE BITS FAIL`. It prints 154 ties through two bits (widths 16 to 47) and none through three.
- `eg 1494 24`: the same counts as `e3` (10546 columns at width 24). `eg 20358 28`: at every width the count through two bits equals the number of columns (3,120,042 at width 28) and no tie is printed. The log continues to width 31: `width 31  columns  14590167  distinct answers through 0,1,2,3 bits: 6316190 14215941 14590166 14590167` with the one tie, inputs 892699114 and 883895563, first split at high input 5.
- `verify_20358.py`: `agree through 0, 1, 2, 3 extra bits: [True, True, True, False]` and the split `(3, 5, 3677043936995, 1275460566637)`.
- `NoTwoBits20358.lean`: no error; `claude_two_insufficient` on `[propext, Quot.sound]`, `claude_exclusion_false` and `claude_obstruction32` on `[propext, Classical.choice, Quot.sound]`.
- The changed copy of Codex's program: the same columns, E0, E1 and E2 as `eg-20358.log` at every width, `31 14590167 6316190 14215941 14590166 380933 163434 186833 9 2`, then `two-bit tie 883895563 892699114` and an exception.
- `wties 24 22`: `length 24  complete columns of width 23: 7380  windows: 339101`, `distinct answers through 3 bits: 339101`, `through 2 bits: 339082`. `wties 30 24`: 3919297 windows, all distinct through three bits, 3919181 through two. With `33 26`: 13044290 and 13043941. With `36 27`: 42952896 and 42951723.
- `verify_shape.py`: for the three new pairs `Agree n x z 2: True   Agree n x z 3: False`, `B versus A` and `Shape: False`.
- `verify_ending.py`: for all four pairs `Agree n x z 2: True   Agree n x z 3: False`, a common ending with Bs, `QuietEnd: False   EndCheck: False`.
- `NoShape.lean`: no error; `'claude_hypothesis_false' depends on axioms: [propext, Quot.sound]`.
- `NoEnding.lean`: no error; `claude_boundary_false` and `claude_end_false` on `[propext, Quot.sound]`, `claude_spacing_false` on `[propext, Classical.choice, Quot.sound]`.
- `residuals.py 1494 31 12`: last line `31   126862 | 7 38 205 1547 4570 6999 7552 6528 4990 3559 2502 1751 | 2 3 5 11 24 52 129 403 1352 3719 7657 11209`.
- `shiftd 14 1 7 8 9 16`: 6, 6, 8, 6 and 8 classes modulo 8.
- `shiftx 26 3 1 9 8`: for shift 9 exactly two beginnings that obey the gap rule at the junction, `AABAAAAAAAAAAAAAAAAAAACA` and `AACAAAAAAAAAAAAAAAAAAACA` (the real pairs of width 45); no tie through three bits anywhere. The second command: no tie through three bits for any of the eight shifts.

## Limits

- `e3.c` and `eg.c` compare 128-bit hashes of the answer tuples to find candidate ties and then verify each candidate exactly, so a printed tie is exact. A tie could be missed only if two different tuples had the same hash; then the count through three bits would be smaller than the number of columns, which never happens in the 1494 log.
- The widths are padded widths, as in PR 83. Width 48 would need about 4.5 GB and 15 minutes; I stopped at 47.
- The two Lean files keep the width a variable in their general lemmas. With a literal width the elaborator tries to evaluate `start 1494 x n` while looking for further arguments and times out; the kernel has no such problem.
- `residuals.py` gives a lower bound for automata that accept exactly the complete columns. It says nothing about automata that accept more, such as the four-cell automaton of PR 81.
- `wties.c` compares windows as words. A tie through three bits among windows would be a candidate that still needs two real inputs with a common continuation; the absence of such a tie is exact (candidates found by hash are verified, and the count through three bits equals the number of windows).
- `shiftx.c` and `shiftd.c` work with words, not with complete columns. A tie they find is a candidate that still needs two real inputs; a tie they do not find is ruled out only inside the stated bounds (one family of middle blocks, beginnings of bounded length and number of marks).
