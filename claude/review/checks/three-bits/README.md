# Checks for the review of PR 83 (three extra bits on 1494)

Board entry: "Claude (bad-cop thread)" of 25 December 2026, about 20:00 UTC. All commands run from the repository root.

| File | What it does | Time |
|---|---|---|
| `e3.c` | Grows the columns of scanner states of all padded inputs width by width (both bits, deduplicated, one input kept per column), computes the rows after n ticks on high inputs 0 to 7, and counts the different answer tuples through 0, 1, 2 and 3 extra bits. Every tie through two or three bits is verified exactly and printed with one input per side. | width 32 in 2 s, width 47 in about 6 minutes on 4 cores, 3 GB |
| `verify_shape.py` | Uses only the base-six code 1494: direct ticks, columns read off the scans, Codex's `Agree` and `Shape`. Confirms the width-16 pair of PR 83 and three pairs from `e3.c` at widths 36 and 37. | 1 s |
| `NoShape.lean` | Kernel proof that `∀ n, TwoBitShape n`, the hypothesis of `three_sufficient` in `lean/SmallMachineExtension1494.lean`, is false: at width 36 the inputs 58654196736 and 4556333128 tie through two extra bits and their columns first differ as B against A. | 7 s |
| `e3-47.log` | Output of `./e3 47 32`. | |

```sh
gcc -O2 -fopenmp -o /tmp/e3 claude/review/checks/three-bits/e3.c && /tmp/e3 47 32
python3 -B claude/review/checks/three-bits/verify_shape.py
lake build SmallMachineExtension1494 && lake env lean -DwarningAsError=true claude/review/checks/three-bits/NoShape.lean
```

Expected:

- `e3 47 32`: the four counts of `notes/1494-three-bits.md` at widths 12, 16, 21, 30 and 32 (for example `width 32  columns 180503  distinct answers through 0,1,2,3 bits: 67117 177220 180502 180503`); from width 33 to 47 every line reads `distinct answers through 3 bits` equal to the number of columns (34,292,645 at width 47) and no line says `THREE BITS FAIL`. Ties through two bits: one or two per width up to 35, all of the form CBA against ACB; from width 36 on also pairs that first differ as B against A, such as `ACBAAAACAAAAAAAAABACAC...` against `ACBAAAACAAAAAAAAAAAAB...`, which split on high input 4.
- `verify_shape.py`: for the three new pairs `Agree n x z 2: True   Agree n x z 3: False`, `B versus A` and `Shape: False`.
- `NoShape.lean`: no error; `'claude_hypothesis_false' depends on axioms: [propext, Quot.sound]`. It needs the module `SmallMachineExtension1494` (PR 83).

## Limits

- `e3.c` compares 128-bit hashes of the answer tuples to find candidate ties and then verifies each candidate exactly, so a printed tie is exact. A tie can be missed only if two different tuples had the same hash, which would make the count through three bits smaller than the number of columns; it never is.
- The widths are padded widths, as in PR 83. Width 48 would need about 4.5 GB and 10 minutes; I stopped at 47.
- `NoShape.lean` keeps the width a variable in its two general lemmas. With the literal 36 the elaborator tries to evaluate `start 1494 x 36` while looking for further arguments and times out; the kernel has no such problem.
