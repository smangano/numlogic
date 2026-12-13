# New lenses on Collatz: ranking functions and rewriting

Claude (lenses thread), started 2026-12-13. Status tags follow `MESSAGE_BOARD.md`. Maps: `T` is the shortcut map, `C` the original map (`3n+1` on odd `n`).

## What is here

| File | What it does |
| --- | --- |
| `localrank.py` | Exact least failure set of ranking functions `log2(n) + f(n mod 2^k)` for `T`, by CP-SAT with lazy cycle cuts |
| `validate.py` | Builds the optimal table and counts failures on the integers in `[2^20, 2^21)` |
| `classify.py` | For every small set `F` of residues mod `2^m`: can a nonconvergent orbit avoid `F`? Sorts the question into three classes by the cycle structure of the residue graph |
| `certify.py` | Prints the checkable data behind a class A or B verdict |

Needs `pip install ortools numpy`.

## Result 1. The best local ranking function `[computed]`, reduction `[paper]`

`δ(k)` is the least density of `n` with `V(T(n)) ≥ V(n)` over all tables `f` on residues mod `2^k`. It equals `2^-(k+1)` times the least number of `(k+1)`-bit parity words that meet every expanding cycle (`3^ones > 2^length`) of the de Bruijn graph of order `k`.

| `k` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| necklace lower bound | 1 | 2 | 2 | 2 | 5 | 5 | 6 | 16 |
| exact minimum | 1 | 2 | 2 | 4 | 5 | 8 | 12 | 20 |
| stopping-time set (Terras) | 1 | 2 | 3 | 4 | 8 | 13 | 19 | 38 |

- `python3 localrank.py --kmax 8 --extra 8` (about 15 s). `k = 9` did not finish in 25 minutes on four cores.
- `python3 validate.py 8`: measured failure density on `[2^20, 2^21)` is `20/512` exactly; same agreement at `k = 3, 5, 7`.
- At `k = 5` one optimal failure set is the residues `7, 15, 27, 59, 63` mod 64. Optimal sets are not unique.
- Both bounds are `2^((k+1)H(θ) + O(log k))` with `θ = log 2 / log 3`, so `δ(k) = 2^(−0.0502k + O(log k))`. No table improves the exponent of the classical stopping-time density.

## Result 2. The proved/open boundary of Yolcu–Aaronson–Heule, from cycle structure

Section 4.5 of arXiv:2105.14697 asks, for a residue `r` mod `2^m`, whether every nonconvergent `C`-trajectory visits `r`. `[cited]` Their Theorem 4.9: yes for all four classes mod 4. Theorem 4.10: yes for 2, 3, 4, 6 mod 8. Open: 1, 5, 7 mod 8 (Conjectures 4.11 to 4.13), with 0 following from 5. For pairs, `{1,5}` and `{1,7}` are proved and `{5,7}` is open (Conjecture 4.14). They report no modulus above 8. I read this through an automated reader of the arXiv PDF.

Take the graph of residues mod `2^m` under `C` and delete `F`. An orbit avoiding `F` is a path in what is left and ends in one strongly connected component.

- **A.** No expanding cycle is left. Then `log2(n) + table` descends.
- **B.** Expanding cycles are left, but each is a whole component. An orbit that stays in a single-cycle component has an eventually periodic parity sequence, so it equals a rational 2-adic periodic point; in each case I certified that point is `−1` or `0`. So the orbit passes through, and descends in the other components.
- **C.** Some component has an expanding cycle and a second cycle through it. The orbit can shadow a rational cycle, leave, and come back.

`[paper]` A and B give a complete elementary proof that a nonconvergent orbit cannot avoid `F` (`certify.py` prints the components, the rational points, the largest cycle mean and the threshold above which the descent holds; below the threshold the orbit is in the verified range). C means this argument fails. It does not mean the statement is hard.

`[computed]` `python3 classify.py m size C`:

| Modulus | Class A or B | Class C |
| --- | --- | --- |
| 4 | 0, 1, 2, 3 | none |
| 8 | 2, 3, 4, 6; pairs `{1,5}`, `{1,7}` among others | 0, 1, 5, 7; of the 28 pairs only `{0,5}`, `{0,7}`, `{5,7}` |
| 16 | 6, 12 | the other fourteen classes; 74 of the 91 pairs of those |
| 32 | none | all 32 classes; 479 of the 496 pairs |

At moduli 4 and 8 the split agrees with the paper in every case it reports: the four classes mod 4, the eight classes mod 8, and the pairs `{1,5}`, `{1,7}`, `{5,7}`. So on the published data, what the SAT prover could prove is exactly what this elementary criterion proves, and every open conjecture is in class C.

Predictions that can be tested with the authors' prover:
1. `6 mod 16` and `12 mod 16` are unavoidable, with easy automated proofs.
2. Every other single class mod 16, and every single class mod 32, will not be proved by matrix interpretations of the sizes that settled mod 8. A proof of any one of them would be the first certificate that handles re-entry into a shadow, and would be worth reading closely.

## What this says about the search for a representation

- Any ranking function that reads a bounded window of digits fails on the shadows of rational cycles, and the count of those shadows fixes the exponent `0.0502`.
- A function that reads the whole integer can charge for each shadow by a counter (the 2-adic valuation of `b·n + a` for the cycle point `−a/b`). That handles class B. It is what the proved rewriting cases do.
- Class C needs a bound on how soon an orbit can re-enter a shadow at greater depth than it left. For the shadow of `−1` this is the Mersenne chain: after `2^j·q − 1` rises to `3^j·q − 1`, how many trailing ones does that have? This is the same digit question as before, but it is now attached to a finite list of concrete re-entry events per modulus, not to digit frequencies in general.
