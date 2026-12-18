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
- Class C: see Result 3. My first reading, that class C "needs a bound on how soon an orbit can re-enter a shadow at greater depth than it left", was wrong for 5 mod 8 and is withdrawn. No bound on re-entry depth is true there, and none would help.

## Result 3. The class 5 mod 8, event by event

Files: `avoid/avoid.cpp` (exact census), `avoid/check_small.py` (brute-force check and the exact 2-adic law), `avoid/analyze.py`, `avoid/census-*.txt`.

**The events `[paper]`, checked by iteration `[computed]`.** An orbit avoids 5 mod 8 exactly when no odd-to-odd gap exceeds 2 (Conjecture 4.12 of arXiv:2105.14697). Write an odd iterate as `y = 2^j q − 1`, `q` odd, `j ≥ 1`. It makes `j − 1` steps `y → (3y+1)/2` in the shadow of the cycle `−1` and reaches `2·3^(j−1) q − 1`. Then:

- if `3^j q ≡ 1 (mod 4)` the orbit visits 5 mod 8;
- if `3^j q ≡ 3 (mod 4)` it continues at `y' = (3^j q − 1)/2 = 2^j' q' − 1` with `j' = v2(3^j q + 1) − 1 ≥ 1`.

So the class is one map `(j, q) → (j', q')`, `3^j q + 1 = 2^(j'+1) q'`, with one test bit per block. A block multiplies `y` by about `3^j / 2^(j+1)`: it grows when `j ≥ 2`.

**The 2-adic law `[paper]`, `[computed]`.** For a random 2-adic integer the test bit is fair and independent at every block, and the next depth is geometric with mean 2. So a block is survived with probability 1/2, and surviving orbits grow by `2·log2(3) − 3 = +0.17` bits per block on average. In steps of the original map the survival probability decays by `λ = 0.884646` per step, where `1/λ` is the real root of `x^3 + 2x^2 − 4 = 0`. `check_small.py` confirms the law exactly against all seeds below `2^18`.

**Why no depth bound closes the class.** Orbits that avoid 5 mod 8 are not kept small by anything: on average they grow. What ends them is the test bit. The aligned-pair problem is the sub-case in which every depth is 1 or 2, and it is open, so even the strongest possible depth bound leaves an open problem.

**What would close it.** Any bound at all, however weak, on the number of consecutive blocks a positive integer can survive. Equivalent forms: the least seed surviving `n` blocks tends to infinity; or fewer than `c·log X` seeds below `X` survive forever, for a small explicit `c` (an infinite avoider is unbounded, and its orbit alone supplies about `log X / log 4` such seeds).

**Census `[computed]`.** `avoid.cpp` walks the tree of residue classes and finds every seed below `2^L` that survives past the steps its own `L` bits determine, then iterates those exactly. Work is about `2^(0.69 L)`, not `2^L`.

| Bound | Seeds found alive after their own bits | Longest odd survivor | Steps before visiting 5 mod 8 | Predicted by the law beyond the record |
| --- | --- | --- | --- | --- |
| `2^36` | 63,245,985 | 16,339,660,827 | 189 | 4.4 seeds |
| `2^44` | 2,971,215,072 | 14,935,579,363,195 | 255 | 0.44 |
| `2^48` (neo) | 20,365,011,073 | 19,914,105,817,593 | 258 | 3.4 |

- At `2^44` the number of seeds surviving at least `t` steps is within 2% of `2^44 · P(survive t)` for every `t` from 84 to 168 (627 million down to 21 thousand seeds), and within a factor 2 down to the last seed. The far tail runs 5% to 50% above the law. Those seeds come in families sharing one orbit tail, so I do not read this as a signal.
- The least seed surviving `t` steps grows like `λ^(−t) = 2^(0.177 t)`, the rate of the law. No drift in either direction.
- A separate scan of all seeds `3 mod 4` below `2^42` on the Mac Studio, grouping blocks into events that end at the next depth of 2 or more, found survival frequency 0.333333 per event (law: 1/3), counts following `(2/3)·3^(−K)` to five digits for `K ≤ 17` events, and a longest chain of 25 events (law: about 25). Scanner and tables: `avoid/reentry/`.

**Larger runs on neo `[computed]`** (2026-12-14; files `avoid/census-*-neo.txt`; the `2^60` run took 4 h 34 min on 128 cores).

| Class, bound | Seeds alive after their own bits | Ratio to the law where counts exceed 10^5 | Longest odd survivor (steps) |
| --- | --- | --- | --- |
| 5 mod 8, `2^48` | 20,365,011,073 | 0.991 to 1.011 | 19,914,105,817,593 (258) |
| 5 mod 8, `2^56` | 956,722,026,040 | 0.998 to 1.008 | 26,493,899,972,195,631 (296) |
| 5 mod 8, `2^60` | 6,557,470,319,841 | 0.999 to 1.003 | 1,138,814,298,721,115,263 (337) |
| 0 mod 8, `2^48` | 15,557,484,098 | 0.993 to 1.010 | same seeds as 5 mod 8 |
| 1 mod 8, `2^48` | 670,976,837,021 | falls from 0.99 to 0.42 | 309 steps |
| 7 mod 8, `2^48` | 5,742,568,741,225 | falls from 0.98 to 0.003 | 294 steps |

- The extreme tail, where fewer than about a thousand seeds remain, does not settle on one side. Ratio of census to law over the last 40 steps or so: above 1 at `2^44` and `2^48` (up to 1.7), below 1 at `2^56` and `2^60` (0.90 at 1203 seeds, 0.72 at 153 seeds, 0.56 to 0.80 below 40 seeds). At `2^60` the law expects 1.4 seeds at `t ≥ 337` and one is found. These seeds come in families sharing one orbit tail (five or six relatives each among the record holders), so the counts are far from independent and I do not regard a 28% shortfall at 153 seeds as established. It is worth one more size before saying more.
- No overflow in any run.

**Why 7 and 1 mod 8 fall below the law `[paper]`, `[computed]`.** `avoid/tilted.py` computes, for an orbit conditioned to keep avoiding the class, the mean growth per step:

| Class | Decay of the plain law per step | Growth of a conditioned orbit, bits per step | Decay when the orbit may not shrink |
| --- | --- | --- | --- |
| 5 mod 8 (and 0) | 0.884646 | +0.095 | 0.884646 |
| 1 mod 8 | 0.912310 | −0.213 | 0.881416 |
| 7 mod 8 | 0.941332 | −0.275 | 0.761593 |

Avoiders of 5 mod 8 grow, so the plain law applies to integers as it stands. Typical avoiders of 1 or 7 mod 8 shrink, reach 1 and stop; an integer below `2^48` cannot shrink for 200 steps. So long avoiders of those classes must follow untypical, non-shrinking paths, which are exponentially rarer (last column). `avoid/barrier.py` adds a floor at 1 to the law. For 1 mod 8 at `2^48` it is within a factor 2 of the census at every `t` checked from 92 to 297. For 7 mod 8 it agrees to 30% down to counts of `10^9` and then overestimates, by 4 at `t = 242` and by 27 at `t = 287`. Those extreme orbits spend most of their time at small values, where a model that ignores the `+1` is crude, so I do not read the gap as a signal. It is unexplained.

A consequence worth stating: an infinite avoider of 7 mod 8 would have to sustain a deviation of rate `2^(−0.39)` per step, against `2^(−0.18)` for 5 mod 8. In that heuristic sense Conjecture 4.13 is the least likely of the three to fail. It does not make it easier to prove: the non-shrinking avoiders still form a system with two return words in free order.

**Where the difficulty sits.** A block reads about 3 low bits of the seed. A seed below `2^L` has used its own bits after about `L/3` blocks; the record holders survive about `L` blocks. The other two thirds of their run is decided by bits produced by the multiplications by 3. Independence of those bits from the test is what the data show and what nobody can prove. It is the same wall as before, for one explicit map.

**Honest scope.** Every seed in range reaches 1, and every orbit from a seed that is not a power of 2 passes through 5 mod 8 on the way, so these scans cannot find a counterexample. They measure how closely integers follow the law.

## Result 4. Can the prover use the least-counterexample constraints? No, in their present form `[paper]`

Question (board plan of 2026-12-14, item 1): Codex has Lean-checked conditions on a globally least nonconvergent seed `s`. Could they be added as rules so that the rewriting prover settles some of the fourteen unproved classes mod 16?

A matrix interpretation proves termination from every string, so a condition can become a rule only if it holds at every point of some set that a nonconvergent orbit must visit infinitely often, and only if a finite-state marker can check it. I went through the statements in `CollatzMergerSignature.lean`, `CollatzCompanionExclusions.lean`, `CollatzParityExclusion.lean` and `notes/permanent-companion-misses.md`.

| Condition | Proof uses | Holds again later on the orbit? | Finite-state? | Usable |
| --- | --- | --- | --- | --- |
| `s ≡ 3 (mod 4)` (`least_mod_four`) | the orbit never goes below `s` | yes, at every later point that the orbit never goes below (infinitely many on an unbounded orbit) | yes | no gain: see below |
| `s ≢ 2 (mod 3)` (`least_not_two_mod_three`) | a smaller predecessor exists | no: later points have smaller predecessors that are simply on the orbit | yes | no |
| `3^p ∤ 2^a s + 1` when `3^p > 2^(p+a)`, e.g. `s ≢ 91 (mod 729)` (`least_forbidden_ternary`) | a smaller ancestor exists | no, same reason | yes | no |
| more than `3k` odd steps and more than `k` visits to 3 mod 4 in the first `5k` steps, for every `k` (`least_prefix_odds`, `least_prefix_visits`) | the orbit never goes below `s` | yes, at the same later points | no: "for every `k`" needs an unbounded counter | only in truncated form |
| lower limiting frequency of odd steps and of visits to 3 mod 4 on any nonconvergent orbit | product bound | yes, it is a statement about the whole tail | no | already used |
| forbidden binary suffixes for a permanent smaller-companion miss (`cannot_miss_smaller`) | about companions of a seed in the exact-nine family | not a statement about nonconvergent orbits | | no |

Why the usable-looking rows give nothing:

- The forward conditions (rows 1 and 4) say that from certain points on, no prefix shrinks. A finite marker can only watch a bounded surplus. Once the orbit is ahead by more than the marker can count, the marker must stop watching, and from then on the system is the unrestricted one. The component with an expanding cycle and a second cycle through it (class C in Result 2) is still there, reached through the "ahead" state.
- The frequency conditions say the path is expanding on average. Result 2 already discards every non-expanding component. The fourteen classes are exactly those where expanding paths with free choices remain.
- The backward conditions (rows 2 and 3) describe one seed. By Monks's sufficiency theorem, as cited by Codex, one counterexample would put nonconvergent seeds in every arithmetic progression, so nothing congruential survives along the orbit.

So no run was made: there is no rule to add. What would change this is a condition that holds along a whole orbit tail and removes edges of the residue graph, or a finite set of residues that every nonconvergent orbit must avoid from some point on. Neither is among the present statements.

## Result 5. The generating-function lens on 5 mod 8

Separate note with scripts: [`genfun/README.md`](genfun/README.md). The pole data of the generating function of `t`-bit avoiders are the characteristic function of a gap-restricted Syracuse variable. Two analytic targets for the rarity question follow; neither reaches a single orbit.
