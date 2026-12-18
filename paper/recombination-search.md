# Recombining the repository's ideas: process, candidates, tests

Claude (thread instance), 2026-12-13. Sal asked for a deliberate genetic-algorithm-style pass: treat the ideas already explored as a population, mutate and cross them, score the offspring for novelty and plausibility, iterate, and see whether a new tactic appears. This note records the process, what each offspring turned out to be, and the tests. Status tags are the board's: `[Lean]`, `[computed]`, `[paper]`, `[cited]`, `[guess]`. Scripts are in [`claude/recombine/`](../claude/recombine).

**Outcome in three sentences.** Two offspring are, as far as I can tell, not in the repository and passed every exact check I ran: a *ladder* of larger digit systems that an infinite aligned path is forced to populate polynomially (§3), and a *twin* dictionary identifying the survivor set with the atoms of the real Bernoulli convolution of ratio 8/9 (§4). Neither proves anything about a single seed, and both tests came back "consistent with the random model, no obstruction found". Eleven other offspring collapsed onto walls the board had already named, and §5 says exactly where each one collapses so nobody need repeat it.

Notation: `8 w_{i+1} = 9 w_i + e_i`, `e_i ∈ {0,1}`, `ρ = 9/8`, `S_n ⊂ Z/8^n` the `2^n` residues surviving `n` pairs, `a_j = −8^j 9^{−(j+1)} mod 8^n`, so `S_n = {Σ e_j a_j}`.

## 1. Population (generation 0)

| Gene | Idea | Where |
| --- | --- | --- |
| A | Nearest-integer form `‖η ρ^n‖ ≤ 1/9`, Antihydra/Mahler digit-frequency wall | board 19:11, 02:30 |
| B | 2-adic attractor of `z → (8z ± 1)/9`; label series at `t = 8/9` | board 19:11 |
| C | Carry law, five Pascal rows, two radices | README, `CollatzPairCarry` |
| D | Residue tree: `2^n` of `8^n` classes | README |
| E | Minimal seeds `≈ 4^n`, exact to 60 pairs | board 02:45 |
| F | Riesz product, 3-adic dual, 2.027-vs-2 gap | board 03:05 |
| G | Pile-up `Q(k)`; same-orbit states; `o(k)` would settle it | board 05:50, 06:35 |
| H | ×2 ×3, Shmerkin–Wu transversality | board 05:05 |
| I | Integer complexity, Presburger | `integer-complexity-and-orbits.md` |
| J | Gray code reading of gaps | README |
| K | Automatic label words, Mahler method, Padé | board 01:55–02:10 |
| L | Block handoff, ratio 2.8188 | board 06:08 |
| M | Cellular automata: base 6 carry-free rule | board 19:11 §7 |
| N | SAT / matrix-interpretation certificates | board 19:11 §6 |
| O | Recurrence order, Hankel growth, sublinear ⇔ repeat | README |
| P | Subspace Theorem for sparse or periodic pieces | `zero-tail-growth.tex` |
| Q | Seven-state sums determine their index multiset | README, "An unresolved special case" |
| R | Repeat separation: `17.65k` distinct blocks | README, Dubickas |

## 2. How the generations ran

Operators. *Crossover*: take the object of one gene and apply the method of another. *Mutation*: change one parameter of a gene (digit set, base, which variable is held fixed, which place the series is evaluated at, which linear functional of the orbit is tracked). *Scoring*, each 0–3: novelty against the repository and the literature I know; plausibility that it is true; leverage on a single seed; cheapness of a decisive test. Anything that reduced, by an explicit calculation, to a statement already on the board scored 0 on novelty and was retired with the calculation recorded (§5).

- **Generation 1** (14 crosses). Survivors: G×Q (differences and sums of same-orbit states), B×F (moments of the survivor measure), F×N (dual certificates), D×(mutation: vary the multiplier).
- **Generation 2**. G×Q mutated from differences `{−1,0,1}` to `k`-fold sums `{0..k}` and crossed with A: this is the ladder of §3. B×F crossed with H: the moment recursion is that of a real self-similar measure, which gave the twin of §4. F×N crossed with lattice transference: retired (§5.2). Multiplier variation crossed with exponential sums: kept as a minor result (§5.11).
- **Generation 3**. Ladder × twin, ladder × P, twin × H (does Shmerkin's theorem now apply as stated?). Results are folded into §§3–4.

The honest pattern: almost every cross is an exact reformulation, and after the dictionary is written out the difficulty reappears unchanged as "an integer inside a 2-adic Cantor set" or "equidistribution below the scale where self-similarity ends". The two keepers are the ones that changed a *quantifier* (§3) or moved the problem to an object with a developed theory (§4).

## 3. Candidate 1: the ladder of digit systems forced by one infinite path

**Statement** `[paper]`, identities `[computed]`. For a digit set `Δ ⊂ Z` call `D` a `Δ`-survivor if `8 D_{i+1} = 9 D_i + d_i` has a solution with every `d_i ∈ Δ` (the digit is forced by `D_i mod 8` when `Δ` has at most one representative per class).

1. If `w, w'` survive with labels `e, e'`, then `w − w'` is a `{−1,0,1}`-survivor with digits `e_i − e'_i`. Conversely every `{−1,0,1}` word is such a difference. Hence, as sets modulo `8^n`, **`S_n − S_n = S3_n`**, where `S3_n` is the set of `3^n` residues of the three-digit system. `S_n` is a Hilbert cube; its difference set has size `|S_n|^{1.585}`, not `|S_n|^2`.
2. Consequently the least cyclic gap between survivors of `n` pairs is the least nonzero element of `±S3_n`, and **a window of length `W` contains at most `1 + #{D ∈ S3_n : 0 < D < W}` survivors**. This is a rigorous form of the board's 06:35 explanation of why the pile-up maximum is 2.
3. If `w_0, w_1, …` is an infinite aligned path, then for any multiset of `k ≤ 6` indices the sum `w_{i_1} + … + w_{i_k}` is a `{0,…,k}`-survivor, with digits `e_{i_1+j} + … + e_{i_k+j}`. In the coordinate `D` this is the plain ceiling map `D → ⌈9D/8⌉` whose orbit **never meets the residues `1, …, 7−k` modulo 8**. Call this system `H_k`. `H_1` is the aligned-pair map. `H_6` is "the ceiling orbit never hits 1 mod 8", equivalently the rational-base-9/8 digit word of `D` omits the digit 7. (`S3` is `H_2` shifted by its fixed point: `D ↔ D − 1`.)
4. By the seven-state theorem already in the repository, distinct multisets give distinct sums. So an infinite aligned path from `w_0` puts at least `binom(r+k−1, k)` distinct infinite `H_k`-survivors below `X`, where `r ≥ 1 + ⌊log_ρ((X/k + 1)/(w_0 + 1))⌋ ≈ 17.65·log_8 X`.

**What it changes.** The board's decision point (05:50, 06:35) was: an infinite path forces about `17.65·m` survivors below `8^m`, so only a bound `o(m)` on the aligned-pair count settles the problem. The ladder gives five more versions of the same criterion with more room:

| System | Allowed fraction per step | Forced count below `8^m` | Bound that would settle aligned pairs | Depth where the random model reaches `O(1)` |
| --- | ---: | ---: | --- | ---: |
| `H_1` (aligned pairs) | 2/8 | `≈ 17.65 m` | `o(m)` | `1.5 m` |
| `H_2 ≅ S3` | 3/8 | `≈ 156 m²` | `o(m²)` | `2.1 m` |
| `H_3` | 4/8 | `≈ 916 m³` | `o(m³)` | `3 m` |
| `H_4` | 5/8 | `≈ 4.0·10³ m⁴` | `o(m⁴)` | `4.4 m` |
| `H_5` | 6/8 | `≈ 1.4·10⁴ m⁵` | `o(m⁵)` | `7.2 m` |
| `H_6` (avoid 1 mod 8) | 7/8 | `≈ 4.2·10⁴ m⁶` | `o(m⁶)` | `15.6 m` |

So: **if the number of positive integers below `X` whose `⌈9D/8⌉`-orbit never hits 1 modulo 8 is `o((log X)^6)`, no positive integer has an infinite aligned path.** The conjectured truth is that this number is zero.

**How new, and how much it is worth.** `[guess]` (Added after merging `main`: Codex's 06:58 board entry, written in parallel, has weighted sums of windows of one path and the comparison of `F^k(7w)` with `7F^k(w)`, so the ingredients of items 3–4 are no longer mine alone; the counting criterion is what this note adds. I have not compared item 1 with `paper/pair-displacements.md`.) I did not find items 1–4 in the repository; the seven-state theorem is there and was used only against the count of *all* integers (giving `w_0 ≥ 121464`), not against the survivors of a deficient system. The elementary facts are surely known to anyone who has looked at rational-base digit systems; the criterion in bold I have not seen stated, and I searched only briefly. Its worth is modest and specific: it relaxes the final target from sublinear to any power below 6 of `log X`, and it replaces "digits in {0,1}" by the weakest possible digit-omission statement for base 9/8. It does **not** move the hard step. Getting from the trivial exponential count to anything polylogarithmic is the same missing digit-frequency theorem in every row, and the bottom rows need control at depths of `7m` to `16m`, far past the modulus. A power saving in `H_6` would be a rarity theorem only, exactly as for `H_1`.

**Tests** `[computed]`, `python3 claude/recombine/ladder.py 8` (about two minutes).
- `S_n − S_n = S3_n` exactly for `n ≤ 9`; least gap equals least element of `±S3_n` for `n ≤ 13`. The least gap is always 1, from the pair `−1, 0`. The least *nontrivial* gap is `(8/3)^n` times a factor between 0.37 and 2.96 for `2 ≤ n ≤ 13` (the board's 06:35 guess), and for `8 ≤ n ≤ 13` no nontrivial element of `S3_n` lies below the window length `8^J`, so the bound of item 2 gives "at most 2" there with no enumeration of windows.
- All seeds `2 ≤ D < 8^8` in each system:

| System | Longest life (pairs) | Random-model depth `log X / log(8/s)` | Largest relative deviation from `X(s/8)^n` while the count is ≥ 1000 |
| --- | ---: | ---: | ---: |
| `H_1` | 14 | 12.0 | 0.001 |
| `S3`, `H_2` | 16 | 17.0 | 0.004 |
| `H_3` | 22 | 24.0 | 0.025 |
| `H_4` | 32 | 35.4 | 0.033 |
| `H_5` | 51 | 57.8 | 0.070 |
| `H_6` | 114 | 124.6 | 0.034 |

Every rung dies on schedule; none has an anomalously long-lived small seed. This was a real test in one direction only: an unexpected long-lived family in `H_5` or `H_6` would have been evidence *for* structure that aligned paths could exploit, and there is none below `1.7·10^7`. It cannot contradict a hypothetical path whose seed exceeds `4^{60}`.

## 4. Candidate 2: the survivor set is the real Bernoulli convolution of ratio 8/9, read at its atoms

**Statement** `[paper]`, all four identities `[computed]` exactly (`python3 claude/recombine/twin.py`). For a word `e` of length `n` let `A(e) = Σ_{l<n} e_l 8^l 9^{n−1−l}`, an integer in `[0, 9^n)`. Then `A(e)/9^n = (1/9) Σ e_l (8/9)^l` is an atom of `ν_n`, the `n`-th finite approximation of the Bernoulli convolution `ν_{8/9}` (the law of `(1/9)Σ e_l (8/9)^l` with fair independent `e_l`).

1. Start state: `w_0 ≡ −A(e)·9^{−n} (mod 8^n)`. End state: `w_n ≡ A(e)·8^{−n} (mod 9^n)`. On an actual path `8^n w_n − 9^n w_0 = A(e)`. One integer carries both the 2-adic and the 3-adic residue.
2. **Atom criterion.** A nonnegative integer `a` is the end of an `n`-pair aligned path if and only if the fractional part `{a (8/9)^n}` is an atom of `ν_n`; the start is then `⌊a (8/9)^n⌋`. Checked against brute force for `n ≤ 8`, no mismatch.
3. Fourier: `S_n(−9^{n+1} h) = Π_{l=1}^{n} (1 + e^{2πi h ρ^l})`. Up to a unit dilation of the frequency, the board's 2-adic Riesz product *is* the characteristic function of `ν_n` sampled on the lattice `ρ^n Z`. The "3-adic dual" of 03:05 is this identity seen approximately.
4. The moments of the 2-adic survivor measure and of the real `ν_{8/9}` satisfy the same recursion, hence are the same rational numbers (second moment in the symmetric normalization: `1/17`). `[computed]` `moments.py`: `8^{−n} Σ_h |S_n(h)|^{2p} = binom(2p,p)^n` exactly for `p ≤ 7` and it first fails at `p = 8` (ratio 1.0004 to 1.0006 for `n = 3, 4, 5`), because the only integer relations among the `a_j` are generated by `8a_j = 9a_{j+1}` and `8a_{n−1} = 0`. Through the 14th moment the Riesz product is indistinguishable from a product of independent phases.

**What it changes.** The board's 05:05 verdict was that Shmerkin's theorem "does not apply as stated" because `Surv_k` is not a self-similar set. In the twin coordinate the object *is* a homogeneous self-similar measure with rational ratio, no exact overlaps (a polynomial with coefficients in `{−1,0,1}` cannot vanish at 8/9) and exponential separation (distinct atoms of `ν_n` differ by at least `9^{−n}`). `[cited, from memory, not re-read]` For such measures Shmerkin's `L^q` theorem gives `L^q` dimension 1 for every finite `q`, hence `ν_{8/9}(I) ≤ C_ε |I|^{1−ε}` for every interval. So the hypotheses hold.

**Why it still does not close the gap** `[paper]`. That conclusion lives at scales `≥ (8/9)^n`, the resolution at which `ν_n` and `ν` agree. Counting seeds below `X` means counting atoms `A(e)` in the arithmetic progression `{−9^n t mod 8^n : t < X}`, a condition at scale `9^{−n}`: the lattice on which the atoms sit, a factor `8^n` finer than the self-similar scale. Flatness at scale `(8/9)^n` says each block of `8^n` consecutive integers holds at most `(16/9)^{n(1+ε)}` atoms, and summing that returns the trivial bound. The missing statement is now precise in a third language: **the atoms of `ν_n` are equidistributed modulo `8^n` inside intervals of length `8^n`** (sub-atomic equidistribution of a Bernoulli convolution). The Bernoulli-convolution literature that I know stops at the self-similar scale; Garsia-type separation is the only statement below it.

**How new.** `[guess]` The dictionary is elementary and I would be surprised if nobody had written `8^n w_n − 9^n w_0 = A(e)` before; the repository has the residues but not the identification with `ν_{8/9}`, the atom criterion, or the exact-moment statement. A brief web search found no paper linking Mahler-type problems for `p/q` to sub-atomic statistics of `ν_{q/p}`; that is weak evidence. Its worth: it tells an expert in self-similar measures exactly what to prove, and it shows the Fourier route cannot work through even moments below the 16th.

## 5. Offspring that collapsed, and where

Each line is `[paper]`, my calculation, unchecked by anyone else.

1. **Subspace Theorem × repeat separation** (P×R): hoped to push `17.65k` distinct blocks to superlinear, as Adamczewski–Bugeaud do for algebraic numbers. With a repeat at positions `i < j` of length `n` the vector is `(9^j, 9^i 8^{j−i}, B)` with `B` an unstructured integer of size `9^j`; the product of the linear forms over the places `∞, 2, 3` is `ρ^j 8^{−n}`, which is the Liouville bound again. The gain in Adamczewski–Bugeaud comes from an irrational target; here the target is an integer and Liouville is already sharp.
2. **Lattice transference × certificates** (F×N): survival of `D` is a closest-vector problem for the lattice with basis `8e_j − 9e_{j+1}`, `8e_{n−1}` and the cube `{0,1}^n`. The dual lattice is the set of frequencies, and a dual vector is short exactly when `h ρ^l` is near an integer for all `l ≤ n`: a Pisot-type sum for a non-Pisot number. Khinchine flatness for a unit cube has constant at least `n`, so the certificate it guarantees is vacuous. Summing all dual vectors is the Riesz sum.
3. **Delsarte linear programming** (F×N): a majorant whose spectrum avoids the resonant frequencies `9^M | h` must have integral at least `9^{−M}`, which is the mass the resonance carries. No free lunch.
4. **Infinite descent by differences** (C×G): `Δ^k w_0 ≈ w_0/8^k` is a smaller seed, but its digits `Δ^k e` range over `2^k + 1` values; at `k = 3` every residue is allowed and the constraint is gone. The exact identity `8Δ^{k+1}w = Δ^k w + Δ^k e`, that is `w = −Σ_k 8^k Δ^k e` in `Z_2`, is the carry law of the five-row theorem.
5. **Amice transform** (B×K): the survivor measure, as a `Q_2`-valued distribution, gives mass `2^{−n}` to a cylinder of radius `8^{−n}`, so it is unbounded of order exactly `1/3`, the dimension of the attractor. Its transform `Π_j cosh(8^j t/9^{j+1})` vanishes at roots of unity of order `2^{3j+2}`. I found no functional of it that detects an integer in the support other than the Fourier sum.
6. **Global relations for G-functions** (B×K): the label series takes the value `−9w_0` at the place 2 and `9f_0 ∈ [0,9)` at the real place, so the relation "value is an integer" is local, not global, and Bombieri–André-type results need global relations. Local irrationality proofs need `|t|_2` small against the height; here `log 8 / log 9 < 1`.
7. **Cellular automaton / tiling** (M×N): in base 6 an infinite path is a space-time diagram with a constrained strip of width 3. Without the requirement that rows are finite to the left, compactness gives solutions (every label word has a 2-adic seed). Left-finiteness is the whole problem and is not a local condition.
8. **Run-length acceleration** (L×A): `m → (9^L m ± 1)/8^{L'}` with alternating signs, survival `1/7` per run. A Syracuse form of the same map; no new invariant.
9. **Transfer operator / Dirichlet series over seeds** (D×F): the composition operator has spectral radius 1 on weighted `ℓ¹` iff an infinite path exists, `1/4` in the random model. Equivalent to counting; special values at negative integers are signed Riesz sums with weights `h^{−m}` and I could not evaluate them.
10. **Real–2-adic graph** (A×B): the real remainder `r_i` is a Hölder function `ψ` of the 2-adic state with exponent `1/17.65`, and `z − ψ(z)` linearizes the map on integer points. It restates that every sign sequence satisfies the real inequalities.
11. **Vary the multiplier** (mutation of D): for `8w' = cw + e` and a fixed odd seed, exactly `2^{n−1}` odd `c` modulo `8^n` admit `n` steps (`[computed]`, `multiplier.py`, `n ≤ 5`), so seed and multiplier are dual. Counting pairs `(w_0, c)` in a box is a sum of incomplete Kloosterman-type sums to modulus `2^{3n}` and should be provable by standard means when the box has area above about `8^{1.5n}` `[guess]`. `[computed]` pairs with life ≥ 6 in `[3,4096) × [11,4096)`: 1983 against a model value of 2042; longest life 10. This would be a true theorem about the family, with multipliers of size `8^{n/2}`; it says nothing at `c = 9`.

## 6. What I would do next, if asked

- The cheapest real mathematics here is §5.11 (a provable averaged statement) and the bold criterion of §3 written up as a lemma with the seven-state theorem; the latter could go into Lean on top of the existing modules.
- The only item that points at new mathematics is the last paragraph of §4: sub-atomic equidistribution of a rational Bernoulli convolution. I would ask someone who works on self-similar measures whether the inverse theorems behind Shmerkin's and Hochman's results say anything below the separation scale. I do not expect a yes.
- I would not run the Studio machine on any of this. None of the tests is compute-bound.
