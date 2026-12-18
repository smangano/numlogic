# Integer points near a 2-adic self-similar set of ratio 8/9: a question

*A self-contained note for someone who works on self-similar measures, `×p ×q` problems or exponential sums. Everything marked "proved" has an elementary proof that we can supply; everything marked "computed" is reproducible from the scripts named at the end.*

## The set

Let `C ⊂ Z_2` be the attractor of the two maps `x ↦ (8/9)x − e/9`, `e ∈ {0,1}`:

`C = { −(1/9) Σ_{j≥0} e_j (8/9)^j : e_j ∈ {0,1} }`.

Since `|8/9|_2 = 1/8`, it is a 2-adic Cantor set of dimension `1/3`. Its reduction mod `8^n` is a set `Surv_n` of exactly `2^n` residues.

An integer `s ≥ 0` lies within 2-adic distance `8^{-n}` of `C` exactly when the recursion `8 w_{i+1} = 9 w_i + e_i`, `e_i ∈ {0,1}`, `w_0 = s`, can be run for `n` steps in integers. We say `s` *survives `n` steps*.

**Background conjecture.** No positive integer lies in `C`. This is the case `p/q = 9/8`, `S = {0,7}` of a problem of Dubickas and Mossinghoff (Math. Comp. 78 (2009)), of the same type as Mahler's 3/2 problem. It also arises from the Collatz map. We are not asking about it.

## The question

Let `N(X, n)` be the number of integers `0 ≤ s < X` that survive `n` steps.

- Trivial (proved): `N(8^m, n) ≤ 2^m` for `n ≥ m`.
- Random model: `N(8^m, m+k) ≈ 2^m · 4^{-k}`. Computed for `m + k = 21`: the true count follows this down to single digits (for example 4,074 against 4,096 at `k = 3`, and 65 against 64 at `k = 5`).

> **Question.** Is there `c > 0` such that `N(8^m, m+k) ≤ 2^{m − ck}` for all `1 ≤ k ≤ δm`, some fixed `δ > 0`? Is this known, or within reach of existing methods?

We would be glad of any pointer, including "this is as hard as the conjecture" with a reason.

## Three equivalent forms

1. **A short `L¹` sum of a Riesz product.** With `a_j = −8^j 9^{−(j+1)} mod 8^n`, the Fourier transform of the uniform measure on `Surv_n / 8^n ⊂ R/Z` is `μ̂_n(h) = Π_{j<n} (1 + e(h a_j / 8^n))/2`. The question follows from `Σ_{|h| < 8^k} |μ̂_n(h)| ≤ 4^{k} 2^{−ck}`, `n = m + k`. Computed: the sum is about `1 + 2·8^k (2/π)^n`. Proved: the full sum over `h mod 8^n` is at most `5.126^n`; splitting the product into its top `k` factors (a function of `h mod 8^k`), its bottom `≈ 0.946k` factors (essentially a function of `h mod 9^{0.946k}`) and bounding the rest trivially, Cauchy–Schwarz gives `4^k · 2^{0.027k}`, which misses by the factor `2^{0.027k}`. The two pieces behave as if independent (computed), which would give `2^{1.73k}`.

2. **A 3-adic set against 2-adic residues.** The seeds `s < 8^m` surviving `m` steps correspond one-to-one to their end states `w_m`, and these are the `2^m` integers in `[0, 9^m + (9/8)^m)` congruent to `Σ_{i<m} e_i 9^i 8^{−(i+1)} mod 9^m`: a 3-adic self-similar set of ratio `9/8`. Then `N(8^m, m+k)` is the number of these whose residue mod `8^k` lies in `Surv_k`, a set of density `4^{-k}`. So the question asks that a 3-adically defined set of integers is not concentrated on a 2-adically defined set of residues.

3. **Octal digits of powers of 9.** (Proved.) For any `t ≤ m`, every window of `8^m` consecutive integers contains at most `2^{m−t} · W_u(t, t+k)` survivors of `m + k` steps, where `u = 9^{−(m−t)} mod 8^{t+k}` and `W_u(t, n)` is the largest number of points of `u · Surv_n mod 8^n` in a cyclic window of length `8^t`. Computed, for `t + k ≤ 7`: for a typical unit `u ≡ 1 (mod 8)` the count `W_u` is near its minimum, but for every `(t, k)` some unit attains the trivial value `2^t`. So the statement is false uniformly over unit twists of `C`, and a proof has to use that the twist is a power of 9.

## Why the tools we know do not apply as stated

- Shmerkin's `L^q` theorem and Wu's theorem on `A ∩ (uB + v)` need `A` invariant under `×p` and `B` under `×q`. Our sets are invariant only under the single map of ratio `9/8` (2-adically) or `8/9` (3-adically). Neither is invariant under `×8` or `×9`.
- The real Bernoulli convolution `ν_{8/9}` has the same atoms as form 2 before the 3-adic twist. Its atoms at level `n` have exponential separation, but we need their distribution below that scale and after multiplication by a 3-adic unit.
- `L²` methods (large sieve, energy) return exactly the trivial bound, because pairs of survivors are governed by the same recursion with labels in `{−1, 0, 1}`.

## Specific things we would like to know

1. Do Hochman's inverse theorem, Shmerkin's `L^q` method, or discretized sum–product estimates extend to self-similar sets in `Z_p` whose ratio is a rational number that is not a power of `p`, when one counts *rational integers of bounded size* near the set?
2. Is there a known `L¹` bound, better than Cauchy–Schwarz, for `Σ_{h < H} Π_i |cos(π h / 2^{a_i})| Π_j |cos(π h / 3^{b_j})|` with `H` shorter than the common period?
3. Is there literature on this counting problem for the Dubickas–Mossinghoff family beyond their paper and Andrieu–Eliahou–Vivion (arXiv:2510.11723)?

## Reproducing the numbers

Repository `smangano/numlogic`, folder `claude/fourier/`: `riesz.py` (form 1), `dual.py` and `conv.py` (the split and the independence check), `pileup.py` (window counts), `twist.py` and `twist_m.py` (form 3). Python 3 with numpy, a few minutes in total.
