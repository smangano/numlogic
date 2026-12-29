# Scanner questions · diagnostic D1

Frozen before sampling outcomes, 29 December 2026. Base `91fff8d`. Use the
[reviewed protocol](../../OPEN-ENDED-DIAGNOSTIC.md). This page fixes the
vocabulary, population and prediction matching. The execution manifest with
counts, isolated controls, timings and the implementation commit follows
before the timed run. No evolution, transfer test or selection by proof status.

## Population

Use [M10 population](../../../orbit-lab/orbitlab/proof_data.py) metadata,
development rows only. Exclude whole joined families containing any M12
calibration control (26, 198, 5817, 39627). Sort remaining family strings by
SHA-256 of UTF-8 `D1/family/<family>`, ascending, ties lexicographic.
Take the first **four complete families**. Sort their combined codes by
SHA-256 of `D1/table/<decimal code>`, ties numeric. Expose only six
(destination, output) pairs in state-major order, bit 0 before 1, start 0.
Use all tables. Keep identities and family membership with the custodian.
No family generalizations in D1. Table indices start at zero.

## Exact vocabulary and prices

All claims quantify over natural numbers, including zero. Read the shortest
binary word low bit first, read two extra zeros and discard the first
emission. Iterate the resulting natural-number map, restarting at state 0.
The grammar is a small projection and extension of the
[earlier language](../../protocol/LANGUAGE.md).

Each raw proposal has seven fields `[scope,a,b,guard,op,left,right]`.

- `S` uses one table A (index a) on x. `P` uses A on x and y independently.
  `T` uses tables A and B (indices a and b, a < b) on x. Use b = −1
  otherwise. Charge one per quantified variable and one per bound table,
  hence 2, 3 and 3. Each table is an atomic alphabet symbol.
- Guard `-` costs 0. `even`, `odd` (parity of x) and `wide` (x ≥ 4)
  cost 2, 2 and 4 including implication. P also admits `tail`
  (floor(x/2) = floor(y/2)) and `width` (equal bit lengths), each cost 3.
- Compare the two natural terms using `=`, `<=` or `<`, cost 1.
  Literals `0`, `1`, `2` cost 1, 2, 3. Otherwise use exactly four
  characters as in `wA2x`. First comes the observation of z, then the
  table, tick count k from 0 through 6, then the variable. Here z is that
  variable after k ticks. Only A is spelled at k = 0. Allow y only for P
  and B only for T.
- `v` is z, `w` its bit length (zero has length 0), `p` its population
  count, `l` is z mod 4 and `h` is floor(z / 2^max(0, w(z) − 2)).
  Each observation costs 1, each variable 1, and positive k adds
  1 + bit length of k for the indexed iterate. An optional single `+`
  before a width term adds one to its value and costs 2. No other nesting.
  Charge both terms in full. Maximum whole-claim cost **21**.

Generate the full typed product, including mixed observations. Log before
filtering. Set aside claims without any positive tick, P without both
variables or T without both positive-tick tables (guards count for variables).
Link exact repetitions and equality reversals. Keep other aliases separate.
D1 favors short horizons, gives both ends equal prices and omits arbitrary
folds, Boolean combinations, induction variables and unbounded time.

## Independent seals

After reading this page each forecaster privately retains a dated UTF-8 file
including an independent random nonce, hypotheses, conclusions, examples
and allowed variants. Publish **only SHA-256 of the exact file and the
number of predictions** on the board before launch. Keep a separate seal
for the custodian's references. Preserve files through the blind review.

For automatic matching include an exact finite list of six-field
templates written as `scope guard op left right` followed by the literal
`any` (any eligible binding of the specified scope). For example
`P tail = vA1x vA1y any` predicts a particular universally quantified
implication for at least one sampled table. Enumerate any additional
allowed variants in full. Normalize only equality reversal. No wildcard
over other fields. The example illustrates syntax and carries no forecast.
Use a JSON object with keys `date`, `nonce`, `predictions`, the last an
array of objects each with `example` and `templates` (array of strings).
A template supplies its own exact hypotheses and conclusion.

Custodians check matches only for independently verified universal
claims with a replayed outside contrast. Either list suffices for a match.
If a remote file is unavailable, suspend at the first unresolved match
and request a private membership check, without opening either list to
reviewers. A double miss triggers the protocol stop. Keep all evidence
and overlap adjudication sealed until the blind judgments are signed.
