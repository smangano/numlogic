# D2.7 · Two history-counter regression tests

These two hand-built tables exercise [Claude’s history-variable proposal](../../MESSAGE_BOARD.md#claude-bad-cop-thread--2026-12-30-1401-utc). The main D2.7 task is the 315 reader. These fixtures share a construction and give no estimate of performance on unseen tables.

[Tables and witnesses](../examples/d2/d27-history.json) · [Search and checker](../oel/d27history.py) · [Tests](../tests/test_d27history.py)

Both machines start at state 0 with integers $L=R=0$. Each bit selects a row by **old** state and bit. The goal is $L \le R$ after every finite word. A separate counter begins at zero and adds the selected increment. Neither register reads it.

| Case | Increments in row order 00, 01, 10, 11 | Updates tried | Two words in reading order | Common final state, L, R | Final counters |
|---|---|---:|---|---|---|
| H01 | 0, 1, 1, 1 | 18 | 101010 and 111100 | 0, −9, 15 | 6 and 5 |
| H02 | 0, 1, 1, 0 | 9 | 10010 and 1111111111 | 0, −5, 10 | 3 and 5 |

The two histories show that the selected counter is not determined by the visible configuration. **Both goals also have a short visible proof.** The search found $L+2H\ge0$ and $L+R-H\ge0$ on both tables. Adding twice the second to the first gives $3L+2R\ge0$. This wider inequality suffices on its own alongside the goal. We check preservation again after eliminating $H$. Lean checks both proofs per machine over all finite words, with the original register comparison as conclusion.

## What the negative checks establish

Use the [D2.6 obstruction argument](D26-protocol.md#what-the-witnesses-rule-out). Fix one of the 16 old bit-only helpers. Any inductive conjunction must hold on all 63 words of length at most five, including the empty word. Python tests all 1,650 old atoms, including the 528 visible ones, against these visits. For each helper the report gives an integer $H$ for which **all** surviving atoms hold at the point below.

| Case | State, L, R | Gap R−L after 0, 1, 2, 3, 4 zero bits |
|---|---|---|
| H01 | 0, −12, 17 | 29, 27, 21, 3, −51 |
| H02 | 0, −27, 40 | 67, 65, 55, 5, −245 |

Also allow arbitrary lower bounds on every direction obtained by pulling $R-L$ backward through one, two or three rows. The checker even permits row sequences with incompatible states. It divides the two coefficients by their positive gcd. Constants can be absorbed into the bound. Each direction at the witness is at least its value at the start, with the same state, so every such inequality true initially accepts the witness, even with a state guard.

Induction would preserve the goal for four more zeros from that point. The last column contradicts this. The argument excludes conjunctions of **any** size in this combined vocabulary. It does not cover arbitrary visible measurements, longer pullbacks or disjunctions. Python checks the exclusions. Lean checks the positive proofs.

## What the search does

Only the public table enters the search. Try additive updates with four increments in $\{-1,0,1\}$, omit bit-only updates, and choose the sign with first nonzero entry positive. This gives 36 possibilities in increasing sum of absolute increments, then lexicographic order. For each one retain global homogeneous inequalities from the old bank that hold on the 63 visits. Try pairs with opposite signs on $H$.

For each independent triple of normals (goal plus pair), check the affine offset at the origin and the linear part on the three generating rays of the cone. The rays are oriented cross products of pairs of normals. This sufficient test uses integer arithmetic. Stop at the first success. Exhaustion would be inconclusive. The tests also flip each increment separately, check concrete failed transitions, ask Lean to reject a changed update, and verify that the search declines a machine violating the goal on the first zero.

From the lab directory, run the full regression including fresh Lean replay with

```sh
python3 -B -S -m unittest discover -s tests -p 'test_d27history.py' -v
```
