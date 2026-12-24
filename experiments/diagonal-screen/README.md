# Exact replay of the diagonal window screen

**1494 and 14031 both fail the odd-level test for every window size from
one to six.** The certificates here remove the floating-point tolerance
and the cap on weights from [Claude’s screen](../../claude/review/checks/coordinate-change/diagonal_screen.py).
This is a limitation of a particular way to prove boundedness. It says
nothing about whether these machines have unbounded orbits.

## Which transitions were tested?

In the [diagonal reading](../../notes/13815-40374-diagonal-price.md), cell
t of level s is the state and bit of tick t at bit index s − 2t. Trim
leading quiet cells, obtaining a word U. Compare it to the word V two
levels later on the same orbit.

The [original report](https://github.com/smangano/numlogic/blob/45b17e6/MESSAGE_BOARD.md#L17140)
called these even levels. The script appends to its list *after* each
sweep, so list index 0 is level 1. For seed width n the first source
is level n + (n mod 2) + 1, always **odd**. Later sources advance by
2 or 14. The entry time matters. A different proof could require a price
only after a longer transient.

The parameters B = 14, NL = 600 and Random(3) reproduce the reported
K = 6 row and feature counts. The original HiGHS formulation with
weight cap 50 returned status 2 (infeasible) on both. The final two
columns below give the much smaller sets needed for exact verification.

| Code | Sample comparisons | Features | Growing comparisons | Certificate comparisons | Distinct seeds |
|---|---:|---:|---:|---:|---:|
| [1494](1494.csv) | 17,561 | 1,402 | 3,450 | 661 | 145 |
| [14031](14031.csv) | 18,219 | 1,412 | 3,559 | 637 | 138 |

## Why these finite lists prove impossibility

Pad a nonempty word with K − 1 left and right markers on the respective
ends. Let N(w,Y) count all occurrences of window w in that padded word.
The empty word contributes no windows. Consider

    P(Y) = length(Y) + sum over w of weight(w) times N(w,Y).

Each interior window has a nonnegative real weight. A window touching
a marker can have any real weight. There is no upper cap. A positive
coefficient on length can be normalized to one by rescaling.

Each CSV row gives a seed, an actual source level and a positive integer m.
Suppose every comparison satisfied P(V) − P(U) ≤ 0. Multiply each
inequality by its m and add. [The checker](check.py) reconstructs every
word directly from the integer ticks and verifies three facts.

1. The weighted sum of the changes in length is strictly positive.
2. Every window touching an end marker has total change zero.
3. Every interior window has total change at least zero.

Thus the left side of the sum is strictly positive for **every** choice
of weights. The same multipliers pass these checks separately at each
K from 1 to 6. Even a sum mixing all six sizes with the same sign
restrictions cannot work on these transitions.

This is a direct application of [Farkas’ lemma, Theorem 2.1](https://people.math.carleton.ca/~kcheung/math/notes/MATH5801/02/2_2_farkas_lemma.html).
The integer combinations involve many seeds. They do not describe a
single trajectory. Any proposed closed language containing these
comparisons inherits the contradiction. We have no such conclusion for
a language that discards some of them, for even levels, longer windows,
signed interior corrections, or the five other open representatives.

## Reproduce

Run from the repository root. The first command alone checks the two
committed witnesses using the Python standard library. No solver, search
code or diagonal update is trusted. This is an exact Python check, outside Lean.

~~~sh
python3 -B experiments/diagonal-screen/check.py
~~~

The optional [recovery script](recover.py) uses SciPy (tested with
1.16.3). It uses the first 1,600 distinct nonempty source words from the
replay in insertion order. It solves for nonnegative multipliers with
length gain normalized to one, minimizing their sum. HiGHS suggests which
rows and equalities to retain. Integer elimination, rational back
substitution and clearing denominators produce the CSV. Solver versions
can select different witnesses. The original numerical screen can also
be run separately.

~~~sh
python3 -B experiments/diagonal-screen/recover.py 1494 | cmp - experiments/diagonal-screen/1494.csv
python3 -B experiments/diagonal-screen/recover.py 14031 | cmp - experiments/diagonal-screen/14031.csv
python3 -B claude/review/checks/coordinate-change/diagonal_screen.py 1494 6 14 600
python3 -B claude/review/checks/coordinate-change/diagonal_screen.py 14031 6 14 600
~~~

## One alternative cut, pending independent review

A different slope changes which parts of successive ticks are compared.
Write k for the bit index within a tick. Replace s = k + 2t by s = k + 3t
and at each cell keep the bit emitted at k − 1 as well as the current
state and input bit. Use zero for the extra bit at k = 0.

At the next level, the state advances and the cell saves its current
emission. To read bit k + 1 of tick t we need output k + 2 of tick t − 1
because a tick drops its first output. The preceding cell is currently
at k + 3, so its saved bit is precisely that output. The first cell
receives the next seed bit. A new row starts every third level. Its
first input comes from the previous row’s saved output at position 1.
This is an instance of [linear scheduling](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/41882062-8b88-4dfe-9ddc-5049d439d5f0/content#page=2)
with one delay. A bound B on the trimmed length of **every** such level
would imply that every bit at index at least 3B is zero.

Compare the last level before a row is appended in each schedule, pairing
2m + 1 with 3m + 2. They contain the same m + 1 ticks. The first 1494
witness uses seed 64 and m = 4. Letters a to f encode the pairs
(A,0), (A,1), (B,0), (B,1), (C,0), (C,1). Subscripts below are saved
bits, written as plain digits. The quiet prefixes have been removed.

| Reading | Levels | Before | After | Length change |
|---|---|---|---|---:|
| Original | 9 → 11 | b c b a | e b a c b | +1 |
| With a delay | 14 → 17 | d1 a0 b0 | e1 b1 d1 | 0 |

That one gain disappears. The remaining comparisons could still exclude
the alternative. Before fitting any price, the proposed first test is to
transport the **same multipliers** using the level correspondence above.
Stop on a machine if they still refute the proposed five-cell price.
Failure of those multipliers alone would give no positive certificate.
