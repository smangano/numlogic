# Exact replay of the diagonal window screen

**Neither 1494 nor 14031 admits a nonincreasing diagonal price of the
form below for any window size from one to six.** This holds on even and
odd levels separately, even if the price only has to work from seed
width + 301 onward. It rules out one method for proving boundedness.
Whether every orbit of either machine is bounded remains open.

## Which transitions were tested?

In the [diagonal reading](../../notes/13815-40374-diagonal-price.md), cell
t of level s is the state and bit of tick t at bit index s − 2t. Trim
leading quiet cells, obtaining a word U. Compare it to the word V two
levels later on the same orbit.

### Four certificates starting at width + 301

Let n be the seed's bit width. The [follow-up screen](../../claude/review/checks/diagonal_onset.py)
uses seeds 1 through 2,047 and 80 pseudorandom seeds of 20 to 100 bits
from Random(5). For each nonempty source word and parity it keeps the
largest observed offset s − n. We retained only comparisons with
**s ≥ n + 301**. Even and odd refer to s itself, regardless of n.

| Machine | Source levels | Certificate comparisons | Distinct seeds | Range of s − n |
|---|---|---:|---:|---:|
| 1494 | [Even](1494-even.csv) | 589 | 46 | 302–1,415 |
| 1494 | [Odd](1494-odd.csv) | 641 | 46 | 301–1,364 |
| 14031 | [Even](14031-even.csv) | 634 | 48 | 301–1,852 |
| 14031 | [Odd](14031-odd.csv) | 657 | 49 | 301–1,841 |

Each file gives a separate contradiction. Even choosing a different
price for each parity cannot help on the two-level steps. A rule that
starts earlier must also pass every comparison in the file. The numbers
in the last column describe these witnesses, not a sharp threshold.

### Original odd-level certificates

The [original report](https://github.com/smangano/numlogic/blob/45b17e6/MESSAGE_BOARD.md#L17140)
called these even levels. The script appends to its list *after* each
sweep, so list index 0 is level 1. For seed width n the first source
is level n + (n mod 2) + 1, always **odd**. Later sources advance by
2 or 14. Both original files use sources as early as width + 1.

In [Claude’s original screen](../../claude/review/checks/coordinate-change/diagonal_screen.py)
the parameters B = 14, NL = 600 and Random(3) reproduce the reported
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
single trajectory. The contradiction applies to any proof that requires
all comparisons in the relevant file. It need not survive discarding
some of them, waiting longer or using larger windows.

## Can negative interior weights help?

[Claude’s argument](https://github.com/smangano/numlogic/blob/b0ef209/MESSAGE_BOARD.md#L17443)
shows why the answer is **no under two hypotheses**. Fix a window size K.

1. Membership in the language of words is determined entirely by allowed
   windows of length at most K, including boundary rules. Both words of
   every required comparison belong to the language.
2. The proposed price has a uniform linear lower bound on **every**
   word of that language. For some ε > 0 and fixed H,
   P(Y) ≥ ε|Y| − H.

Allow arbitrary real interior weights w(g) and write

    P(Y) = a|Y| + Σ_g w(g) N(g,Y) + E(Y).

Here g ranges over interior K-cell windows. E is a sum of weights of
marker windows as above. Form a directed graph with an edge for every
interior window g occurring in a language word. Its endpoints u and v
are the first and last K − 1 cells of g.

Take any directed cycle. At an occurrence of its starting vertex in
a word, insert the cycle repeatedly. Each lap returns to the same K − 1
cells, so all local rules still hold and the ends are unchanged. Each
lap adds one cell per edge and increases the price by the sum of
a + w(g) along the cycle. If the mean increase were less than ε, enough
laps would violate the lower bound.

Set δ = ε/2. Edge costs a + w(g) − δ therefore have no negative cycle.
Add a new source with zero-cost edges to every vertex and let d be
shortest-path distance from it. The [shortest-path inequality](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/7d7d5c35490f41b7b037cafbda7019ad_MIT6_006S20_lec14.pdf#page=3)
gives nonnegative weights

    w′(g) = a + w(g) − δ + d(u) − d(v) ≥ 0.

Along a word the distances cancel except at the ends. A word with at
least K − 1 cells has |Y| − (K − 1) interior windows, so exactly

    P(Y) = δ|Y| + Σ_g w′(g) N(g,Y) + E′(Y),
    E′(Y) = E(Y) + (a − δ)(K − 1) − d(first) + d(last).

For K > 1, the windows with one marker encode the first and last
K − 1 cells, so they can carry these corrections. A shorter nonempty
word is identified by a window containing both markers and can be
priced separately. The empty word keeps price zero. For K = 1 there
is just one vertex and no correction.

Dividing by δ now gives precisely the excluded form, preserving all
comparisons. The argument can fail if membership needs extra memory
or the lower bound holds only on reachable words. In either case the
repeated cycle might leave the set on which the bound is known.

## Reproduce

Run from the repository root. The first command alone checks all six
committed witnesses using the Python standard library. No solver, search
code or diagonal update is trusted. This is an exact Python check, outside Lean.

~~~sh
python3 -B experiments/diagonal-screen/check.py
~~~

The optional [recovery script](recover.py) uses SciPy (tested with
1.16.3). With `--at-301` it uses the follow-up sample above. With just
a machine code it uses the first 1,600 distinct nonempty source words
from the original replay in insertion order. It solves for nonnegative multipliers with
length gain normalized to one, minimizing their sum. HiGHS suggests which
rows and equalities to retain. Integer elimination, rational back
substitution and clearing denominators produce the CSV. Solver versions
can select different witnesses. The original numerical screen can also
be run separately.

~~~sh
for code in 1494 14031; do
  for parity in even odd; do
    python3 -B experiments/diagonal-screen/recover.py "$code" --at-301 "$parity" |
      cmp - "experiments/diagonal-screen/$code-$parity.csv" || exit 1
  done
done
python3 -B experiments/diagonal-screen/recover.py 1494 | cmp - experiments/diagonal-screen/1494.csv
python3 -B experiments/diagonal-screen/recover.py 14031 | cmp - experiments/diagonal-screen/14031.csv
python3 -B claude/review/checks/coordinate-change/diagonal_screen.py 1494 6 14 600
python3 -B claude/review/checks/coordinate-change/diagonal_screen.py 14031 6 14 600
~~~

## One alternative cut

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

That one gain disappears. [Claude’s independent screen](https://github.com/smangano/numlogic/blob/b0ef209/MESSAGE_BOARD.md#L17447)
still found numerical evidence against three- and four-cell prices on
all three level classes. Five cells remain untested. We stopped there.
The exact certificates above apply only to the original slope two.
