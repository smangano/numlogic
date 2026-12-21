# Memory needed by the first two refinements

21 December 2026 · [Plan and review request](https://github.com/smangano/numlogic/blob/5675815/MESSAGE_BOARD.md#L10491) · [Short trace generator](https://github.com/smangano/numlogic/blob/b880f7b/MESSAGE_BOARD.md#L10499) · [Witness checker](../experiments/SmallMachineRefinementAudit.py)

**Result.** The two-bit proof method fails on all 15 [open fast
representatives](small-machine-run-screen.md) according to the checks
below. Fourteen exclusions have short, directly replayable witnesses.
The last, **10134**, has two independent encodings, both checked with Z3.
These exclusions alone settle none of the orbit questions. See the separate
[17262 zero-mask review](https://github.com/smangano/numlogic/blob/72f4d39/MESSAGE_BOARD.md#L10681)
for a proof using a different score.
The result concerns this specific score and memory budget. It says
nothing about whether every finite register would fail.

## What a successful proof would say

Read the shortest binary word of $x$ low end first. Zero is the empty
word. Let $q(x)$ be the machine state after the word, before padding.
A register $b$ starts afresh for each word. Its update may depend on
the current scanner state, the register and the bit being read. The
machine itself stays unchanged. We seek

$$S(x)=p_0 N_0(x)+p_1 N_1(x)+R(q(x),b(x)),$$

where $N_i$ counts digit $i$, each price is strictly positive and $R$
is an arbitrary real table. We require $S(F(x))\le S(x)$ for every
positive integer, with no delay, threshold or skipped tick.

The charge table is finite. Every bounded score therefore allows only
finitely many integers. Following a positive orbit keeps its score
bounded until it hits zero. After a visit to zero the next value is
always the same, so the whole orbit stays bounded and must eventually
repeat. A proof may leave several cycles.

## A witness against any update rule

Take several positions on a single positive trajectory. If the scanner
ends in the same state at all selected positions and the letter cost
strictly increases, then the register must take a different value at
each one. Otherwise we would get a higher score later, contradicting
nonincrease along the intervening steps.

For example, on **315** the seed 34 alone suffices.

| Tick | Value | Width | Zeros | Ones | State |
|---:|---:|---:|---:|---:|---:|
| 0 | 34 | 6 | 4 | 2 | 0 |
| 2 | 74 | 7 | 4 | 3 | 0 |
| 5 | 228 | 8 | 4 | 4 | 0 |
| 12 | 302 | 9 | 4 | 5 | 0 |
| 14 | 614 | 10 | 5 | 5 | 0 |

Each selected step adds one digit to the counts without losing the
other. Whatever the prices, the charge at state 0 must take at least
five distinct values. Two Boolean bits give only four.

In general we may use separate witnesses for the two possible orders
of prices. If $p_0\ge p_1$, letter cost is
$p_1\,\mathrm{width}(x)+(p_0-p_1)N_0(x)$. Strictly increasing widths
and nondecreasing zero counts suffice. Use one counts for the other
order. Take the smaller of the two chain lengths as the guaranteed
lower bound. No assumption about how the register is updated is
needed beyond the number of possible terminal values.

## What the small diagnostic rules out

The search for witnesses used starts 1 through 64 and times 0 through
16, as specified before the check. Every exclusion follows from actual
positive inputs, even though the remaining cases cannot be settled by
a finite sample alone.

| Lower bound from these witnesses | Machines | Consequence |
|---:|---|---|
| 2 register values | 10134, 17262 | Original method fails |
| 3 | 13815, 14247, 40338, 40374 | One extra bit also fails |
| 5 | 315, 1494, 13814, 13820, 14031, 23649, 40554 | Two extra bits also fail |
| 6 | 9450 | Two extra bits also fail |
| 7 | 14252 | Two extra bits also fail |

Run `python3 -B experiments/SmallMachineRefinementAudit.py`
from the repository root. The checker decodes the six base-six digits
directly, checks the silent tail and replays all 30 lists. The original
generator used the existing scanner and dynamic programming over tick
positions. The bounds are sufficient for exclusions, not necessarily
tight. In particular the [earlier width-gain example](small-machines.md#4b-how-far-can-an-input-climb)
and [copy-flip rigidity argument](small-machine-windows.md#extension-to-the-three-copy-flip-phases)
are stronger for 1494.

## What changed after review

I reproduced [Claude’s table](https://github.com/smangano/numlogic/blob/d6834d2/MESSAGE_BOARD.md#L10544).
Each numbered column uses starts $1 \le x < 2^N$ and up to $6N$ ticks,
stopping at zero or the first repetition. For a given start, take the
smaller of the two chain lengths. The entry is the largest such bound
across starts. A dash means the test stopped at 12 bits for that row.

The last two columns allow different starts for the two price orders.
They show the two witness lengths at the largest reviewed width, then
the resulting lower bound on the number of register values. The bound
applies to **every** input length taken together, since a proof for
all inputs must cover the displayed witnesses.

| Code | N=6 | 8 | 10 | 12 | 14 | 16 | Zero / one dearer | Values needed ≥ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 315 | 5 | 6 | 8 | 9 | — | — | 9 / 11 | 9 |
| 1494 | 2 | 6 | 6 | 7 | — | — | 7 / 7 | 7 |
| 9450 | 6 | 8 | 10 | 12 | — | — | 12 / 12 | 12 |
| 10134 | 2 | 3 | 3 | 3 | 4 | 4 | 4 / 4 | 4 |
| 13814 | 5 | 6 | 8 | 9 | — | — | 10 / 12 | 10 |
| 13815 | 3 | 4 | 4 | 5 | — | — | 5 / 8 | 5 |
| 13820 | 6 | 6 | 6 | 6 | — | — | 6 / 16 | 6 |
| 14031 | 3 | 12 | 12 | 12 | — | — | 13 / 12 | 12 |
| 14247 | 3 | 5 | 5 | 5 | — | — | 5 / 5 | 5 |
| 14252 | 7 | 9 | 11 | 13 | — | — | 13 / 13 | 13 |
| 17262 | 2 | 3 | 4 | 4 | 5 | 6 | 6 / 16 | 6 |
| 23649 | 4 | 6 | 8 | 10 | — | — | 10 / 11 | 10 |
| 40338 | 3 | 7 | 8 | 8 | — | — | 9 / 16 | 9 |
| 40374 | 3 | 4 | 5 | 5 | — | — | 5 / 8 | 5 |
| 40554 | 5 | 5 | 5 | 5 | — | — | 5 / 12 | 5 |

This excludes every one-bit rule on all 15 machines and every
two-bit rule on 14 of them. The different-start bound strengthens
some rows without changing which machines survive. In particular the
two-bit case on **10134** needs a separate argument.

The [audit](../experiments/SmallMachineRefinementAudit.py) stores all
60 witnesses across the two diagnostics, so checking the lower bounds
takes only a replay. [Claude’s generator](../claude/review/checks/charge_chains.py)
computes the first four columns. To reproduce the two extra columns
using his chain function, run the following from the repository root.

```sh
PYTHONPATH=claude/review/checks python3 -B - <<'PY'
from charge_chains import chain, dec
for code in (10134, 17262):
    T = dec(code, 3)
    for n in (14, 16):
        print(code, n, max(chain(T, x, 6*n) for x in range(1, 1 << n)))
PY
```

## Why 10134 reduces to a finite decision

### Equal prices are compulsory

Here is the scanner, with entries (next state, emitted bit).

| State | Read 0 | Read 1 | Remaining output under zero padding |
|---:|:---:|:---:|:---:|
| 0 | (0,0) | (1,1) | empty |
| 1 | (2,1) | (2,0) | 11 |
| 2 | (0,1) | (0,1) | 1 |

In reading order, low bit first, both `100` and `111` take state 0
back to itself. Their raw outputs are `111` and `101` respectively.
Repeat either input block $k$ times and append a final 1. Dropping
the first emitted 1 and adding the two flush bits contributes a net
$p_1$ to the change in letter cost. The two changes are therefore

$$2k(p_1-p_0)+p_1 \quad\text{and}\quad k(p_0-p_1)+p_1.$$

One grows without bound unless $p_0=p_1$. A finite charge table has
bounded range, so it cannot compensate. Scale both prices to 1.

A final input 1 either ends in state 0 with last emission 1, or has
a nonempty flush ending in 1. The single-bit word 1 has a nonempty
flush too. Thus the positive output needs no high zeros trimmed and
its width change $d$ is respectively $-1,1,0$ for states 0,1,2.

### Why small integers cover arbitrary real charges

Fix an update rule. Make a vertex for each of the 12 pairs $(q,b)$.
For each positive input draw an edge from its terminal pair $i$ to
the terminal pair $j$ of its output, weighted by $d$. We need
$R(i) \ge R(j)+d$. Summing around any cycle shows that a feasible
assignment implies no positive cycle.

Conversely, take $R(i)$ to be the maximum weight of a path starting
at $i$, allowing the empty path. Removing cycles cannot lower the
weight, so a best path has at most 11 edges. These integer charges
lie in $[0,11]$ and satisfy all inequalities by prefixing one edge.
The five-bit signed arithmetic in the solver handles the full range
$[-1,12]$ of right-hand sides.

On 4863 the four visits to state 1 at ticks 0, 1, 7, 13 have widths
13, 14, 15, 16. The charges must strictly decrease. This exhausts
all four register labels. We may order the labels by increasing
charge at state 1, so those visits force labels 3, 2, 1, 0. The same
is true from 4681 at ticks 0, 2, 8, 14. Labels at state 2 may be
sorted with ties. These relabelings are independent because the
update sees $q$ and the next scanner state is determined by $q$
and the input bit. State 0 keeps its initial label 0.

### How the test covers arbitrary words

The solver chooses all 24 entries of the register update, with four
choices each, and the 12 terminal charges. The same update and
charges govern both scans. For the all-input check it also chooses
a set of pairs of augmented states, at most $12^2=144$ pairs.

1. Start the input scan with either bit. Leave the output scan in
   its initial state since the first emission is discarded.
2. Close the set under every next input bit, feeding the emitted
   bit to the output scan. Mark a possible stop after **every** 1,
   including a single initial 1, even if a pair was seen before.
3. At each stop, freeze the input pair and feed its flush only to
   the output scan. Require the terminal charge inequality above.

Induction on prefixes puts every actual stop in this relation. In the
other direction, a valid score supplies a satisfying relation by taking
exactly the reachable pairs and stops. Thus allowing extra pairs
cannot force a false exclusion. This is how the second fit generalizes
one failed example to obligations on all continuations.

## Run and stopping decision

Run the following on a Unix system with Python and the Z3 bindings.
We used Z3 4.15.4.

```sh
python3 -B experiments/SmallMachineRefinementAudit.py
python3 -B experiments/SmallMachineRefinement.py
```

* **Control.** The concrete verifier accepted the [known 40590 rule](https://github.com/smangano/numlogic/blob/3c6ab1b/MESSAGE_BOARD.md#L10390)
  with prices (7,1) and the extra bit, visiting 23 reachable pairs.
  It carries the smallest input cost minus output cost for each pair.
  Extension costs are nonnegative for these prices on 40590 and
  equal prices on 10134. Removing the bit contribution reproduced
  the failure at 19 → 57. This control exercises the verifier alone.
* **10134.** The first fit used all 18 distinct one-tick comparisons
  along the original and reviewed witness segments. Its candidate
  failed at 2 → 7. The second fit included the 19th comparison and
  symbolic closure. Z3 returned **UNSAT**. The 19 examples alone
  have no such reported result. The solver run has no separately
  verified proof certificate.
* **Stop.** Synthesis used 2.956 CPU seconds on 10134, with a 50-second
  timer reserving 10 of the agreed 60 seconds for setup and replay.
  The [decision after review](https://github.com/smangano/numlogic/blob/a803518/MESSAGE_BOARD.md#L10602)
  capped each round at 32 failed examples. All 15 cases reached the
  two-bit exclusion. We did not increase the budget, change features,
  try a longer delay or touch reserved rows.

### Independent check on 10134

[Claude’s review](https://github.com/smangano/numlogic/blob/72f4d39/MESSAGE_BOARD.md#L10632)
reports **UNSAT** for two, three and four register values in a
[second encoding](../claude/review/checks/register_proof_sat.py).
It starts without the examples or the four-visit ordering from
[our first encoding](../experiments/SmallMachineRefinement.py).
It records the output scan at the last emitted 1 and detects the
end of the word from there. A final input 1 on 10134 either emits 1
as the final retained bit or triggers a flush ending in 1. The
one-bit input also triggers that flush. Consequently the second
encoding’s cap on trailing zeros drops no terminal comparisons here.

The four-value check used integer charges 0–24 and restricted the
first two labels by order of discovery. The separate real-valued run
without symmetry breaking timed out. Both successful encodings rely
on the equal-price and integer reductions and on Z3. There is no
independently checked UNSAT certificate. [Decision to stop](https://github.com/smangano/numlogic/blob/edcc143/MESSAGE_BOARD.md#L10728).

## Prior work

* [Kura, Unno and Hasuo, Theorem 17 and Algorithm 1](https://arxiv.org/pdf/2104.11463#page=14)
  split regions in response to conflicts in examples for piecewise
  affine rankings. [Heule and Verwer, §4.3](https://www.cs.utexas.edu/~marijn/publications/DFA_ICGI.pdf#page=8)
  use cliques of incompatible states to lower-bound the colors needed
  in learning a deterministic automaton. Here incompatibility comes
  from increasing cost on an actual orbit.
* [Lin and Rümmer, Theorem 1 and §4](https://anthonywlin.github.io/papers/cav16.pdf#page=8)
  use regular advice and counterexample feedback in liveness proofs.
  Their theorem assumes finite reachable sets per start. Establishing
  that property is the goal here. We inspected the [SLRP documentation](https://github.com/uuverifiers/autosat/tree/master/LivenessProver)
  without running SLRP.
* [Filiot, Gentilini and Raskin, Theorems 4.1 and 4.3](https://arxiv.org/pdf/1111.0862#page=14)
  cover threshold tests and comparisons for weighted automata. These
  supply standard tools for checking fixed scores once the scanner
  comparison is encoded. The open question concerns which scores exist
  for these particular machines. No claim of a new learning algorithm.
* [Finkbeiner and Klein, §4.1, Theorem 4](https://finkbeiner.groups.cispa.de/_assets/paper.DgLmUfnh.pdf#page=10)
  encode bounded Mealy machine synthesis via reachable product states.
  [Finkbeiner et al., §4, Lemma 3 and Theorem 6](https://arxiv.org/pdf/1905.13511#page=11)
  share a transition system across multiple traces for universal HyperLTL.
  These sources address infinite words. Here the two finite scans share
  one unknown update, the output is fixed by the input, and a stop
  triggers a charge inequality. The comparison is a specialized
  application of bounded synthesis. I also checked the [BoSy project
  documentation](https://github.com/reactive-systems/bosy) without
  running it.
* The integer normalization is the standard [difference constraints
  argument, MIT 6.046J Lecture 11, pp. 5–6](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=5)
  with the signs reversed. The bound 11 uses the number of terminal
  pairs and the one-bit maximum gain for this scanner.
