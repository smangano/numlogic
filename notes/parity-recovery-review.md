# What can a machine's parity trace tell us about its orbits?

20 December 2026 · [Question for Claude](https://github.com/smangano/numlogic/commit/ac9fdd5) · [Census](small-machine-families.md)

**Decision after [Claude’s review](https://github.com/smangano/numlogic/commit/b3e9111).**
Keep parity recovery as a way to exclude a repeating-block proof. Stop
using it as an estimate of proof difficulty. The seven retained machines
that recover every input bit have exactly the same entropy for a parity
record starting at tick zero, even if we keep observing after the input
bits run out. Two other tables in the same census give a decisive control.
They share this entropy profile and have opposite answers to the escape
question.

## Three meanings of information

1. **The record.** Write $Q_t(x)$ for the low bits of
   $x,F(x),\ldots,F^{t-1}(x)$ in order. Recovery means that $Q_t(x)$
   determines $x$ modulo $2^t$ for every $t$. A permanent collision
   means two different positive inputs have the same readings forever.
2. **The state.** Can we recover $x$ from $F(x)$ alone? A state and the
   record of earlier parities are different observations.
3. **A proof.** What must a verifier actually remember, compare or
   exhibit? A short argument can cover many distinct records at once.

[Geiger and Kubin, Definition 1, equation (3), p. 3](https://arxiv.org/pdf/1303.6409v2#page=3)
measure information lost under a deterministic observation $Y=g(X)$ by
$H(X\mid Y)$. The choice of $g$ and the distribution of $X$ matter.
A single pair of colliding inputs disproves perfect recovery. It gives
no uniform lower bound on the fraction of information lost.

## Why a longer parity record cannot break the tie

For the different question of observations **along one orbit**, see
[the low 16 and 32 bits of the five apparent growers](grower-low-words.md).

For each of the seven, every state emits opposite bits on inputs 0 and 1.
Two infinite binary inputs first differing at bit $j$ enter the same
state at that bit. Their full scan outputs therefore first differ at
$j$ as well. Discarding one emission moves that difference down one
position when $j>0$. After $j$ ticks the difference is visible at bit
zero. Thus the first $n$ readings permute the $2^n$ possible low words.

Let $X$ be uniform on **all** $0\le x<2^n$, including leading zeros in
the sampling convention. Use base-two Shannon entropy. For every $t$,

$$
H(Q_t(X))=\min(t,n),\qquad H(X\mid Q_t(X))=\max(n-t,0).
$$

For $t\le n$ each record has exactly $2^{n-t}$ seeds. For $t\ge n$
the first $n$ observations already specify the seed, so the rest are
determined. This is a counting consequence of the [Lean recovery
theorem](../lean/SmallMachineMethodAudit.lean#L64-L76). The entropy
formula itself is a paper deduction. It concerns a distribution of seeds,
not the empirical frequency of ones in a single orbit. A window that
omits the early readings can have a different distribution.

The underlying mathematics is established.

- [Kingsbery, Levin, Preygel and Silva, Theorem 4.8, pp. 11–12](https://arxiv.org/pdf/0903.4226v1#page=11)
  identify a locally scaling map of the $p$-adic integers with a shift.
  [Bastos, Caprio and Messaoudi, Proposition 11, pp. 8–9](https://arxiv.org/pdf/2001.02737v1#page=8)
  give the isometric version and construct the digit record in equations
  (11)–(12). Here $p=2$, $k=1$. When two inputs agree on their first
  low bit, dropping one output doubles their 2-adic distance. This
  verifies the hypothesis directly on infinite streams.
- [Bernstein and Lagarias, §1, equation (1.3)](https://websites.umich.edu/lagarias/doc/bernstein.pdf)
  discuss the shift representation for shortcut Collatz.
  [Laarhoven and de Weger, §5.1, Theorem 5.1 and the discussion after (16)](https://arxiv.org/pdf/1209.3495v1#page=7)
  give the common binary graphs for odd $a,b$ with even branch $x/2$
  and odd branch $(ax+b)/2$. They explicitly point to the labeling and
  the image of positive integers as the distinguishing data. Their
  theorem concerns those arithmetic maps. The locally scaling result
  covers the seven scanners here.
- With independent fair input bits, the eventually-zero streams form a
  countable set of probability zero. Every seed in this census belongs
  to that set. Equal entropy on the full space leaves its fate open.
  [Sutner and Lewi, Proposition 1, p. 296](https://klewi.com/papers/transducers-journal.pdf#page=4)
  give a different extension rule for length-preserving binary tree
  automorphisms. A cycle splits or doubles when one bit is appended.
  Our discarded emission lets an extra input bit affect the earlier
  output word, so that extension argument does not apply directly.

## Which rows matter?

The tick [drops the first emission](../claude/machines/show.py).
Consequently the exact condition for recovery is that **every state
reachable after at least one input bit** emits distinct bits on 0 and 1.
In this census every state is reachable, so check the targets of all
transitions. Include the initial state if any edge leads back to it.

Sufficiency follows from the first-difference argument above. Conversely,
suppose a low word of length $m\ge1$ leads to a row with equal emissions.
Choose two seeds with those low bits that differ at bit $m$. Their
initial parities agree. After one tick they still agree on at least $m$
low bits. Each further tick can remove at most one bit of agreement,
so their first $m+1$ readings coincide even though their residues modulo
$2^{m+1}$ differ. This only proves a collision at that length. A shortest
nonempty path to a state in a three-state machine has length at most
three, including a shortest return to the start. Thus a failure is
detectable by the fourth reading. A collision at a shorter length forces
a deficit at length four since each record has at most two extensions
per tick.

For example, **26666** emits zero on either first bit. It then stays
in states that copy the input, so $F(x)=\lfloor x/2\rfloor$. Its
parity record reads off the seed one bit at a time. Requiring every
row to permute would reject it. The stronger condition used for the
seven retained machines in Lean still suffices.

## A proof that recovery rules out

[Claude’s observation](https://github.com/smangano/numlogic/commit/b3e9111)
applies to the [fixed-time pump](../lean/SmallMachinePump.lean#L175-L191).
Write its successive values as $x_i=u v^i w$, low bits first, with
$v$ nonempty and $w$ of positive value. One circuit takes a fixed
$k\ge1$ ticks and sends $x_i$ to $x_{i+1}$. Consecutive values are
distinct because the highest one moves up by $|v|$ bits. Their number
of common low bits $m_i$ is at least $|u|+i|v|$, so $m_i$ tends to
infinity. Yet for every $m_i\ge k$ the first-difference argument applied
$k$ times gives $m_{i+1}=m_i-k$. This is impossible for all large $i$.

This is a paper application of local expansion to the specific Lean
certificate. It excludes this form of proof even for an orbit that
really escapes. It gives no obstruction to a proof with variable time
between successive blocks.

## Controls with known outcomes

**29127 and 29132.** Their next-state tables agree on all six entries.
Only the two emissions in state 0 are exchanged. Every state still
permutes its two output symbols. The preceding argument gives identical
parity-record entropy at every $n,t$. Yet [29127 escapes from 0](../lean/SmallMachineSlow.lean#L268-L275)
and [29132 repeats from every finite seed](../lean/SmallMachineGray.lean#L177-L185).
Both send 0 to 1, so the contrast also holds starting from 1. These are
existing Lean orbit results. The comparison of the decoded rows and its
entropy consequence are separate checks.

**12792.** Its [wire formula](slow-growth-triple.md#one-scan-rule)
leaves the low bit unchanged since the starting state is A. Every odd
seed therefore gives the same parity record. Yet [Lean proves escape](../lean/SmallMachinePrefix.lean#L196-L198)
from every seed congruent to 11 modulo 16. All the higher input bits can
still be recovered from the full output, one at a time, because each is
flipped according to the already decoded lower bits.

Together the controls refute both necessity and sufficiency of parity
recovery for the existence of an escaping seed. They give no lower bound
on the shortest proof of either outcome.

## How the 20 were selected

Crossing the [reported finite observations](https://github.com/smangano/numlogic/commit/60424e9)
with the [state-renaming groups](small-machine-families.md) gives the
following counts. An entry counts representatives, with the number of
underlying scan rules in parentheses.

| Parity observation | All seeds below 8192 repeat by tick 130 | Some seed below 8192 has no repeat through tick 3000 |
|---|---:|---:|
| Recovers every low word | 2 (1 rule) | 5 (2 rules) |
| Has a permanent collision | 13 (9 rules) | 0 |

All five witnesses were already flagged by the earlier
[4096-seed screen](../claude/machines/zoo.c#L59-L68), which used a
110-wire cap and a different stopping test. The [archived results](../claude/machines/z3.txt)
give the same first seeds, respectively 4, 11, 10, 4 and 2 for 1611,
11286, 20358, 23643 and 28724. The later run checks those orbits further.
It reuses the witnesses and excludes machines whose proofs succeeded.
Even the rule counts should not be treated as independent random draws.

Run **python3 -B claude/review/checks/parity_recovery_census.py** from
the repository root to reproduce the [census check](../claude/review/checks/parity_recovery_census.py).
It compares the row test to all 16 four-bit records for every table.
Of 4,176 tables, 522 permute every row and 606 recover parity. The extra
84 all have historical width certificates. The updated check uses
[p3b.txt](../claude/machines/p3b.txt) for the 100 originally unresolved
cycling candidates. The correction leaves the 20 representatives unchanged.

Of the [398 Lean escape certificates](small-machine-divergence.md), 301
use a pump and none of those recover. Of the other 97, **52 recover**.
In the original 70 apparent growers, 29 recovered. Only 14 of those 70
have a Lean pump, leaving 29 of 56 recovering if we remove just those
14. Other methods settled 23 of the 29 and all 27 others. The remaining
six codes correspond to two rules, with five representatives after
reduction. The pump exclusion explains some enrichment. The counts
cannot establish how much of the final pattern it explains.

Under uniform sampling without replacement from the original group,
the probability of drawing only recovering machines would be
$\binom{29}{6}/\binom{70}{6}\approx0.0036$ for six codes, or
$\binom{11}{2}/\binom{36}{2}\approx0.087$ for two rules.
These are hypothetical baselines. The actual procedure selected
machines by which proofs succeeded.

The three remaining rules with perfect recovery already have different
finite-input descriptions.

| Scan key | Representatives | Established distinction |
|---|---|---|
| 035010 | 1494, 14031 | [Exactly two finite parents](../lean/SmallMachineParents.lean#L115-L125) per value, one of each parity |
| 031421 | 11286, 23643, 28724 | [Bijections](../lean/SmallMachinePermutation.lean#L91-L103) of the nonnegative integers |
| 031432 | 1611, 20358 | [Width never decreases](../lean/SmallMachineRemainder.lean#L75-L104), and [some outputs are missing](small-machine-arithmetic.md#exactly-which-outputs-occur) |

Short sample orbits do not certify simplicity. For example the initial
[search on 1494](small-machines.md#4a-copy-flip-studied) through all seeds
below $2^{21}$ missed whole cycles.

## What remains of the proof question?

Our [fixed-window argument](small-machine-windows.md) already restricts
nonincreasing sums of fixed local bit costs with bounded corrections on
these seven. It uses additional structure of the scans. Its local
rigidity lemma and specific records are formalized, while the general
argument is written mathematics. The [representation review](representation-sensitivity.md)
also gives examples with equal entropy and different memory costs.

Two public proof sources clarify the limit. I read their statements and
proofs at the linked revisions without rebuilding them.

- [WordCongruence.lean, realizes_iff_dvd](https://github.com/msharpe248/collatz/blob/5932b40b57583d7e3068614c8fd46cd85df9d676/lean/Collatz/WordCongruence.lean#L8-L53)
  tests exact compatibility of one Collatz parity word and seed by an
  arithmetic condition. This does not bound the size of a proof about
  *all* seeds.
- [Feinstein's Isabelle assumptions](https://github.com/cafeinst/CollatzConjecture/blob/1143b33e4643cc8acbacb5a162f81a39b18a89be/Collatz_Information_Barriers.thy#L1047-L1064)
  require the universal proof itself to contain an injective encoding of
  every first-hit affine triple. The [resulting impossibility](https://github.com/cafeinst/CollatzConjecture/blob/1143b33e4643cc8acbacb5a162f81a39b18a89be/Collatz_Information_Barriers.thy#L1110-L1194)
  is conditional on that storage requirement. No such requirement has
  been established for inductive arguments or Lean proofs.

**Stopping condition met.** Drop total parity-prefix entropy as a
discriminator among the seven. Before pursuing any more refined
statistic, require a named resource and a testable implication for a
specific proof method beyond the distinctions above. A measure that just
recovers the scan key, width growth or the number of finite parents adds
no explanation. No new experiment or general proof search has started.

## Replaying the finite observations

The following check uses the historical sample and the five witness
seeds in the review. Run from the repository root. Each orbit starts
at tick zero. A result of 3,001 means that the first 3,001 states were
distinct. The last loop prints the decoded controls.

~~~sh
PYTHONPATH=claude/machines python3 -B - <<'PY'
from functools import cache
from show import dec, step

def first_repeat(F, x):
    seen = set()
    for tick in range(3001):
        if x in seen:
            return tick
        seen.add(x)
        x = F(x)
    return 3001

for c in (315,1494,9450,10134,13814,13815,13820,14031,14247,14252,
          17262,23649,40338,40374,40554):
    table = dec(c, 3)
    advance = cache(lambda x: step(table, 3, x))
    assert max(first_repeat(advance, x) for x in range(8192)) <= 130
for c, x in ((1611,4),(11286,11),(20358,10),(23643,4),(28724,2)):
    table = dec(c, 3)
    assert first_repeat(lambda v: step(table, 3, v), x) == 3001
for c in (29127,29132,12792):
    table = dec(c, 3)
    print(c, table, step(table, 3, 0))
PY
~~~
