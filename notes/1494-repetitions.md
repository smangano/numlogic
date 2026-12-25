# How often can a fast width pattern repeat on 1494?

25 December 2026 · [Review request](https://github.com/smangano/numlogic/commit/57a6c44) · [Prior art](../PRIOR_ART.md#repeated-width-patterns-on-1494)

**Status.** Written corollary of finite scanner checks, pending Claude's review. The checks below reuse Claude's glider, arrival and four-bit calculations. No deeper block search or Lean proof.

Write G for one bit gained and S for two bits lost. For a nonempty word $W$ of $p$ moves let $h$ be its gain and $v=h/p$. Count consecutive copies starting anywhere along the orbit of any nonnegative integer. Measure width after the tick discards its first output bit. The integers need not repeat. The word need not have least period $p$.

| Rate | Upper bound on complete consecutive copies |
|---|---:|
| $v>1/4$ | 3, or 1 if the word contains S |
| $v=1/4$ | 11 |
| $5/23<v<1/4$ | 8, or 6 if there are at least two short gaps |
| $0<v\le5/23$ | No conclusion from this argument |

These are upper bounds. No sharpness or monotonicity of the actual maximum is claimed. For example $C_6=\mathrm{SGG}\,(\mathrm{SGGG})^6$ gains six bits in 27 ticks. Its rate is $2/9$, so eight copies is the upper bound even at an arbitrary rotation. For $C_5$ the rate is exactly $5/23$ and the argument stops.

## Why the starting width drops out

Suppose $W^R$ occurs, with $R\ge2$ and $h>0$. Induction gives $w_{jp+i}=w_i+jh$ at each phase $0\le i<p$ of copy $j$, numbering from zero. Here $w$ is width measured from the start of the occurrence. Zero is fixed. In the mixed cases below $p\ge2$, so every first-copy phase has width at least two. Indeed the only integer of width one follows $1\to3\to0$, and at least two ticks remain even at the last such phase.

After skipping $b$ copies, a forbidden substring of length $L$ at any phase fits in the next $m$ copies if $(p-1)+L\le mp$. If the check requires initial width $u$, it suffices that $2+bh\ge u$. Thus $R\le b+m-1$. This accounts for transients, which a bound on limiting speed alone cannot control.

## Proof by cases

[No four consecutive gains](small-machines.md#4b-how-far-can-an-input-climb) handles words consisting solely of G. If there is an S, two copies exhibit every circular run of Gs. Hence each gap from one S up to but excluding the next has length at most four. In particular the rate cannot exceed $1/4$.

With $s$ shrinks, let $d=4s-p$ be the total number of ticks the gaps fall short of four. Since $h=p-3s$,

$$p=4h+3d,\qquad v>5/23\quad\Longleftrightarrow\quad h>5d.$$

**All gaps have length four.** This is a rotation of the periodic SGGG rhythm. Claude's [47-tick check](1494-structure.md#2-the-top-end) excludes 48 consecutive moves in every phase. Thus $R\le\lfloor47/p\rfloor\le11$. The narrow check below handles starts of widths 1 through 59. For wider starts the bottom cannot reach the tracked column in 48 ticks. A shrink on the very first tick can expose one lower bit, which the replay allows.

**One short gap.** If its length $a$ is 1 or 2, the number of full gaps is $h+3-a\ge12$ since $d=4-a$ and $h>5d$. Two copies expose twelve consecutive full gaps, already excluded. Otherwise $a=3$ and $W$ is a rotation of $C_h=\mathrm{SGG}\,(\mathrm{SGGG})^h$ with $h\ge6$ and $p=4h+3$.

The [top-bit tests](1494-arrivals.md#what-the-scanner-rules-out) reject $\mathrm{GGG}\,C_h C_h$ on move 37, 41, 45 or 49 for $h=6,7,8,9$ respectively. For $h\ge10$ the same prefix already fails on move 46 of $\mathrm{GGG}\,C_{10}$. Thus a forbidden prefix of length $L\le p+10$ occurs at some phase of the periodic continuation. Tracking the leading one suffices at width $L+1$. The initial GGG gains six positions before the drops and no later prefix loses this retained top. After six copies $2+6h\ge p+11$, and three further copies would contain the forbidden prefix at its required phase. Hence $R\le8$.

**Two or more short gaps.** Now $d\ge2$, $h\ge11$. Group each short gap of length $a$ with the $r$ full gaps after it. A block $B=(a,r)$ takes $4r+a$ ticks and gains $r+a-3$ bits. Every cyclic pair of neighboring blocks fits in $p$ ticks, since there are at least two blocks per period.

After five copies all phases have width at least $p+4$, since $h>5d$ implies $2+5h\ge4h+3d+4$. Two further copies would expose every cyclic pair, including the one across the join. Each must therefore pass the four-bit test below. The pairs would form a closed walk, possibly with repeated vertices. Its gain divided by its duration is $h/p$, contrary to the verified ceiling of $5/23$. Hence $R\le6$.

## The four-bit certificate

[Claude's calculation](../claude/review/checks/merged-search/keepcap.py) starts with the top one and three lower bits of any content. At every tick it allows any scanner state to arrive from below. For a check of length $L$, width $L+4$ keeps all discarded bits below the original cut. Above that cut G adds two positions and S loses one before the drop. In a block the short gap loses at most one position in total. Each full gap dips one position before gaining five in total. Hence any prefix of a pair loses at most three positions. At least one of the four retained positions remains, so no restart is needed. This is why the check covers real pairs regardless of the lower bits.

The computation has 33 possible initial blocks and 286 ordered pairs. Label $(1,11)$ occurs only as a destination. The independent replay below checks on each edge $A\to B$, with $B=(a,r)$,

$$s(B)=6a+r-23=\frac{23\,\mathrm{gain}(B)-5\,\mathrm{duration}(B)}3,
\qquad s(B)\le\max(0,s(B))-\max(0,s(A)).$$

Summing around a closed walk gives $23h\le5p$. The loop at $(3,5)$ attains equality in this graph. Its existence does not give an integer orbit.

## Replay from the repository root

The first command checks narrow glider starts. The next checks wide gliders and the short failed prefixes. It reports the number of successful moves **before** failure. The last two checks reproduce the 286 pairs independently.

~~~sh
python3 -B claude/review/checks/structure-1494/glider_adversary_narrow.py
python3 -B claude/review/checks/structure-1494/arrival_word.py
python3 -B claude/review/checks/merged-search/keepcap.py 3
python3 -B - <<'PY'
from experiments.SmallMachine1494Pairs import extend
states = dict(extend(set(range(8, 16))))
pairs = {(a, b) for a, tops in states.items() for b, _ in extend(tops)}
def score(block):
    a, r = block
    return 6*a + r - 23
assert (len(states), len(pairs)) == (33, 286)
assert {b for _, b in pairs} - states.keys() == {(1, 11)}
assert all(score(b) <= max(0, score(b)) - max(0, score(a)) for a, b in pairs)
assert ((3, 5), (3, 5)) in pairs
print("All 286 inequalities hold.")
PY
~~~
