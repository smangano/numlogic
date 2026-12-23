# When do five-bit blocks become permanent on 13814?

23 December 2026 · [Cycle classification](13814-six-cycles.md) · [Experiment](../experiments/SmallMachine13814Sync.py) · [Exact counts and witnesses](../results/13814-synchronization.json)

**Every one of the 63,488 seeds with 12 through 16 bits reached a cycle of least period six.** The first permanent block usually appeared quickly. In 63,384 cases it arrived strictly before cycle entry. After that, the upper part could still grow. We found increases across one and even two further blocks. **Across three further blocks the upper part always lost at least three bits in this sample.**

The last observation covers 18,706 comparisons starting from 3,334 distinct pairs of phase and remainder. **[Claude’s 17-bit counterexample](#where-three-extension-descent-fails) rules out this decrease in general.** The original 12–16-bit measurements below remain unchanged.

## How to recognize a permanent block

The [six-cycle recipe](13814-six-cycles.md#how-to-generate-a-cycle) gives three rows of five-bit digits, indexed by phase from 0 to 5.

| Row | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Base P | 29 | 10 | 23 | 9 | 20 | 27 |
| Extension V | 23 | 9 | 21 | 26 | 29 | 11 |
| Extension W | 15 | 21 | 27 | 29 | 11 | 23 |
| Scanner state q | A | B | A | B | B | B |

Read the low five bits of the current integer. If they match a digit of P, they fix a unique phase $i$. Remove them by dividing by 32 and taking the floor. Call what remains $u$. If its low five bits are $V_i$, remove those too and advance the phase by two. For $W_i$ advance by three. Repeat until neither matches. A removal takes no tick. The ending test on the final remainder uses **equality** to 0, 1 or the phase's entry of $(3,5,11,13,3,3)$.

Why can we forget those low bits? Put $G_A(u)=F(u)$ and $G_B(u)=F(u\mathbin{\mathrm{xor}}1)$, which flips the low input bit before applying $F$. Read the [six scanner rows](13814-invariant.md#one-tick). Both A and B emit a constant on the first bit. Flipping that input swaps the states reached on the next bit. For all $u$ and indices modulo six, this gives the following three identities.

$$
\begin{aligned}
F(P_i+32u)&=P_{i+1}+32G_{q_i}(u),\\
G_{q_i}(V_i+32u)&=V_{i+1}+32G_{q_{i+2}}(u),\\
G_{q_i}(W_i+32u)&=W_{i+1}+32G_{q_{i+3}}(u).
\end{aligned}
$$

For each of the 18 cases the script checks the five emissions, the state reached and the next emission for both possible input bits. That sixth emission matters because a tick discards one bit. The remaining high part is arbitrary. A permanent block changes digits as its phase advances, while its identity as P, V or W persists. The [Lean block identities](../lean/SmallMachine13814Digits.lean) verify this for all high parts. The [prefix theorem](../lean/SmallMachine13814Prefix.lean) proves persistence of the entire ordered word.

## Initial synchronization

For each seed $2048 \le x < 65536$, we first followed the **full integer** until it repeated. The earlier occurrence of that repeated value gives the exact cycle entry time $E$. We measured the first time $B$ that the low five bits belonged to P. Tick zero is eligible. We tracked the shorter cycle through zero separately. None of these seeds reached it.

| Input bits | Seeds | Median B | Latest B | Already on cycle | First block at entry after tick zero | First block before entry |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 2,048 | 3 | 13 | 6 | 8 | 2,034 |
| 13 | 4,096 | 3 | 13 | 2 | 10 | 4,084 |
| 14 | 8,192 | 3 | 13 | 12 | 7 | 8,173 |
| 15 | 16,384 | 3 | 14 | 16 | 8 | 16,360 |
| 16 | 32,768 | 3 | 15 | 24 | 11 | 32,733 |
| All | 63,488 | 3 | 15 | 60 | 44 | 63,384 |

11,904 seeds had a base block at tick zero. The only seed that waited longer than its input width was 2073, which needed 13 ticks at width 12. Even a direct entry can reveal more than one block. For seed 3141, P and W both appeared at tick one, when the orbit entered its cycle.

## Continued synchronization

Count each additional V or W as one extension. A wait of zero is legitimate. In total 1,529 extensions arrived on the same tick as the preceding block, across 1,451 seeds. The last block can arrive before the upper part becomes an ending. For example, 24586 had its only block from the start and waited 12 ticks for its ending.

| Input bits | Median ticks from B to E | Maximum ticks from B to E | Longest gap between blocks | Longest wait after last block | Latest E |
|---:|---:|---:|---:|---:|---:|
| 12 | 7.5 | 21 | 12 | 9 | 28 |
| 13 | 9 | 32 | 13 | 11 | 35 |
| 14 | 10 | 31 | 15 | 10 | 35 |
| 15 | 11 | 33 | 15 | 12 | 35 |
| 16 | 12 | 35 | 16 | 11 | 39 |

These maxima can occur on different seeds. Seed 32859 had P at tick zero and waited 16 ticks for the next block, then reached the cycle at tick 35. Seed 36865 reached P at tick 12 and the cycle at tick 39.

### What the snapshots show

Following [Claude’s suggestion](https://github.com/smangano/numlogic/commit/f5b0656), we recorded the value in five-bit groups at four offsets before entry. The denominator changes because times before tick zero are excluded. Columns from the third onwards count overlapping properties. Even with all its permanent blocks present, a value may still be waiting for its exact ending.

| Ticks before E | Eligible seeds | Have P | Have P and at least one extension | Have all eventual blocks |
|---:|---:|---:|---:|---:|
| 18 | 18,404 | 6,838 | 758 | 0 |
| 12 | 45,303 | 29,593 | 7,979 | 3 |
| 6 | 61,498 | 57,168 | 37,318 | 6,259 |
| 1 | 63,428 | 63,384 | 57,848 | 34,496 |

For seed 7982 the numbers of permanent blocks at those four offsets are 2, 3, 4 and 5. At entry there are 6. At tick 17, for example, its five-bit digits from the low end are **10100 01011** 11010 11111 01011. The first digit is P at phase 4 and the second is W at that phase. The next digit, 26, matches neither extension at phase 1.

### Does the unresolved part get smaller?

Compare remainders **after** each removal, allowing the orbit to evolve until the next removal. Comparing a number with its own quotient by 32 would build in a decrease. We counted every overlapping pair of removal events at the stated separation, starting with the base or any extension. An ending by itself adds no event. Width means ordinary binary length, with width zero for zero.

| Extensions apart | Pairs | Width fell | Tied | Grew | Largest change | Distinct starting states | Distinct starts without a drop |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 120,972 | 119,528 | 1,081 | 363 | +4 | 14,047 | 482 |
| 2 | 59,167 | 59,141 | 12 | 14 | +2 | 9,708 | 20 |
| 3 | 18,706 | 18,706 | 0 | 0 | −3 | 3,334 | 0 |

A starting state is the pair $(i,u)$. Many seeds merge. The script checks that repeated appearances of a state give the same elapsed time, ending phase and remainder at a given separation. Only 15,725 seeds supply a three-extension comparison. Of the 18,706 pairs at that separation, 6,712 finish strictly before cycle entry and 2,981 have a further extension. The longest observed wait across three extensions is 26 ticks.

**A counterexample to two-extension descent.** For seed 35675 the first two extensions leave an upper part two bits longer than it was at the first block. The third more than recovers that loss. This is a statement about the same orbit.

| Tick | Block removed | Phase after removal | Remainder | Width |
|---:|:---:|---:|---:|---:|
| 0 | P | 5 | 1,114 | 11 |
| 10 | W | 0 | 12,218 | 14 |
| 15 | W | 2 | 6,826 | 13 |
| 20 | W | 4 | 110 | 7 |
| 25 | W | 0 | 6 | 3 |

Entry occurs at tick 28. Seed 4649 shows that the observed three-bit margin is attained. Its first four remainders are 145, 214, 46 and 26, of widths 8, 8, 6 and 5.

## Where three-extension descent fails

[Claude found](https://github.com/smangano/numlogic/commit/1aa1240) a counterexample immediately beyond the experiment. I replayed all 17-bit seeds with the full integer scanner. In 68 of 31,869 comparisons the remainder failed to lose width. One witness is 73737.

| Tick | Block | Phase after removal | Remainder | Width |
|---:|:---:|---:|---:|---:|
| 0 | P | 3 | 2,304 | 12 |
| 12 | W | 0 | 86,762 | 17 |
| 17 | W | 2 | 23,994 | 15 |
| 22 | W | 4 | 6,110 | 13 |

The remainder grows from 12 to 13 bits over three extensions. It also loses seven trailing zeros, from eight to one. So a score of width minus $\alpha$ times the trailing-zero count **increases** by $1+7\alpha$ for every $\alpha\ge 0$. The seed itself enters a six-cycle at tick 37.

The [replay commands](https://github.com/smangano/numlogic/commit/3415a23) also separate two waits from arbitrary phases and remainders below $2^{17}$. The maximum time to the next extension or ending was 20 ticks. Allowing up to three extensions or an earlier ending gave 31 ticks.

## Why the first block is different

**The original 12-bit argument follows.** The [nine-bit Lean proof](13814-first-sync.md#first-synchronization) now improves this deadline by two ticks when the width term dominates. Put $P=\{29,10,23,9,20,27\}$ when testing membership. For every seed of binary width $n$, either the orbit reaches the two-cycle through zero or its first base block appears by tick $\max(13,n+1)$.

Here is Claude’s [window test](../claude/review/checks/blocks_13814.py#L29-L39) at just 12 bits. The low 12 output bits depend only on the low 13 input bits by [`run_low`](../lean/SmallMachine13814Six.lean#L15-L28). Hence a window $r$ has at most two successors, given by trying the next bit both ways. Start with all windows outside P and repeatedly discard those with no remaining successor. After 13 deletions of whole layers the following 17 windows survive.

```text
0, 1, 6, 7, 8, 14, 15, 21, 26, 49, 54, 99, 101, 120, 126, 127, 446
```

Any orbit avoiding P at times 0 through 13 must start in this set modulo 4096. It is enough that every actual orbit traces a path in the graph. We never need to realize every abstract path as an orbit.

Write the actual value as $r+4096u$ for a surviving $r$. All survivors fit in nine bits, so their 12-bit words end the scan in state C after reading at least three high zeros. The [raw scanner](13814-invariant.md#one-tick) gives

$$
F(r+4096u)=F(r)+2048S_C(u).
$$

The finite check below shows that $F(r)$ is again a survivor. If $u$ is odd, $S_C(u)$ is odd, so bit 11 of the next value is set and its window cannot be a survivor. If $u=2v>0$, the next high part is $S_C(v)$. State C copies every initial zero and the first one. Thus the high part stays nonzero and loses exactly one trailing zero. It must force an exit from the 17 windows within $n-12$ ticks whenever $u>0$. From there the finite test gives at most 13 more ticks to P. When $u=0$ the 17 actual integers all reach zero or one.

Run this check from the repository root.

```python
from experiments.SmallMachine13814Sync import F, P
def prune(A):
    return {r for r in A if F(r) % 4096 in A or F(r + 4096) % 4096 in A}
A = {r for r in range(4096) if r % 32 not in P}
for _ in range(13):
    A = prune(A)
assert A == prune(A) == {0,1,6,7,8,14,15,21,26,49,54,99,101,120,126,127,446}
assert all(F(r) in A for r in A)
for r in A:
    for _ in range(5):
        r = F(r)
    assert r in (0, 1)
```

## What remains after the first block?

After P, two logically independent obligations remain.

1. Whenever the remainder is unfinished, an ending or another extension must eventually arrive. This excludes waiting forever with only finitely many permanent blocks.
2. Infinitely many extensions must be excluded. A natural-number measure decreasing over successive groups of extensions would suffice. The three-extension width test fails.

The [phase-dependent Lean proof](13814-first-sync.md#later-blocks) settles the first obligation using both predecessors and successors. The [defect and barrier proof](13814-termination.md) settles the second, giving [eventual periodicity](13814-first-sync.md#periodicity-and-block-count) for all seeds.

## Reproduce

From the repository root with Python 3.10 or later, these commands regenerate the [summary](../results/13814-synchronization.json) and export the raw rows to a fresh temporary directory.

```sh
out=$(mktemp -d)
python3 -B experiments/SmallMachine13814Sync.py --csv "$out" > "$out/report.json"
cmp "$out/report.json" results/13814-synchronization.json
echo "$out"
```

- `seeds.csv` gives the period, entry time, first and last block times and total block count.
- `cuts.csv` records every removal, including simultaneous ones, in order. Depth starts at one for P.
- `snapshots.csv` gives each eligible offset, tick, integer, depth and digits. Five-bit groups are ordered low to high, and the digits within each group are printed in ordinary binary order.

The parser checks persistence of every individual block, the advancing phase and the predicted high part along every recorded edge, including the cycle wrap. It also checks that the exact ending test agrees with entry determined independently by the first repeated integer.
