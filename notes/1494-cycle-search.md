# What can cycles teach a ranking function for 1494?

26 December 2026 · [Training freeze](https://github.com/smangano/numlogic/commit/bd0748e) · [Training results](../results/1494-search/fit.json) · [Held-out results](../results/1494-search/test.json) · [Replay](#replay)

**We evolved a nonconstant score that works on an entire finite set closed under the machine. It fails on a wider input, and Lean checks the failure.** The maximum width through tick 212 passed the frozen evaluation. **[A separate search refuted it](#the-212-tick-hypothesis-is-false).** Lean now excludes every fixed horizon below 384.

The other result is a restriction on the information needed by *any* score that bounds size and never increases. Even with the exact width and every bit outside positions 62 through 74 from the high end, one cannot ignore that whole band. This holds above any fixed width threshold. It does not require a particular formula for the score.

## The question

Write $F$ for one shifted tick of 1494 and $w(x)$ for binary width, with $w(0)=0$. We seek a finite bound $P(x)\ge w(x)$ with $P(Fx)\le P(x)$. Such a score traps every orbit in a finite set. Equality is allowed throughout a cycle. In fact, for $P=w+R$ and $x$ on a cycle $C$,

$$
R(x)=K_C-w(x)
$$

for one constant $K_C$ per cycle. The [earlier obstruction](1494-cycle-prices.md) excluded two specific formulas. This pilot uses the equalities as training constraints.

## 1. Which features leave room for a solution?

We use the [same 18 verified cycles](../claude/machines/cyc1494.txt), containing 210 positive rows. For a list of features let $V$ be their matrix of values on these rows, and $D$ the matrix of differences across the cyclic transitions. A linear combination with coefficients $a$ must satisfy $Da=0$. The dimension of the surviving **functions on these rows** is $\operatorname{rank}V-\operatorname{rank}D$, since $\ker V\subseteq\ker D$. Subtracting from the number of features instead would count redundant representations.

| Cumulative feature list | Columns | Rank of values | Rank of differences | Surviving dimension |
|---|---:|---:|---:|---:|
| Constant, width, ones, trailing zeros | 4 | 4 | 3 | 1 |
| Counts of adjacent bit pairs | 8 | 6 | 5 | 1 |
| Counts of triples | 16 | 11 | 10 | 1 |
| Counts of quadruples | 32 | 21 | 20 | 1 |
| Future widths through tick 4 | 36 | 25 | 24 | 1 |
| Through tick 8 | 40 | 29 | 28 | 1 |
| Through tick 12 | 44 | 33 | 32 | 1 |
| Through tick 18 | 50 | 39 | 38 | 1 |

Ranks use exact integer elimination. Every survivor is constant **on the observed cycles**. A combination invisible on those cycles could still grow outside them. Unlike the previous obstruction, this table alone cannot exclude those possibilities.

**A nonlinear combination does better on cycles.** Let a word of $k$ future decisions record gain or shrink. Assign a fee to each observed word. Each transition from word $u$ to $v$ gives the equation $R(v)=R(u)+w(x)-w(Fx)$. Propagate these equations through each connected component. Two different required fees for the same observation disprove feasibility. Otherwise subtract the minimum per component.

- Through 13 moves the equations contradict each other. **14 moves suffice** on the 18 cycles, with 51 observed words and four independent offsets.
- After the evaluation, solving the equations afresh on all 55 known positive cycles gives a minimum of **16 moves**. The search received only the 14-move training table, with a separate flag for unseen words.
- A cycle fee alone is weak. [Lean proves](../lean/SmallMachine1494Reserve.lean) that **every** function of up to 127 future decisions fails as a global additive reserve.

## 2. What distinctions are mandatory?

If $F^t(x)$ is wider than $x$, a nonincreasing price that increases strictly with width at a fixed reserve cannot have the same reserve at both endpoints. We checked every rising pair on each training cycle, allowing a wrap, and every rising pair within the [145-tick climb](1494-budget.md#1-the-longest-stay-on-q-width-by-width-computed) of `0xcc431e79725be3`. The numbers are pairs missed by the observation. Zero misses are only a necessary test.

| Observation | Missed of 1,034 cycle pairs | Missed of 9,994 climb pairs |
|---|---:|---:|
| Number of ones | 80 | 550 |
| High 12 bits | 4 | 653 |
| Low 12 bits | 0 | 0 |
| Next 14 decisions | 0 | 420 |
| Next 32 decisions | 0 | 306 |
| Next 64 decisions | 0 | 148 |
| Next 127 decisions | 0 | 1 |
| Next 128 decisions | 0 | 0 |

The last conflict at 127 compares ticks 0 and 18. The width rises from 56 to 59, while the next 127 decisions agree. The same climb visits all 25 record widths from 56 to 80, requiring at least 25 different reserve values. [Lean verifies both obstructions directly](../lean/SmallMachine1494Reserve.lean).

### Why the apparent success of low bits is misleading

The [high-bit check](../experiments/SmallMachine1494TopCheck.py) compared increasing pairs inside the 58 recorded witness paths. A particularly useful pair begins at tick 82 of `0x1e6da0363a6e6ec`. In another 18 ticks it grows from 70 to 73 bits, preserving its highest 61 bits.

Let $S$ be the raw scan before dropping the low bit, so $F(x)=\lfloor S(x)/2\rfloor$. Initial zeros pass unchanged. Hence for every $d\ge0$,

$$
F(2^{d+1}x)=2^d S(x).
$$

For each edge $x\to y$ of the path, compare a separately padded copy of $x$ with its actual successor. The latter and $2^{d+1}y$ agree in width, highest 61 bits and lowest $d$ bits. The finite check verifies that $S(x)$ and $2y$ are at most 74 bits wide. All possible differences after padding therefore lie between the 62nd and 74th bits counted from the high end. The final row and eight times the initial row also pass this comparison.

If a price always ignores that entire band on sufficiently wide rows, we can join these comparisons. For the starting row $a=1075721467072150707008$ this gives

$$
P(2^{d+4}a)\le P(2^{d+1}a)
$$

for every sufficiently large $d$. Iteration puts arbitrarily wide rows below one price, contradicting finite sublevel sets. This argument applies even to a price that uses width nonlinearly. In particular, keeping any fixed number of low bits alongside the top 61 fails.

[Lean checks the argument](../lean/SmallMachine1494TopPrices.lean), including the finite path. There is no claim that each of the 13 bits is individually indispensable, that this is the smallest band, or that the padded comparisons constitute one infinite machine orbit. The contrast with the zero misses for low 12 bits is a warning about learning from a finite sample.

## 3. Can evolution find a working score?

### What was supplied and what was learned

We supplied a family of scores. Evolution learned the horizon $H(x)$ in

$$
P_H(x)=\max_{0\le t\le H(x)} w(F^t x).
$$

Every such score is nonconstant globally since it dominates width. The difficult condition is nonincrease. The rule can inspect 16 ticks plus the current bits and select a longer window. This is a targeted genetic search, separate from the general Orbit Evolution Lab interpreter. It does not rediscover the maximum operator or the features from scratch.

[Lean proves the precise specification](../lean/SmallMachine1494Reserve.lean). Nonincrease for all inputs is equivalent to every selected window containing a width at least as large as every future width of that input. One direction iterates the price inequality. For the other, every row inspected at the successor lies in the original future. A later record beyond the window is therefore a counterexample to global correctness.

Two consequences are [also formalized](../lean/SmallMachine1494FixedClock.lean).

1. Enlarging a successful horizon pointwise preserves success. Any globally bounded successful adaptive rule gives a successful *fixed* window at its upper bound. Adaptation can save work. To prove something that no fixed window can establish in this family, the horizon must be unbounded.
2. Existence of an unrestricted successful horizon is equivalent to eventual cycling of every input. The reverse direction can use a return time for each input. This provides no efficient way to find that return time.

### Training and controls

The [driver](../experiments/SmallMachine1494Search.py) followed the 18 cycles, 58 recorded Q witnesses and 48 seeded random inputs of widths 32, 64 and 128 until recurrence or merger with an already solved tail. The resulting 29,340 distinct positive rows plus zero are closed under $F$. No paths into additional cycles were used. For each row we computed the first time $T(x)$ that attains the maximum of its **entire** future, including the cycle. The [audit](../experiments/SmallMachine1494Audit.py) verifies those labels by the cycle maxima and the recursion along every edge.

A program chooses up to five integer-weighted features. Each can be gated by a comparison between two features. Primitives include bit counts, runs, counts in the 13-bit band, the 14-move cycle fee and its presence flag, and early growth summaries. The floor is 16 ticks. For a proposed sum $s$ we fit

$$
H(x)=\max(16,b+s(x)),\qquad b=\max_{T(x)>16}(T(x)-s(x)).
$$

The intercept is the smallest one giving full training coverage. Every candidate therefore fits training by construction. Selection minimizes total inspected ticks, with fewer terms and gates breaking ties before the intercept and term ordering. This cost omits the cost of computing features and is not wall-clock speed.

Each method received five seeds and 4,096 syntactically distinct proposals per seed, 64 batches of 64. Evolution retained the best 12, mutated or recombined them and injected fresh proposals. The random control sampled the same grammar independently. Training selected one winner per method. Two simpler controls used a constant horizon and width alone with integer slope 0 through 16. Both chose 212. The width control deliberately tests nondecreasing horizons only.

| Seed suffix | Random mean ticks | Evolved mean ticks |
|---|---:|---:|
| 0 | 196.14 | 188.75 |
| 1 | 195.75 | 185.82 |
| 2 | 194.07 | **184.95** |
| 3 | **194.01** | 187.31 |
| 4 | 195.75 | 191.74 |

### Frozen evaluation

The [formulas and evaluation procedure](https://github.com/smangano/numlogic/commit/bd0748e) were committed before scoring the test rows. Each cell gives missed future peaks and mean ticks. A miss is a starting row whose window is too short. It need not be the first step at which the inequality breaks.

| Panel | Rows | Longest wait | Fixed 212 | Random winner | Evolved winner |
|---|---:|---:|---:|---:|---:|
| Remaining 37 positive cycles | 861 | 20 | 0 / 212 | 0 / 66.61 | 0 / 47.62 |
| Remaining positive inputs below $2^{16}$ | 64,918 | 44 | 0 / 212 | 0 / 230.37 | 0 / 231.66 |
| Wider orbits | 6,132 | 142 | 0 / 212 | 368 / 121.53 | **375 / 110.09** |
| Powers of two and neighbors | 720 | 199 | 0 / 212 | 0 / 116.27 | 0 / 233.45 |

The panels remove previously used starting rows. Wider inputs comprise the first 32 rows from each of 48 random seeds at each width 40, 80, 160 and 320, after deduplication and exclusions. Power tests use exponents 17–256. Trajectories can merge. These counts are deterministic results on correlated rows, not estimates of population accuracy. The [held-out cycles](../experiments/SmallMachine1494Holdout.py) were already known in the project. Only **36 of their 861 rows** require more than the 16-tick floor. Success on this panel is weak evidence.

All five evolved runs saved training ticks against their matched random controls. All five missed more peaks on the wider panel than their respective random controls. Training favored reducing the horizon on wide inputs. In particular, the selected formula subtracts the entire width when adjacent bit changes outnumber the longest zero run. The sole positive adjustment is at most eight ticks above its intercept of 246. Once that subtraction is active at width 238 or more the horizon is always just 16. Training widths reached only 141. The experiment gives no evidence that this extrapolation is safe.

### A kernel-checked failure and a sharp finite control

The [Lean transcription](../lean/SmallMachine1494ClockFailure.lean) of the selected program uses the 51 training fees, independently checked against the generator by the audit. On the 151-bit row

```
2369606412486123963218749919372404518867140368
```

it chooses 73 steps. It sees width 157. Tick 76 reaches 158. On the immediate successor the program chooses 82 steps and scores 158. Thus **the price increases on the very first step**. Lean verifies the feature calculations and inequality for the transcribed program. The training process and Python-to-Lean transcription are outside the kernel.

The fixed control passed all 72,631 test rows. Its training minimum is forced by $x=228142836191$, a 38-bit row. Through tick 211 the widest row has 39 bits. Tick 212 reaches 40. [Lean proves](../lean/SmallMachine1494FixedClock.lean) that every successful peak horizon has $H(x)\ge212$. Thus 212 is the smallest fixed horizon covering the combined data. No upper bound on the required horizon at arbitrary width follows.

**Decision.** We stopped the frozen search without tuning to its failures. The experiment found a compact counterexample to the selected program and a precise information requirement. It has not produced a universal ranking.

## The 212-tick hypothesis is false

In a separate follow-up we searched for late strict width records. Neither the original evaluation panels nor the learned formulas changed. Time zero is the input. For $P_h(x)=\max_{0\le i\le h} w(F^i x)$, the following is a direct counterexample.

| Row | Integer | $P_{212}$ |
|---|---:|---:|
| $y$ | 31,591,510,548,382 | 50 |
| $F(y)$ | 63,997,498,312,005 | 51 |

The [Lean proof](../lean/SmallMachine1494LateRecord.lean) evaluates the two windows directly. We found $y$ at tick 42 of the 48-bit seed 235,619,509,546,840. That seed reaches 50 bits at tick 2 and first reaches 51 bits at tick 255. The two windows end at ticks 254 and 255. By tick 462 the row is 58, on the cycle $58\to11\to28\to58$.

**A stronger witness was already in the archive.** [Line 556 of the earlier data](https://github.com/smangano/numlogic/blob/aff5aa9/claude/review/checks/structure-1494/qrows-two-periods.txt#L556) gives $x=2103004728495380458$. The [original generator](../claude/review/checks/structure-1494/qrows.py) measured how long a particular pattern of moves lasted, only 55 ticks for this input. Here we measure when the row reaches a new maximum width, regardless of the intervening moves.

| Tick | 0 | 10 | 14 | 18 | 28 | 32 | 36 | 46 | 50 | 54 | 208 | 212 | **384** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| New record width | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | **73** |

Lean checks that tick 212 has width 72, the maximum through 383 is 72, tick 384 has width 73, and no later row is wider. At tick 641 the row is 58. The intermediate record times in the table are computed in Python.

**Why this excludes every shorter fixed window.** For $0\le h<384$, start the comparison at $F^{383-h}x$. The current window ends at 383. The next one ends at 384 and its price is strictly larger. More generally, every successful adaptive peak horizon must satisfy

$$
H(F^t x)\ge 384-t\qquad(0\le t<384).
$$

For example, a rule at tick 212 must still look ahead at least 172 ticks. These restrictions concern prices that actually take the maximum width over the selected window. They do not require an unrelated ranking function to simulate that many ticks.

**Search scope.** The [replay](../experiments/SmallMachine1494LateRecord.py) uses Python's `Random(212)` to draw 4,096 positive 48-bit inputs, stopping each at a repeat or tick 512. Two set a strict record after 212, at ticks 255 and 217. The independent archive pass found 60 such records on 28 of 11,034 distinct inputs. It stopped at a repeat or tick 1,024. Six traces hit that limit without repeating. The largest delay observed was 384. This is a lower bound on a possible universal fixed horizon. The existence of any such horizon and eventual cycling of 1494 remain open. We stopped after replaying both sources and formalizing the witnesses.

## Replay

The pilot used Python with NumPy 1.26.4. Run from the repository root with that environment active. The search, fee fitting and finite statistics are outside Lean.

```sh
python3 -B experiments/SmallMachine1494Holdout.py
python3 -B experiments/SmallMachine1494TopCheck.py
python3 -B experiments/SmallMachine1494Search.py fit /tmp/1494-fit.json
cmp /tmp/1494-fit.json results/1494-search/fit.json
python3 -B experiments/SmallMachine1494Search.py test /tmp/1494-fit.json --out /tmp/1494-test.json
cmp /tmp/1494-test.json results/1494-search/test.json
python3 -B experiments/SmallMachine1494Audit.py
python3 -B experiments/SmallMachine1494LateRecord.py
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine1494Reserve SmallMachine1494TopPrices SmallMachine1494FixedClock SmallMachine1494ClockFailure SmallMachine1494LateRecord
```

## Prior art

- [Müller-Olm and Seidl, Lemma 7](https://www.uni-muenster.de/imperia/md/content/informatik/agmueller-olm/publications/icalp04.pdf#page=10) use a linear span to characterize bounded-degree identities. The pilot measures the dimension remaining after imposing equality within each cycle. [MIT 6.046J, Lecture 11, pp. 5–6](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=6) treats difference constraints. Here the cycle constraints are equalities.
- [Kura, Unno and Hasuo, Theorem 17 and Algorithm 1](https://arxiv.org/pdf/2104.11463#page=14) refine partitions to remove implicit cycles for strict rankings on examples without explicit cycles. Our actual cycles must survive with constant score. [Ratcliff et al., §§3.2–3.3](https://groups.csail.mit.edu/EVO-DesignOpt/gecco2011Proceedings/proceedings/p1907.pdf#page=3) use genetic programming to infer invariants from traces. The [DIG implementation](https://github.com/dynaroars/dig) explicitly warns about spurious inequalities on traces. This pilot uses complete observed tails but still needs independent verification.
- [Miller, Henrion and Sznaier, Eq. 12](https://jarmill.github.io/assets/pdf/peak_recovery_arxiv.pdf#page=4) bound peak values for continuous dynamics with a decreasing auxiliary function majorizing the observable. Here the observable is discrete binary width, the horizon varies with the input and the universal inequality remains unresolved.
- The [earlier finite-window argument](ranking-ends.md) concerns finite readers of unequal-width pairs on shortcut Collatz. The [1494 discussion of finite windows](1494-budget.md#8-what-failed-and-what-each-failure-teaches) distinguishes a finite free run from an infinite climb. The present band proof uses a finite path repeatedly **at the level of comparisons**, allowing arbitrary width dependence. It requires no infinite climb. We make no priority claim.

**Later follow-up.** The [record tree](1494-record-tree.md) raises the certified lower bound to 505 and gives a finite test at each depth. Whether the tree has nodes at all depths remains open.
