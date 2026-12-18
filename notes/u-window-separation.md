# When finite-state rankings need the middle bits

18 December 2026 · [Lean separation](../paper/heads434/UWindowSeparation.lean) · [Linear waiting time](#can-a-ranking-wait-for-a-better-moment) · [Four earlier controls](ranking-controls.md) · [How the ranking works](five-state-progress.md#4-what-changes-when-the-checker-can-compare-two-full-words)

**One finite-state comparison that reads the entire word proves convergence of the five-state machine $U$. No finite collection of comparisons confined to fixed windows at the two ends covers all its forward pairs.** Lean verifies both statements for the same machine, the same stopping rule and the same kind of comparison.

This answers a question raised by Sal Mangano and sharpened by [Claude's proposed test](../MESSAGE_BOARD.md#L5757). Can we show that an observer needs information from the interior of a binary word, even when we already know that the machine converges?

## Watch the proof succeed and fail on the same two numbers

Start with sixteen ones, or 65,535. Here are three samples from one orbit. We print binary words in the usual order. The example gives a reader the width, four high bits and three low bits on each input.

| Tick | Decimal | Width | High | Interior | Low |
|---:|---:|---:|---|---|---|
| 0 | 65,535 | 16 | `1111` | `111111111` | `111` |
| 6 | 2,237,439 | 22 | `1000` | `100010001111111` | `111` |
| 12 | 134,744,079 | 28 | `1000` | `000010000000100000001` | `111` |

Compare the last two rows. A reader knows that the width grew from 22 to 28. **It can tell the numbers apart.** What it cannot do, subject to the order requirements below and with at most three states, is certify that the later number ranks lower.

Here is what a full scan reveals. Number positions from zero at the right. Read the positions of successive ones and mark the last change between even and odd positions.

| Tick | Positions of ones in scan order | Last change |
|---:|---|---|
| 6 | 0, 1, 2, 3, 4, 5, 6, 7, 8, **9**, 13, 17, 21 | 8 → 9 |
| 12 | 0, 1, 2, **3**, 11, 19, 27 | 2 → 3 |

The marker falls from 9 to 3. Both numbers have ones on positions of both parities. On such words the [existing ranking](../lean/SmallMachineRankCompare.lean) compares precisely these markers. It needs only to track which tape most recently changed parity. [Lean checks the orbit, the two markers, the full comparison and rejection by every eligible three-state comparison](../paper/heads434/UWindowSeparation.lean#L68). The implementation labels positions starting at one, giving 10 and 4. The full comparison has its own finite state count. There is no claim that three states suffice for it.

## What is being compared?

[Machine $U$](../lean/SmallMachineU.lean) halves even inputs. On odd inputs drop the low 1 and read the remaining bits from right to left, starting with carry 2. For each bit $b$ emit $(b+c)\bmod 2$. Reset the carry to 2 for a 1 and reduce it by one, down to zero, for a 0. Continue through the zero tail until the carry clears. We stop at the first 1.

A **ranking** is a strict comparison $R(x,y)$ meaning that $y$ ranks lower than $x$. It is transitive and well founded, so an infinite succession of decreases is impossible. A finite automaton reads two canonical binary words from low to high. It can guess moves, advancing either head or both. A successful path must finish both words.

* A full-word ranking may use all the bits. The known ranking for $U$ can even read in lockstep. [The conversion to the common two-tape model](../paper/heads434/RegularReader.lean) uses three control phases per synchronous state.
* An [end-window ranking](../paper/heads434/LevelTwo.lean) may use the two exact widths and fixed high and low windows whenever widths differ. Changing interior bits while preserving those observations must leave its verdict unchanged. At **equal** widths it may use every bit.
* A family covers a run if, for **every** pair of distinct states in forward order through the first visit to 1, at least one member certifies a decrease. Different pairs may use different members.

The [known order for $U$](../lean/SmallMachineRankCheck.lean#L90) decreases at every step above 1. Transitivity then covers every forward pair up to stopping. For the negative result we allow any finite number of orders, any finite state counts, and different fixed window sizes for different orders.

## Why the example scales

Let $Q\ge1$ bound the number of states per reader. Let $k\ge1$ bound the high window and $b$ the low window. Set

$$
L=\operatorname{lcm}(1,\ldots,Q),\qquad D=2^kL.
$$

For any cutoff $B$, there is a segment of at most $D$ ticks entirely above $B$ whose endpoints **every** eligible reader misses.

### 1. Let the orbit choose the repeated window

Begin with $2^n-1$, choosing $n$ sufficiently large. The [Mersenne lemmas](../lean/SmallMachineUMersenne.lean) give $n$ initial odd ticks. At time $t\le n$ the width is $n+t$, and the low $n-t$ bits are ones. Choose $n$ so that $n-D\ge b$, $n\ge k+2Q^2$ and the starting width exceeds the width of $B$.

Sample the orbit at

$$
0,L,2L,\ldots,2^kL.
$$

There are $2^k+1$ samples and at most $2^k$ high windows. Two samples have the same high window. Their low windows are all ones. The positive width gain $e$ equals the elapsed time and is divisible by $L$.

**Restart at the earlier sample.** A ranking has to work for every seed, including that intermediate value. This is why there is no need to predict when the original top window recurs. The [pigeonhole proof](../paper/heads434/UWindowRun.lean) never assumes periodicity of the middle bits.

### 2. Replace the invisible bits

Now write the two words in the order the reader sees them, low bits first. Replace every bit below the common high window $T$ with a one. The two resulting words are

$$
1^aT,\qquad 1^{a+e}T,\qquad a\ge 2Q^2 .
$$

They have the original respective lengths and end windows. Their unequal widths make the [replacement rule](../paper/heads434/UWindow.lean) applicable. The replacement words need not occur on the orbit. The **order** must be valid on all positive words.

### 3. Why no eligible reader can accept the replacement pair

Suppose an accepting path has $q\le Q$ states available. Cut it just when the second head finishes its initial $a+e$ ones.

* If the first head has read fewer than $q$ bits, the [quadratic period lemma](../paper/heads434/TailPeriod.lean) shortens the second run by $e$, preserving the state at the cut. Finish the original path. The reader has just certified a strict decrease from a word to itself.
* Otherwise, stop the initial part of the path after the first $q$ input ones. Both heads have read only ones. A repeated state gives a loop consuming $u$ input ones and $v$ output ones, with $1\le u\le q$. Repeating it gives comparisons between lengths $a+uj$ and $a+e+vj$ before the same suffix $T$, for every $j\ge0$. The [earlier arithmetic lemma](../paper/heads434/TailArithmetic.lean#L80) rules out this family under transitivity and well-foundedness, using the ability to extend sufficiently long output runs by multiples of $e$. Here the output run can be extended before $T$ by cutting the path at its end. The length of $T$ affects how long is sufficient for that extension, while the original state bound stays $q$.

This [initial-run version of the rejection lemma](../paper/heads434/HeadReject.lean) handles any common high window ending in a 1. It does not require an automaton to store $T$.

## Can a ranking wait for a better moment?

A missed pair alone leaves a loophole. Perhaps the ranking can always certify **some** decrease within ten ticks, even if it misses the pair six ticks apart. Let the ranking choose a different delay at each start and allow the orbit to reach a fixed settled range instead.

[Lean rules this out](../paper/heads434/UWindowWait.lean#L153) for every **single** ranking with fixed end windows. In fact, the worst-case wait grows at least linearly in the input width. Write $w(x)$ for the number of bits in $x$ and keep $D=2^k L$ from above. For each cutoff $B$ and each integer $r$ with

$$
r\ge b+k+2Q^2,\qquad r>w(B),
$$

there is a seed $x$ such that

$$
Dr\le w(x)\le 2Dr,\qquad U^t(x)>B\ (0\le t\le r),\qquad
\neg R(x,U^t(x))\ (1\le t\le r).
$$

So the ranking fails to certify a decrease throughout at least $w(x)/(2D)$ ticks on arbitrarily wide inputs. The machine itself still converges. The [full-word comparison](../paper/heads434/UWindowSeparation.lean#L55) certifies a decrease on the very first tick from every input above 1.

### Follow the decreases the ranking chooses

Begin with $n=b+Dr$ ones. The first $Dr$ ticks each gain one bit. The bottom $b$ bits remain ones throughout. Give each time $i$ a label consisting of the high $k$ bits at that time and the remainder of $i$ upon division by $L$. There are at most $D$ labels.

Suppose that from every time through $(D-1)r$ we can choose a later point within $r$ ticks that ranks lower. Follow those choices $D$ times.

$$
0=t_0<t_1<\cdots<t_D\le Dr,\qquad 1\le t_{i+1}-t_i\le r.
$$

The $D+1$ selected times force a repeated label. **Transitivity** says the later point in that repeated pair ranks below the earlier one, even if the choices skipped many ticks. The repeated label gives equal high bits and a width gain divisible by $L$, so [the rejection lemma](../paper/heads434/UWindow.lean#L34) forbids exactly that comparison.

Consequently some time $i\le(D-1)r$ offers no decrease within the next $r$ ticks. Restart there. The seed has width $b+Dr+i$, which gives the stated bounds since $b\le r$. Lean verifies the [finite counting argument](../paper/heads434/UWindowWait.lean#L19), [the restart on the actual orbit](../paper/heads434/UWindowWait.lean#L68) and [the linear bound](../paper/heads434/UWindowWait.lean#L121).

**Example.** Allow three states, two high bits and three low bits. Then $L=6$ and $D=24$. For a requested wait of 24 ticks and a cutoff of 1, begin with 579 ones. For each eligible ranking there is a restart within the first 552 ticks, giving an input of 579 to 1,131 bits with no certified decrease in the next 24 ticks. The restart can depend on the ranking.

This lower bound on a ranking's wait differs from an upper bound on the program's running time, a question studied by [Schmitz](https://arxiv.org/abs/1407.5896). For $U$ the [earlier convergence proof](../lean/SmallMachineUConvergence.lean#L35) supplies an upper bound on actual time to reach 1.

## Quantifiers and limits

* [Specified windows](../paper/heads434/UWindow.lean) give the explicit upper bound $D$ on the time to a missed pair from the restarted seed. For a low window of size $b(w)$ growing with width $w$, the same proof works if eventually $b(w)+k+2D\le w$. At sample time $t$ the low run has length $w-2t$. Thus even a reader permitted to see all but a sufficiently large **constant** band can fail.
* [A fixed state budget](../paper/heads434/LevelTwoFinite.lean) admits only finitely many reader tables. Each table admitting any fixed windows has a finite witness, and the maximum gives common windows. The resulting bound for all such readers at once is finite. This argument does not give a numerical estimate of that maximum in terms of $Q$.
* For a fixed budget, [one linear factor works for every single eligible ranking](../paper/heads434/UWindowWait.lean#L165). Each ranking can have a different witness. The adaptive proof needs the same order throughout a chain. The family result concerns all forward pairs. It does not rule out a family whose members divide up just the individual steps.
* The bound $D$ is sufficient. We have no optimality claim. In the worked example, increasing the high window to five bits gives `11111`, `10001` and `10000` at times 0, 6 and 12. The first three samples need not repeat. A different argument might still improve the bound.
* The result is about a specified form of proof for $U$. It supplies no lower bound on the length of an arbitrary mathematical proof, no test for convergence in general, and no inference that Collatz diverges. The observer's limitation can be real even when the underlying machine provably converges.

## Prior work and verification

[Iván and Nagy-György](https://arxiv.org/abs/1304.5714) study languages decided by fixed prefixes and suffixes. Our readers compare two words, retain both widths and may read the full interior on equal widths. The argument has to defeat **every admissible order** on one actual orbit segment. Exhibiting a particular property that depends on middle bits would not suffice. [Choffrut](https://arxiv.org/abs/2309.09566) examines synchronous orders over a one-letter alphabet. Our two heads move independently. [Podelski and Rybalchenko](https://swt.informatik.uni-freiburg.de/berit/papers/transition-invariants.pdf) give the wider termination framework using a finite union of well-founded relations. Their components need not be transitive. The negative result here uses transitivity.

This is a project result building on [the ranking for $U$](five-state-progress.md), [our earlier Collatz window methods](ranking-ends.md) and [Claude's exploratory check](../claude/review/checks/hidden_progress_u.py). No priority claim is made.

From the repository root run `python3 -B paper/check-head-transfer.py --finite-cover`. It rebuilds the local proofs with Lean 4.34.1 and Mathlib and checks the axioms. The principal statements are `UWindow.separation`, `UWindow.window_miss`, `UWindow.budget_miss`, `UWindow.example_pair`, `UWindow.linear_delay` and `UWindow.no_bounded_wait` in the namespace `SmallMachineRank.Depth`.
