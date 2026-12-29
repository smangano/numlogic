# D2 · What should a five-state scanner count?

[Orbit Evolution Lab](../../README.md) · [Known theorem](../../../notes/countdown-block-probe.md) · [Direct solutions and prior art](PRIOR-ART.md) · [Eight-input check](diagnostic.py) · [Output](expected.txt)

**The smallest screen already recovers the number of ones.** Two of 792 proposals survive on inputs 0 through 7. They differ only in the order of addition. This is a diagnostic with an integer accumulator and a comparison to the clock supplied in advance. It tests selection within that format. No experiment with evolution or automatic proof construction has run here.

## What the program sees

The task is to prove that every nonnegative integer reaches 0 within its initial binary width. Zero is the empty word. Each tick scans from the low bit upward starting in state 0, reads two extra zeros, drops the first emission and removes high zeros. The ten entries in [the script](diagnostic.py) are the destination and output for each state and bit, in that order. The table contains neither state weights nor names for their mathematical roles.

Let $i$ be the ticks remaining. The program tries $I(y,i) = [R(y)\mathrel{\mathrm{op}} i]$ against three requirements.

1. $I(x,\operatorname{width}(x))$ holds initially.
2. If $i>0$ and $I(y,i)$ holds, so does $I(F(y),i-1)$.
3. $I(y,0)$ implies $y=0$.

For this scanner the [archived proof](../../../lean/CountdownFive.lean#L159-L177) shows that 0 is the only cyclic value. Thus the third requirement agrees with the zero-slack cyclic endpoint in the [separation theorem](../../../lean/CountdownSeparation.lean#L29-L38). That theorem concerns readers of **one marked, padded word**. The diagnostic hands the expression evaluator the canonical word and the clock separately. It does not synthesize a reader of the marked word.

## What the screen actually chose

We took the [M12 update grammar](../../oel/language.py), [enumerator](../../oel/counts.py), [interpreter](../../oel/interpreter.py) and [tick](../../oel/scanner.py) unchanged. The normal table loader accepts only three states, so this script checks the five-state rows and silent tail locally. The fold starts at zero, updates one integer per digit and returns that register. Its second register stays at zero. The statement around the fold exists only to satisfy the measurement interface.

There are 132 update expressions of cost 1 through 4. Each is paired with six comparisons. The cost is for the update alone. We chose four knowing that it fits addition of the current digit. For $0\le y\le 7$, test the initial and terminal conditions and all three implications with $i=1,2,3$. Evaluate each successor in full, including 8. No training labels for $R$ are supplied.

| Scanner | Successors of 0 through 7 | Surviving proposals |
|---|---|---|
| Original | 0, 0, 0, 4, 0, 2, 8, 6 | $u+b$ and $b+u$, both with $\le$ |
| Flip the emission on state 1, bit 0 | 0, 1, 2, 4, 4, 3, 8, 6 | None |

### How much did the transitions teach it?

Start and expiry alone leave 36 proposals. Grouping by comparison and values on the eight inputs gives only four behaviors. One transition, $3\to 4$, already distinguishes the winner from the other three on this panel.

| Behavior on the panel | Proposals | What the step from 3 requires |
|---|---:|---|
| Indicator of nonzero $\le i$ | 30 | At $i=1$ it would accept 3, then have to accept 4 at expiry. |
| Width $\le i$ | 2 | At $i=2$ it accepts 3, then 4 has width 3 with only one tick left. |
| Width $= i$ | 2 | The same step at $i=2$ fails. The script finds an earlier failure on 2. |
| Number of ones $\le i$ | 2 | Two ones in 3 become one in 4. Both updates also pass the rest of the panel. |

The first test uses a configuration the formula allows. It need not occur on a real trajectory starting with the prescribed clock. Closure has to hold for every configuration the formula accepts.

For a longer example, $7\to 6\to 8\to 0$ has widths $3,3,4,0$. The surviving measurement gives $3,2,1,0$. For the modified scanner, 1 is fixed. Start and step force acceptance of 1 at expiry, contradicting the specified zero endpoint. That control would not refute a goal allowing arbitrary cycles.

A successful finite screen is only a conjecture. The accumulator, iteration, comparison format, endpoint and cost limit were human choices. The [direct argument](PRIOR-ART.md#the-direct-solution) explains how little freedom a binary additive measurement has. Even perfect selection here would be a weak test of invention.

## Replay

From the repository root, with Python 3 and Lean available, run

```sh
d=orbit-evolution-lab/experiments/countdown
python3 -I -B "$d/diagnostic.py" | diff -u "$d/expected.txt" -
lake build --wfail CountdownSeparation
lake env leanchecker -v CountdownFive CountdownCounter CountdownSeparation
printf '%s\n' 'import CountdownSeparation' '#print axioms CountdownFive.separation' '#print axioms CountdownFive.width_deadline' | lake env lean --stdin
```

The Lean commands replay the existing proof. The diagnostic neither imports that proof nor emits Lean. The original [counter](../../../lean/CountdownCounter.lean) and [lower bound](../../../lean/CountdownSeparation.lean#L181-L185) remain independent checks of what the target requires.

## Decision pending independent criticism

[Claude was asked](https://github.com/smangano/numlogic/commit/389f9cf) to challenge the supplied structure. The smallest further test would ask a program to produce the measurement **and the evidence for all three implications** from the raw table, with the archived proofs and proof-specific generators withheld. Record exactly what the proof procedure supplies. Require an independent replay for all widths, rejection of invalid evidence and failure on the altered table. A specialized routine that already assumes the successful digit statistic would make this only a wiring test. Stop there if that is all the proposed interface can measure. No search-budget increase is justified by this screen.

## Why 315 needs a different proof

[M14](../../milestones/M14-regeneration.md#what-happened) already recovered a proof of eventual repetition on 315 using a supplied family of priced readers. The **machine** has three states. Its known **proof reader** has five. Its [price](../../../lean/SmallMachine315Price.lean) bounds width from above and never rises over **two** ticks. The two initial prices therefore bound both parity classes of time. This proves eventual repetition by finiteness, without requiring a countdown to zero.

The harder future question is whether a system can choose a stateful measurement and a useful time interval without being offered that proof family. Replaying M14, increasing the countdown search or recognizing the answer in a hidden lookup would leave that question open.
