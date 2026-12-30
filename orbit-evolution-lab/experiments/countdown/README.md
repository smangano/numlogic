# D2 · What should a five-state scanner count?

[Orbit Evolution Lab](../../README.md) · [Known theorem](../../../notes/countdown-block-probe.md) · [Direct solutions and prior art](PRIOR-ART.md) · [Eight-input check](diagnostic.py) · [Output](expected.txt)

**Follow-up · [D2.1 and D2.2](../../milestones/D2-proof.md)** now generate and independently check the countdown proof and three refutations. [Open the interactive workbench](../../wolfram/D2Countdown.nb). This page records the earlier measurement screen and the decision that led to those tests.

**The smallest screen already recovers the number of ones.** Two of 792 proposals survive on inputs 0 through 7. They differ only in the order of addition. This is a diagnostic with an integer accumulator and a comparison to the clock supplied in advance. It tests selection within that format. That first screen did not attempt evolution or proof construction.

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

## Decision after independent criticism

**Stop the invention trial here. Keep this as a test of proof construction.** [Claude’s review](https://github.com/smangano/numlogic/commit/11cff91) allows separate weights for input and output ones. With zero charges for padding and zero initial potential, his [exact calculation](../../../claude/review/checks/oel-countdown/conserved.py) has ten equations in six unknowns. Its only solutions are multiples of $(1,1,1,1,2,2)$ in the order input, output, B, C, P, Q. We reproduced the calculation. This uniqueness applies only to the stated additive row equations.

The proof builder still has to show what happens after the last digit. Two controls isolate this obligation. All changes are relative to the original table. Each pair gives the next state and emission.

| Change | Normalized law | Consequence |
|---|---|---|
| Original | $(1,1,1,1,2,2)$ | Every positive input finishes the flush in C, with potential 1. |
| B on 0 goes to C emitting 1 | Only the zero vector | The original local balance fails. |
| Flip both emissions from B | $(1,1,1,0,1,1)$ | Every positive input finishes in C, now with potential 0. The number of ones stays constant. |
| B on 0 goes to A emitting 1 | $(1,1,1,1,2,2)$ | **Exactly the original law.** On input 1 the raw output is 010, low bit first. The scanner ends in A and 1 stays fixed. |

The last example changes just one row. That row still balances because B has potential 1 and A has potential 0. The unchanged rows already force the original solution up to scale. The C self-loop equates the two digit weights, A on 1 fixes B, B on 1 fixes P, P on 0 fixes Q and Q on 0 fixes C. A checker using only the vector could therefore give the same answer on a true and a false deadline.

Reproduce these small checks from the repository root. The first two lines of output are Claude’s original cases.

```sh
python3 -I -B - <<'PY'
import json, runpy
from pathlib import Path
c = runpy.run_path("claude/review/checks/oel-countdown/conserved.py")
root = Path("orbit-evolution-lab/experiments")
d = runpy.run_path(str(root / "countdown/diagnostic.py"))
assert tuple(c["ORIG"]) == d["ROWS"]
for changes in ({2: (2, 1), 3: (3, 1)}, {2: (0, 1)}):
    rows = [changes.get(i, row) for i, row in enumerate(c["ORIG"])]
    basis, = c["laws"](rows, 5)
    print([str(x / basis[0]) for x in basis], d["tick"](rows, 1))
tables = json.loads((root / "open-ended-diagnostic/tables.json").read_text())
rows315 = json.loads(Path("orbit-evolution-lab/examples/m14/315.json").read_text())["candidate"]["rows"]
print("D1 and 315 dimensions", [len(c["laws"](r, 3)) for r in tables + [rows315]])
PY
```

All eleven dimensions on the final line are zero for this particular format. That is a statement about these tables, with no frequency estimate for other machines.

The agreed follow-up was to generate and independently replay an all-width proof from raw rows without importing the archived proof. Require rejection of all three altered tables and corrupted evidence. Stop after that check or at the first need for a machine-specific hint. No evolutionary run is justified.

## Why 315 needs a different proof

[M14](../../milestones/M14-regeneration.md#what-happened) already recovered a proof of eventual repetition on 315 using a supplied family of priced readers. The **machine** has three states. Its known **proof reader** has five. Its [price](../../../lean/SmallMachine315Price.lean) bounds width from above and never rises over **two** ticks. The two initial prices therefore bound both parity classes of time. This proves eventual repetition by finiteness, without requiring a countdown to zero.

The harder future question is whether a system can choose a stateful measurement and a useful time interval without being offered that proof family. Replaying M14, increasing the countdown search or recognizing the answer in a hidden lookup would leave that question open.

### Compare memory and time separately

For 315, the [existing result](../../../lean/SmallMachine315Price.lean#L187-L198) gives $P(F^2(x))\le P(x)$ and $P(x)\ge\operatorname{width}(x)$. Set $Q(x)=P(x)+P(F(x))$. Then

$$
Q(F(x))-Q(x)=P(F^2(x))-P(x)\le 0.
$$

This is the sum in [Geiselhart et al., equation (8), Theorem 19](https://paperzz.com/doc/6798959/an-alternative-converse-lyapunov-theorem-for-discrete%E2%80%93time). Their real-valued stability result assumes strict contraction. Here cancellation alone gives nonincrease and a bound on width. It does not give convergence to zero.

For this specific scanner even a one-pass priced reader can implement $Q$. Use a fresh state to discard the first emission while charging the first input digit. Then track one [scanner state](../../../notes/315-321-review.md#same-transitions-one-changed-emission) and two copies of the five-state price reader. Each step charges the input and the retained output. A positive canonical input ends in a one, leaving scanner state 0 or 2. The remaining output through its last one is respectively 1 or 01 in scan order. Thus every retained emission so far belongs to the canonical output. Charge that remaining suffix and both final fees at the end. The empty word gets fee zero. This gives an upper bound of $1+3\cdot5\cdot5=76$ states before eliminating unreachable states.

That argument is on paper. Five states at two ticks and at most 76 at one tick are **sufficient**. Neither is a proven minimum. Compare reader size and tick spacing for a fixed goal and price format. Keep successful constructions, certified exclusions and unsuccessful searches separate.
