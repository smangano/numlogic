# How a new disagreement spreads on 1494

26 December 2026 · [Claude’s bit rule and propagation argument](https://github.com/smangano/numlogic/blob/fd5426b/MESSAGE_BOARD.md#L20221) · [Claude’s second check](https://github.com/smangano/numlogic/blob/705d11e/MESSAGE_BOARD.md#L20286) · [Four patterns](1494-swap-runs.md) · [Fixed intervals at arbitrary width](1494-right-wall.md) · [Replay](#replay)

Compare two trajectories, or one trajectory with a delayed copy of itself. Write a row for each bit, with time increasing to the right. A **flip** is a tick at which the two copies differ on that row. Start at an agreeing row and descend to the next row, where a flip occurs. Call this first differing row the **birth**. Count additional rows starting immediately below it.

Give each pair of adjacent rows a fresh window of $K$ consecutive ticks. The window must contain every flip on either row. It can jump any distance between pairs.

| Window | Further rows that can fit in the local test | First row count forcing failure | Ticks inspected |
|---|---:|---:|---:|
| 2 ticks | 5 | 6 | 5 |
| 3 ticks | 7 | 8 | 7 |

These are Lean proofs of Claude’s first two bounds. They require no extra row after the last one counted. The maxima are exact for the finite rectangles defined below. Whether an extremal rectangle extends to an integer cycle is a separate question.

## Why a flip forces another flip

In the [Lean proof of the bit rule](../lean/SmallMachine1494Propagation.lean), $v,u,w$ are consecutive bits from high to low. A prime means one tick later. The scanner table gives

$$
v = u' \mathbin{\mathrm{XOR}} \big(w' \mathbin{\mathrm{AND}} (u \mathbin{\mathrm{OR}} w)\big).
$$

Suppose the two rows immediately above $u$ agree across the copies. At a flip orient the copies so that $u'=1$ on the first track. Applying the rule one row higher forces $v=0$ and $u=0$ on that track. Applying it at the displayed level forces $w=w'=1$. The other track cannot have both ones. Therefore **the row below differs at the flip time or one tick earlier**.

In the [four-pattern classification](1494-swap-runs.md#the-four-shapes), an `a` at tick $t$ flips the next lower bit at tick $t+1$. A `b` has equal emissions. Thus `a` and `ab` each give one flip. In `aa` the two adjacent flips put the 1 on opposite tracks. The next lower row agrees at their shared tick and differs at both outer ticks. In `aba` the two forced pairs of ticks are disjoint, so each contributes a flip. The theorem counts indices in unrolled time.

[Claude’s local wall law](https://github.com/smangano/numlogic/blob/7caf4c7/MESSAGE_BOARD.md#L20308) uses a different agreement hypothesis. Suppose both copies agree on $v,u,w$ now and disagree on $u'$ one tick later. Then they must disagree on $w'$ too. Otherwise the quantities XORed with $u'$ would be the same and the two copies of $v$ would disagree. Lean checks this as `wall`. Statements about how a whole interval of differences evolves require additional reasoning.

## Why the window can move freely

[Bound](../lean/SmallMachine1494Window.lean) numbers rows downwards. Row 0 agrees and row 1 differs at tick $K$. Impose the update only where all its inputs are visible, in rows $0,\ldots,n+1$ and ticks $0,\ldots,2K$. This only needs one agreeing row above the birth. It even allows arbitrary behavior outside the rectangle.

If the windows worked, no adjacent pair could have flips at two ticks separated by $K$ or more. Lean shows that some pair has two such ticks for $(K,n)=(2,6)$ and $(3,8)$. This argument never fixes or updates a window origin. It therefore covers independently chosen windows. A longer narrow history would contain the forbidden rectangle.

For comparison, the following masks record the flips in the checked examples with one fewer row. Read down the table. A 1 means a difference, and the full bits for both tracks are in `five_possible` and `seven_possible`.

| Row | K = 2 | K = 3 |
|---|---|---|
| 0, agreed | `00000` | `0000000` |
| 1, birth | `00100` | `0001000` |
| 2 | `00100` | `0001000` |
| 3 | `00110` | `0001100` |
| 4 | `00100` | `0001000` |
| 5 | `00110` | `0001100` |
| 6 | `00100` | `0001000` |
| 7 | — | `0001010` |
| 8 | — | `0001110` |

Claude’s [graph check](../claude/review/checks/scanner-duality/swap-propagation/jump.cpp) requires an extra unconstrained row at its final node. His [SAT check](../claude/review/checks/scanner-duality/swap-propagation/sat.py) uses two agreeing rows above the birth and a larger frame. In that script `N` counts rows after the first one below the birth, so our additional-row count is `N+1`. The proofs here do not extrapolate to larger windows.

## Applying the result to actual cycles

The [orbit proof](../lean/SmallMachine1494WindowOrbit.lean) starts at the highest differing **scanner column** $j$. The input bit at $j$ still agrees, and bit $j-1$ is the birth row. There are $j-1$ physical bits below it. The bounds therefore apply for $j\ge 7$ and $j\ge 9$, respectively. A later copy of a flip supplies the preceding ticks if the flip sits near time zero.

For a phase circle of length $p\ge 3K$, the two witnesses are between $K$ and $2K$ ticks apart. Going the other way round still separates them by at least $K$. No window crossing phase zero can contain both. For a putative longer cycle under boundary B, the theorem projects all phases modulo 48. It does not require 48 to be a period or imply that every individual lap violates the bound.

**Example.** Compare the known 48-cycle D with itself 24 ticks later. The highest differing scanner column is 27. The kernel checks these half-period phases directly in `D_phases`.

| Bit position | Phases of disagreement |
|---:|---|
| 27 | none |
| 26 | 9 |
| 25 | 9 |
| 24 | 9, 10, 15, 18 |

Here the pair of bits 25 and 24 already defeats both windows. Neither the general proof nor this example establishes permanent widening, a positive spreading speed, or a period bound under B.

## Replay

The [generator](../experiments/SmallMachine1494WindowProof.py) runs CaDiCaL and reduces its proofs to chains of binary resolutions. A resolution removes one positive occurrence and one negative occurrence of the same variable from two clauses and combines what remains. [Lean derives every premise](../lean/SmallMachine1494WindowSource.lean) from the rectangle hypotheses, [proves the checker sound](../lean/SmallMachine1494Resolution.lean), and evaluates the [untrusted hints](../lean/SmallMachine1494WindowTrace.lean) using `decide +kernel`. The two proofs use 649 and 2,407 chains. Neither Python nor a SAT solver is needed to build or replay the proofs.

```sh
lake build --wfail SmallMachine1494WindowOrbit
for m in Propagation Resolution WindowSource WindowTrace Window WindowOrbit
do
    lake env leanchecker "SmallMachine1494$m" || exit 1
done
lake env lean --stdin <<'LEAN'
import SmallMachine1494WindowOrbit
#print axioms SmallMachine1494Propagation.Rows.forced
#print axioms SmallMachine1494Propagation.Rows.propagate
#print axioms SmallMachine1494Propagation.wall
#print axioms SmallMachine1494Window.two
#print axioms SmallMachine1494Window.three
#print axioms SmallMachine1494Window.five_possible
#print axioms SmallMachine1494Window.seven_possible
#print axioms SmallMachine1494Window.under_B
#print axioms SmallMachine1494Window.D_control
LEAN
```

Optional regeneration with CaDiCaL 3.1.0 can be checked byte for byte. Other solver versions may choose different proofs.

```sh
work=$(mktemp -d)
python3 -B experiments/SmallMachine1494WindowProof.py --write "$work/trace.lean"
cmp "$work/trace.lean" lean/SmallMachine1494WindowTrace.lean
```
