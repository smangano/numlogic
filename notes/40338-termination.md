# Every orbit of machine 40338 eventually repeats every four ticks

23 December 2026 · [Lean theorem](../lean/SmallMachine40338Termination.lean) · [Least period](../lean/SmallMachine40338Classification.lean) · [Finite checks](../experiments/SmallMachine40338Windows.py) · [The 13814 proof this adapts](13814-termination.md) · [Verification](#verification)

Write $G$ for the integer tick of table 40338 and $F$ for the tick of table 13814. Lean proves

$$
\forall x\in\mathbb N\quad\exists s\quad\forall t\ge s,\qquad G^{t+4}(x)=G^t(x).
$$

Zero is fixed and $3$ maps to zero. **Every other seed reaches a cycle of least period exactly four.** The starting time $s$ depends on the seed. The proof gives no deadline in terms of the width of $x$.

Each statement below carries one of three labels.

- **[Lean]** proved for all inputs and replayed in the kernel. The finite tables inside these proofs are decided by kernel reduction.
- **[deduction]** a short argument written here, which the Lean proof also contains.
- **[experiment]** an exact computation on a finite range. It proves nothing beyond that range.

## The two identities

Renaming the states of 40338 as C, A, B gives the six rows of 13814. So $G$ is the scan of 13814 started in state C, with the first output dropped. **[Lean]** `scan_ren`, `tick_C`.

State C copies its input bit. Reading 0 keeps it in C and reading 1 sends it to A. Hence for every natural $y$

$$
G(2y)=2G(y)+(y\bmod 2),\qquad G(2y+1)=2F(y).
$$

**[Lean]** `tick_even`, `tick_odd`. **[deduction]** For the first, the raw scan from C of $2y$ is twice the raw scan of $y$, and the raw scan of $y$ is $2G(y)$ plus its copied low bit. For the second, C emits 1 and hands $y$ to state A, whose raw scan is $2F(y)$. The preliminary check of 8,192 values is now a theorem.

## Induced return maps

**[deduction]** Iterating the first identity on $x=2^a(2y+1)$ with $a\ge1$ gives $G(x)=2^{a-1}(1+4F(y))$. Each tick removes one trailing zero, and an odd value $2y+1$ maps to the even value $2F(y)$. Consequently:

- $G(x)=0$ only for $x=0$ and $x=3$, since $F(y)=0$ only for $y=1$. **[Lean]** `entry`, `zero_basin`.
- Every other seed reaches the residues 1 and 2 modulo 4 and alternates between them forever. **[Lean]** `entry`, `run_pack`.
- On those residues, $G(2+4w)=1+4F(w)$ and $G(1+4w)=2+4F(w\oplus1)$, where $\oplus1$ toggles the low bit. **[Lean]** `tick_P`.

The return map to residue 1 is therefore

$$
1+4w\;\longmapsto\;1+4\,F(F(w\oplus 1)),
$$

and the return map to residue 2 is $2+4w\mapsto 2+4\,F(F(w)\oplus1)$. **[Lean]** `return_one`, `return_two`.

**Why six-periodicity does not transfer.** $G$ is not conjugate to $F$ on these residues. One low bit is toggled on every second tick. The quotient $w$ follows a **two-phase system**: phase 0 applies $F$ (scan from A) and phase 1 applies $F(\cdot\oplus1)$ (scan from B). The quotients $0\to1\to1\to0\to0$ give the cycle $2\to5\to6\to1\to2$. In 13814 the remainder above a permanent block follows the same two maps on the six-phase schedule A, B, A, B, B, B. The schedule is the only difference, and it changes the period from six to four.

## What transfers from the 13814 proof

Seven modules of the [defect and barrier argument](13814-termination.md) carry over with changes to the phases, blocks and constants. The final contradiction uses the new four-tick return and the new entry theorem.

| 13814 | 40338 |
|---|---|
| Six phases, heads A, B, A, B, B, B | Two phases, heads A, B |
| Five-bit base P | Two-bit base: 2 at phase 0, 1 at phase 1 |
| V removes two phases, W three | V keeps the phase, W changes it |
| V and W have five bits | V = 5, 2 and W = 3, 5 at phases 0, 1, three bits each |
| Endings 0, 1 and one long word per phase | Endings 0 and 1 only |
| Reference word of period ten cells | Period six cells: 110 101 at phase 0 |
| Wait at most $n+32$, 24,576 window labels | Wait at most $n+13$, 128 window labels |
| 120 reduced states, ticks 15 and 9 agree | 24 reduced states, ticks 8 and 4 agree |
| A restored W raises the barrier by 5 | By 3 |
| Six-tick return | Four-tick return |

Lines changed per ported module, out of the original length: Barrier 7 of 95, Motion 19 of 170, Defect 10 of 235, Gap 20 of 236, Streak 4 of 132, Drift 18 of 68, Bound 21 of 205. The defect counter, the frozen and free labels, the barrier, the exceptional event E, the climbing streak and the gap are word for word those of 13814. They concern the scanner and the parity of the phase, and both are shared.

The first synchronization argument changes. The two-bit base block of 40338 is present as soon as the orbit enters residues 1 and 2. The proof still imports scanner lemmas from the 13814 development.

## Proof outline

1. **Two-phase system.** A pair is a phase and a quotient $u$, with value $P_i+4u$. One tick sends $(i,u)$ to $(i+1,\,F(u\oplus q_i))$ with $q=(0,1)$. **[Lean]** [Phase](../lean/SmallMachine40338Phase.lean).
2. **Blocks.** If the low three bits of $u$ are $V_i$ or $W_i$, they persist forever and the bits above them follow the same system. Removing V keeps the phase and removing W changes it. **[Lean]** `tick_V`, `tick_W`, `run_assemble`.
3. **Wait.** From any pair of width $n$, an extension (V or W at the low end) or an exact ending ($u\le1$) occurs within $n+13$ ticks. The proof labels the 128 pairs of phase and six-bit window. Labels 1 to 7 count down to an extension. A label above 7 can drop to 7 or below. If both labels exceed 7, the new one is at least the old one plus one, capped at 14. For example, phase 0 with remainder 25 goes from 8 to 4, while remainder 6 goes from 8 to 12. Label 14 identifies an ending window. Consecutive ending windows force high zeros because the raw scan from C preserves divisibility by each power of two ([`zerosC`](../lean/SmallMachine13814First.lean)). **[Lean]** [Wait](../lean/SmallMachine40338Wait.lean). **[experiment]** The largest wait found below $2^{14}$ exceeds the width by 3.
4. **Endings return.** The four exact endings return after four ticks. **[Lean]** `ending_returns`. So a seed with no four-tick return acquires blocks without end. **[Lean]** `reaches_depth`.
5. **Defect.** The 13814 counter never rises on a tick, falls by one when V is removed and is unchanged when W is removed. The event E costs at least two. **[Lean]** [Defect](../lean/SmallMachine40338Defect.lean).
6. **Bounded barrier on a fixed copy.** With no block removed, the first frozen zero eventually moves with period four and stays bounded. **[Lean]** [Bound](../lean/SmallMachine40338Bound.lean), through [Motion](../lean/SmallMachine40338Motion.lean), [Streak](../lean/SmallMachine40338Streak.lean), [Gap](../lean/SmallMachine40338Gap.lean) and [Drift](../lean/SmallMachine40338Drift.lean).
7. **Contradiction.** Take a reachable cut of least defect. Every later block must be a W. Each restored W puts three more cells below the barrier of the original fixed copy, which contradicts step 6. **[Lean]** `all_four`, `all_repeat`.
8. **Least period.** Odd shifts change the residue modulo 4. A two-tick return would pass through its blocks down to an exact ending, and no ending returns after two ticks. **[Lean]** `no_two`, `least_four`.

The [census update](../lean/SmallMachine40338Census.lean) removes 40338 and closes family 034015. Twelve tables remain, represented by ten machines.

## Experiments

[`SmallMachine40338Windows.py`](../experiments/SmallMachine40338Windows.py) reproduces every finite table and samples the general statements. All items are **[experiment]**.

- Both identities for $y<2^{14}$, and the base, V and W identities for $u<2^{14}$.
- Defect and barrier rules on all $2\cdot2^{14}$ pairs, including 10,017 exceptional events.
- The reference word and the 24-state walk. Ticks 8 and 4 agree. Ticks 7 and 3 do not, so the comparison cannot start earlier by one.
- The 128 window labels, regenerated and compared with the Lean lists.
- Every seed below $2^{16}$: 0 and 3 end at 0, the other 65,534 enter a four-cycle, the latest at tick 36.

These experiments chose the constants. The search order was: cycle census, permanent blocks by enumeration, irreducible periodic pairs (only $u\le1$ survived), wait times, then window sizes 3 to 12. Six bits is the smallest window whose surviving labels are exactly the four endings.

## Limits

- **No deadline.** The proof takes minima over an infinite orbit and argues by contradiction. The largest entry time found below $2^{16}$ is 36, which says nothing about large seeds.
- **Decoder.** The theorem concerns `run 40338` as defined in [SmallMachineSlow.lean](../lean/SmallMachineSlow.lean). Its agreement with the census decoder `show.py` is an experiment on $2^{14}$ inputs, as for every earlier machine.
- **Dependence.** The Lean files import the 13814 scanner lemmas (`scan_split`, `zerosC`, `fits`), so they build on top of the 13814 development.
- **No cycle catalogue.** The proof shows that every periodic pair is a word of V and W blocks over an ending. It does not count cycles by width. **[experiment]** Seeds below $2^{16}$ reach 123 distinct four-cycles.

## Verification

Run from the repository root with Lean 4.29.0, after the 13814 modules listed in the [13814 note](13814-termination.md#verification) are built into the same `LEAN_PATH`.

```sh
python3 -B experiments/SmallMachine40338Windows.py || exit 1
cd lean
set -- SmallMachine40338Phase SmallMachine40338Wait SmallMachine40338Prefix \
  SmallMachine40338Barrier SmallMachine40338Motion SmallMachine40338Defect \
  SmallMachine40338Gap SmallMachine40338Streak SmallMachine40338Drift \
  SmallMachine40338Bound SmallMachine40338Termination SmallMachine40338Classification
for m do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v "$@" || exit 1
{
  echo 'import SmallMachine40338Classification'
  for m do
    awk '/^theorem / {print "#print axioms SmallMachine40338." $2}' "$m.lean"
  done
} | lean --stdin
```

In namespace `SmallMachine40338`, `all_repeat` is the tail equality for every seed, `least_four` gives the least period outside $\{0,3\}$, and `tick_even` and `tick_odd` are the two identities. The public theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`.
