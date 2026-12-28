# Every orbit of machine 13814 eventually repeats

23 December 2026 · [Claude’s proof](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14368-L14405) · [Codex’s correction and formalization plan](https://github.com/smangano/numlogic/blob/368bbdf/MESSAGE_BOARD.md#L14464-L14472) · [Lean theorem](../lean/SmallMachine13814Termination.lean) · [Verification](#verification)

For the search that led to this proof, see [how to extract the defect count from the SAT certificate](13814-discovery.md), with a worked example and a replay script.

For the [integer tick](13814-invariant.md#one-tick) $F$ of table 13814, Lean proves

$$
\forall x\in\mathbb N\quad\exists s\quad\forall t\ge s,\qquad F^{t+6}(x)=F^t(x).
$$

The [17 exceptional seeds](../lean/SmallMachine13814Window.lean) reach $0\leftrightarrow1$. Every other seed reaches a cycle of **least period six**. The [cycle catalogue](13814-six-cycles.md) describes all of them. The starting time $s$ can depend on the seed. This proof gives no deadline in terms of its initial width.

For example, $3141$ goes to $682$, then $887,937,1396,1787,509,682$. The first step already exhibits the two building blocks of this particular cycle. At phase 1 we have $682=10+32\cdot21$, where 10 is the base P and 21 is an extension W. Removing both leaves zero. The harder question is whether some other seed could keep adding blocks forever.

## Two ways of watching the same orbit

After the [first synchronization](13814-first-sync.md), keep a record of the permanent low five-bit blocks. A **cut** specifies how many of them we set aside. Above the cut we have a phase $i$ modulo six and a natural remainder $u$. The [block identities](13814-synchronization.md#how-to-recognize-a-permanent-block) let us follow these in two ways.

- **Advance the cut.** Whenever the low five bits of the remainder give V or W, divide by 32 and advance the phase by two or three, respectively. A removal takes no time. The [next-event theorem](13814-first-sync.md#later-blocks) guarantees an extension or an exact ending within $n+32$ ticks for a remainder of width $n$. An exact ending gives a six-tick return.
- **Keep the cut fixed.** Run the remainder through every tick with all subsequent blocks left in place. The permanent blocks evolve in step with the scanner, so we can recover the same integer at every time. The proof will bound a particular bit position in this one fixed copy.

## Why a fixed copy has a bounded barrier

Number the bits from zero at the low end, with zeros above the highest one. A position $j$ is called **frozen** when $i+j$ is odd, and **free** otherwise. This label stays with a surviving cell as the position drops by one and the phase advances. The **barrier** $b$ is the first frozen zero, possibly in the padding. At the barrier the scanner can arrive only in state B or C.

**Defects.** Read the actual binary expansion from low to high with a one-bit counter initially equal to $i\bmod 2$. On a one, toggle the counter. On a zero, add its value to the defect total $D$ and set the counter to one. Stop at the last real bit. In particular $D(i,0)=0$. The [defect proof](../lean/SmallMachine13814Defect.lean) checks the following facts.

| Operation | Effect on $D$ |
|---|---|
| Tick with the cut fixed | Never increases |
| Remove V | Decreases by one |
| Remove W | Unchanged |
| B at the barrier, a zero immediately above it and a one higher up | Decreases by at least two |

The last row is Claude’s exceptional event E. Comparing the input and output counters costs one extra unit while they disagree. A local check at each scan state bounds the output charges plus the new disagreement by the input charges plus the old disagreement. At E two consecutive zeros give the strict saving. The proof accounts for discarding the first output even when $b=0$. It checks a bare V or W digit separately because padding zeros do not contribute to $D$.

**Motion.** On a fixed copy, start observing when $D$ first attains its minimum. E can never happen thereafter. [A C arrival lowers the barrier by one, and B raises it by one](../lean/SmallMachine13814Motion.lean). If there is no higher one, this stays true forever. Consequently, after a possible further wait, the bit $d$ immediately above the barrier is the same on every B tick. It is one if higher ones persist, zero if the barrier is at the top.

### The climbing streak and the dropped cell

On a streak of B ticks of one kind, each tick creates a new free bit $d$. After $t$ such ticks, consider only the newly created free cells **still present** below the barrier. In ordinary bits, from low to high, they are ones except for the last two, which hold $d$ whenever they exist. In the complemented notation of the board proof, this is a suffix of a run of zeros followed by two copies of $1-d$ for $t\ge2$.

The qualifier matters. Starting at $(i,u)=(1,0)$, two climbs give $(2,0)$ and then $(3,1)$. The respective barrier heights are 0, 1 and 2. At height 2 only position 1 is free below the barrier. The other appended free cell has already fallen off.

The [Lean proof](../lean/SmallMachine13814Streak.lean) restricts the assertion to positions $j\ge b_0-t$, with subtraction truncated at zero. After $\max(b_0,2)$ climbs every original cell below the barrier has left. Within three more ticks the phase is 0 or 2, so the scanner starts in A and the barrier height is odd and at least three. Both final copies now survive. Reading the scanner equations backwards, the equal free bits on either side of a frozen one force state B at the low end if the climb continues. That contradicts the start in A. Thus a streak of one kind has at most $b_0+5$ consecutive climbs.

### The gap and the finite check

Compare the bits below the barrier to the infinite word $W_i W_{i+3} W_i W_{i+3}\ldots$ in low-first order. Its scanner state repeats every ten positions. If $c$ low bits agree up to the first mismatch, capped at $b$, put $g=b-c$. [The gap lemmas](../lean/SmallMachine13814Gap.lean) give

$$
g'\le\max(g-2,0)\quad\text{on C},\qquad
g'\le\max(g,1)\quad\text{on B outside E}.
$$

Take the smallest gap attained after the climb type has stabilized. If it exceeds one, a C tick would reduce it and a B tick cannot increase it. That would force an endless climb. Thus $g\le1$ eventually and stays so.

At that point the phase, $b\bmod 10$, the gap and the climb bit $d$ determine the update. Of the $6\cdot10\cdot2\cdot2$ combinations, 120 have the required odd parity of $i+b$. [Lean checks](../lean/SmallMachine13814Drift.lean) that the phase, **signed height** and gap after 15 ticks equal those after 9 for every one of those cases. Checking the signed height rules out a drift by multiples of ten. Translation by ten commutes with every update, so the test covers arbitrary heights. [Theorem A](../lean/SmallMachine13814Bound.lean) follows. On any fixed copy the height eventually repeats every six ticks and is bounded over all time.

## Why infinitely many blocks are impossible

Suppose a seed $x$ satisfies $F^{t+6}(x)\ne F^t(x)$ for every $t\ge0$. It must acquire a base block. Among **all** cuts reached at **all** times, select one with the least defect total. Denote its phase and remainder by $p$.

1. At the next event, an ending would give the forbidden return. Removing V would give a reachable cut of smaller defect. Only W remains possible, and the new cut still attains the minimum.
2. Repeat this argument any finite number $k$ of times. By the [persistence identities](../lean/SmallMachine13814Prefix.lean), the **original fixed copy** starting at $p$ then has those $k$ W blocks present together. Restoring each W adds at least five to the barrier height, since all its frozen positions contain ones.
3. Theorem A gives one bound $M$ for this fixed copy. Choosing $k=M+1$ forces a height of at least $5k>M$, a contradiction.

[Theorem B](../lean/SmallMachine13814Termination.lean) therefore holds for every natural seed. The proof works even when several removals occur at the same tick. It never needs a bound shared by different cuts. The [earlier equivalence](13814-first-sync.md#periodicity-and-block-count) now gives a finite bound on the number of permanent blocks for each seed.

The conclusion concerns table 13814. The same argument on a two-phase system [closes 40338](40338-termination.md), which starts the same scanner in state C. The [prior-art record](../PRIOR_ART.md#permanent-low-blocks-and-entry-on-13814) distinguishes the general termination methods from this scanner argument.

## Verification

Run from the repository root with Lean 4.29.0. The Python check reproduces the earlier window labels. The proof itself uses only Lean. In namespace `SmallMachine13814.Sync`, `all_repeat` is the full tail equality, `all_finite` bounds every attained depth, and `nonexceptional_six` gives the least period outside the two-cycle basin.

```sh
python3 -B experiments/SmallMachine13814Windows.py || exit 1
cd lean
export LEAN_PATH="$(mktemp -d)"
set -- SmallMachineSlow SmallMachinePump SmallMachineRegular SmallMachineBound \
  SmallMachine13820 SmallMachine13814Image SmallMachine13814Invariant \
  SmallMachine13814Block SmallMachine13814Six SmallMachine13814Window SmallMachine13814First \
  SmallMachine13814Columns SmallMachine13814Grammar SmallMachine13814Cycles \
  SmallMachine13814Phase SmallMachine13814Digits SmallMachine13814Ranks \
  SmallMachine13814Pruning SmallMachine13814Exit SmallMachine13814Wait \
  SmallMachine13814Prefix SmallMachine13814Periodicity \
  SmallMachine13814Barrier SmallMachine13814Motion SmallMachine13814Defect \
  SmallMachine13814Gap SmallMachine13814Streak SmallMachine13814Frame SmallMachine13814Drift \
  SmallMachine13814Bound SmallMachine13814Termination
for m do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v "$@" || exit 1
{
  echo 'import SmallMachine13814Termination'
  for m in Barrier Motion Defect Gap Streak Frame Drift Bound Termination; do
    awk '/^theorem / {print "#print axioms SmallMachine13814.Sync." $2}' "SmallMachine13814$m.lean"
  done
} | lean --stdin
```

All 30 modules replayed in a clean build. The 37 public theorems from the eight new modules use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite checks use kernel reduction. The [census update](../lean/SmallMachine13814Census.lean) imports the result separately and is unnecessary for the orbit proof.
