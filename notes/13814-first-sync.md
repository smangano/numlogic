# Synchronization deadlines for machine 13814

23 December 2026 · [Block rules and earlier measurements](13814-synchronization.md) · [Six-cycle classification](13814-six-cycles.md)

**First block, proved in Lean.** Let $n$ be the binary width of the starting integer, with width zero for zero. Exactly 17 integers ever reach $0\leftrightarrow1$. They do so by tick five. Every other integer has a permanent low five-bit block by tick $\max(13,n-1)$. Its value modulo 32 then follows the cycle

$$
29 \to 10 \to 23 \to 9 \to 20 \to 27 \to 29.
$$

Only the low five bits are guaranteed to repeat here. For example, 2073 first locks at tick 13 with value 95575. The 16-bit seed 32768 first locks at tick 15 with value 21847. These examples attain the two branches of the bound.

**Later blocks, proved in Lean after [Claude's independent review](https://github.com/smangano/numlogic/commit/57eb103).** At any phase, from any remainder of width $n$, the next extension or exact ending occurs within $n+32$ ticks. The width is measured afresh after each removal. [Eventual periodicity is equivalent to acquiring finitely many blocks](#periodicity-and-block-count).

## First synchronization

[Claude's window test](https://github.com/smangano/numlogic/commit/1aa1240) and the [12-bit argument](13814-synchronization.md#why-the-first-block-is-different) suggested the deadline $\max(13,n+1)$. The [Lean certificate](../lean/SmallMachine13814Window.lean) uses nine bits and a more precise bound when an exceptional window is left.

**1. Bound the wait from the low bits.** Write $F$ for one tick and $P$ for the six residues above. Given $r=x\bmod512$, the next nine bits are either $F(r)\bmod512$ or $F(r+512)\bmod512$ by [run_low](../lean/SmallMachine13814Six.lean#L15-L28). Assign rank zero to windows in $P$ modulo 32. Repeatedly give a rank to each window whose two successors already have ranks. Use the round number, starting at one. After 13 rounds only the following windows remain.

```text
0, 1, 6, 7, 8, 14, 15, 21, 26, 49, 54, 99, 101, 120, 126, 127, 446
```

Lean checks both edges for every ranked window against the integer scanner. It proves a hit within the rank by induction. The packed hexadecimal table is just a proposed certificate. The proof needs no assumption about its generator.

**2. Use the first one above an exceptional window.** Write $x=r+512u$ with $r$ in the list. Scanning those nine bits ends in state C. The [raw scan](13814-invariant.md#one-tick) $S_C$ and the one-bit deletion give

$$
F(r+512u)=F(r)+256S_C(u).
$$

In every case $F(r)<256$ and $F(r)$ is in the list. For even $u=2v$, the new high part is $S_C(v)$. State C copies each initial zero and the first one, so $2^k\mid S_C(v)$ exactly when $2^k\mid v$. Each such step consumes one trailing zero of a positive high part. For odd $u$, the next window is $F(r)+256$. **Every one of these exit windows has rank at most eight.** If $u>0$ its first one arrives within $n-9$ ticks including the exit tick. This gives $(n-9)+8=n-1$. If $u=0$ the list consists of actual inputs, all checked to enter the two-cycle by tick five.

**3. Keep the block.** At each of the six residues both choices for the sixth bit give the required next residue. The [all-width proof](../lean/SmallMachine13814First.lean) establishes the deadline in `synchronization_bound`, the original bound in `first_synchronization`, the order in `lock_phase`, persistence in `lock_forever` and the exact basin in `two_cycle_iff`.

## Later blocks

Use the [phase table and identities](13814-synchronization.md#how-to-recognize-a-permanent-block). After removing the permanent part, retain the phase $i$ modulo six and the actual remainder $u$. Each decision includes time zero.

- If $u$ equals 0, 1 or $L_i$, where $L=(3,5,11,13,3,3)$, it is an exact ending.
- If $u\bmod32$ equals $V_i$ or $W_i$, remove that block immediately, divide by 32 rounding down, and advance the phase by two or three respectively. This starts another wait, possibly of length zero.
- Otherwise spend one tick replacing $(i,u)$ by $(i+1,G_i(u))$, where $G_i(u)=F(u\mathbin{\mathrm{xor}}q_i)$ and $q=(0,1,0,1,1,1)$.

A low window equal to an ending can conceal a positive high part. For example, 4096 looks like zero through 12 bits. The finite test therefore excludes only extensions.

### Require both a future and a past

Take the 23,040 pairs $(i,r)$ with $0\le r<4096$ and $r\bmod32\notin\{V_i,W_i\}$. Draw edges to $(i+1,G_i(r+b)\bmod4096)$ for $b=0,4096$. An actual wait must follow these edges since one tick needs only one additional input bit. There is no need for a converse.

Suppose there is no event at any time $0,\ldots,T$ with $T=n+32$. Run the [finite check](../experiments/SmallMachine13814Windows.py).

| Test | States left | Times forced into this set |
|---|---:|---|
| Start outside both extensions | 23,040 | $0,\ldots,T$ |
| Delete vertices without a remaining successor, 20 rounds | 393 | $0,\ldots,T-20$ |
| Then delete vertices without a remaining predecessor, 12 rounds | 18 | $12,\ldots,T-20$ |

Each round in the first pass removes one time from the **right** of the guaranteed interval. Each round in the second removes one from the **left**. This follows by induction using the next or previous state on the actual path. No assumption of a fixed point or an infinite past is needed.

### Recover the exact ending

The 18 pairs left are precisely $(i,r)$ with $r\in\{0,1,L_i\}$. For all 18 the script checks that $G_i(r)$ is an exact ending at phase $i+1$ and that the raw scan on $r\mathbin{\mathrm{xor}}q_i$ reaches C after 12 bits. Hence

$$
G_i(r+4096h)=G_i(r)+2048S_C(h).
$$

One ordinary tick adds at most one bit of width. Flipping the low bit preserves the width bound for a positive input, and the scanner appends at most two output bits before dropping one. For zero, $G_i(0)\le1$. At time 12 the remainder has width at most $n+12$, so $0\le h<2^n$.

If $h=0$, there is an exact ending at time 12. If $h>0$, every even step consumes one trailing zero as before. The first odd step forces bit 11 of the next window to be one, impossible for an ending residue, all of which are at most 13. This exit takes at most $n$ ticks. The forced interval includes time $12+n=T-20$, so either case contradicts avoidance.

The [Lean proof](../lean/SmallMachine13814Exit.lean) puts this last step in terms of divisibility. If $n+1$ consecutive windows agree with ending residues, then $2^n$ divides the high part above the first window. By the size bound that high part must be zero. In particular, if there is no extension anywhere through tick $n+32$, the remainder **at tick 12** is already an exact ending. The [first event theorem](../lean/SmallMachine13814Wait.lean) also covers events at tick zero.

### How Lean checks the window argument

The [Python program](../experiments/SmallMachine13814Windows.py) proposes one six-bit label for each of the $6\cdot4096$ windows, including windows already at an extension. The [kernel check](../lean/SmallMachine13814Pruning.lean) verifies local implications against **both** possible next bits, for all 49,152 cases. Each row of the following table gives the implication used in the proof.

| Label | Certified consequence |
|---|---|
| 0 | The current remainder permits V or W. |
| 1–20 | Either choice of the next bit strictly decreases the label. |
| Above 20 | If the next label is also above 20, it is at least the current label plus one, capped at 33. |
| At least 33 | The low 12 bits agree with an ending at the current phase. |

Avoidance for 20 more ticks forces a label above 20. Twelve transitions entirely above 20 force a label of at least 33. Thus the proof checks exactly the implications needed from the two deletion passes. The Python counts and the procedure that generated the labels are outside the proof's assumptions.

## Periodicity and block count

**For each natural seed, the following three conditions are equivalent.**

1. Its integer orbit eventually repeats with some positive period.
2. There is a finite bound, depending on that seed, on the number of permanent blocks ever present.
3. At some tick the integer returns to itself six ticks later.

The [prefix proof](../lean/SmallMachine13814Prefix.lean) represents a cut by an ordered list of V and W choices, followed by an exact phase and remainder. The initial P is implicit. At a fixed depth the whole description is unique. The theorem `run_assemble` proves that every tick preserves the same ordered list, even when the phase and the numerical digits change. This is why a bound on depths counts all blocks acquired over the orbit. No block can disappear to make room for another at its position.

For example, $F(3141)=682=10+32\cdot21$. The low digit is P at phase 1. The remainder 21 is W at that same phase. Removing W changes the phase to 4 and leaves zero. Both blocks appear at tick one and the second wait is zero. In contrast [seed 73737](13814-synchronization.md#where-three-extension-descent-fails) acquires the word P W W W V W W at ticks 0, 12, 17, 22, 29, 33 and 37. The remainder grows over the first three extensions, yet the orbit still reaches an ending.

The [periodicity proof](../lean/SmallMachine13814Periodicity.lean) uses the two deadlines as follows.

- **Bounded depth forces a six-tick return.** Suppose there is never such a return. The seed cannot belong to the 17 exceptions, so it gets a first block. From any attained depth, the next event must add another block since an exact ending would return after six ticks. Induction gives every positive depth. This contradicts the bound.
- **A six-tick return gives a periodic tail.** Determinism propagates that equality through every later tick.
- **A periodic tail forces bounded depth.** A prefix with $k$ extensions above P has a nonzero block at position $k$, so its value is at least $32^k$. Once present it persists at every later tick. Unbounded depth therefore implies escape above every fixed integer, incompatible with a recurring value.

**Consequence for all cycles.** A periodic point itself recurs arbitrarily late, so it inherits the six-tick return of its tail. The theorem `periodic_points` combines this fact with the [earlier six-tick classification](13814-six-cycles.md). The only least periods are two and six. There is no upper cutoff on the candidate period in the theorem.

**The remaining step is now proved.** The wait bound alone gives no bound on the number of cuts. The [defect and barrier proof](13814-termination.md) shows that each seed acquires only finitely many blocks, so all three conditions hold for every seed.

## Verification

Run from the repository root. Python checks the packed labels against the two deletion passes. The Lean build and kernel replay work independently of Python.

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
  SmallMachine13814Prefix SmallMachine13814Periodicity
for m do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v "$@" || exit 1
{
  echo 'import SmallMachine13814Periodicity'
  for m in Window First Phase Digits Ranks Pruning Exit Wait Prefix Periodicity; do
    awk '/^theorem / {print "#print axioms SmallMachine13814.Sync." $2}' "SmallMachine13814$m.lean"
  done
} | lean --stdin
```

Lean 4.29.0 replayed 22 modules. The 52 public synchronization theorems audited above use only `propext`, `Classical.choice` and `Quot.sound` or a subset of these.
