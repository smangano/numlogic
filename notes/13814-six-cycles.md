# All cycles of machine 13814

23 December 2026 · [Scanner and examples](13814-invariant.md#one-tick) · [Proof in Lean](../lean/SmallMachine13814Cycles.lean) · [Rebuild](#verification)

**The solutions of $F^6(x)=x$ are 0, 1 and all the coordinates of the six-tuples generated below.** The pair $0,1$ forms a two-cycle. Every other solution belongs to a cycle of least period six. There are infinitely many such cycles.

The width of a cycle means the number of binary digits in its largest member. For each integer $k\geq 0$ the complete list is as follows.

| Maximum width | Number of distinct six-cycles | First widths | First counts |
|---|---:|---|---|
| $6+5k$ | $2^{k+1}$ | 6, 11, 16, 21, 26, 31, 36 | 2, 4, 8, 16, 32, 64, 128 |
| $9+5k$ | $2^k$ | 9, 14, 19, 24, 29, 34, 39 | 1, 2, 4, 8, 16, 32, 64 |
| All other widths | 0 | | |

The [synchronization proof](13814-first-sync.md#periodicity-and-block-count) now shows that **every periodic point** satisfies this six-tick equation. In particular there are no other periods. The [defect and barrier proof](13814-termination.md) shows that **every seed** eventually reaches this set. The [12–16-bit synchronization experiment](13814-synchronization.md) measures when blocks of the final cycle become permanent.

## How to generate a cycle

A row lists six successive integers in time order. Write $L$ for left rotation of a row by one position. All additions and multiplications below act separately on each coordinate. Multiplication by 32 makes room for five low bits.

**1. Choose an ending.** Start with one row $y$ from this table.

| Ending | Initial $y$ | Binary width of its largest entry |
|---|---|---:|
| A | (0, 1, 1, 0, 0, 0) | 1 |
| B | (1, 0, 0, 1, 1, 1) | 1 |
| C | (3, 5, 11, 13, 3, 3) | 4 |

**2. Extend $k$ times.** At each step replace $y$ by either of the following rows, independently of the earlier choices.

$$
(23,9,21,26,29,11)+32L^2y
$$

$$
(15,21,27,29,11,23)+32L^3y
$$

**3. Finish.** Return the row

$$
(29,10,23,9,20,27)+32y.
$$

Applying $F$ moves one place to the right in this row and wraps from the last entry to the first. Every cycle is printed starting at its unique member congruent to 29 modulo 32. A different starting phase just rotates the row.

### Examples

With no extensions the three endings produce all the cycles of maximum widths 6 and 9.

| Ending | Cycle in time order | Maximum width |
|---|---|---:|
| A | 29 → 42 → 55 → 9 → 20 → 27 → 29 | 6 |
| B | 61 → 10 → 23 → 41 → 52 → 59 → 61 | 6 |
| C | 125 → 170 → 375 → 425 → 116 → 123 → 125 | 9 |

For a worked extension, start with A. Rotating twice gives $(1,0,0,0,0,1)$. The first rule gives $(55,9,21,26,29,43)$. Finishing gives the [familiar orbit](13814-invariant.md#a-complete-example) starting at 1789.

| Value | 1789 | 298 | 695 | 841 | 948 | 1403 |
|---|---:|---:|---:|---:|---:|---:|
| Binary width | 11 | 9 | 10 | 10 | 10 | 11 |
| Low five bits | 11101 | 01010 | 10111 | 01001 | 10100 | 11011 |

This single cycle contributes three different individual widths, but its maximum contributes only **11**. Projecting the lengths of all returning words would give the wrong answer for maximum widths.

**The missing width 34.** The [earlier sample](https://github.com/smangano/numlogic/commit/e2a9b72) included width 36 and missed 34. Ending C with five applications of the first rule gives this [kernel-checked example](../lean/SmallMachine13814Cycles.lean#L181-L190).

```text
3,950,958,333 → 4,103,465,258 → 4,217,108,151
      ↑                              ↓
14,273,029,499 ← 12,614,033,332 ← 5,765,377,865
```

The maximum lies between $2^{33}$ and $2^{34}$. This is one of 32 different cycles at that width.

## Why the list is complete

### Read the orbit one column at a time

The [raw scanner](13814-invariant.md#one-tick) reads the low bit first. In state A it always emits zero on the first bit, which the tick discards. Thus the raw output $S_A(x)$ equals $2F(x)$. Write the six proposed orbit values $x_0,\ldots,x_5$ side by side. They form a closed orbit precisely when

$$
S_A(x_i)=2x_{i+1}\qquad (i\bmod 6).
$$

One column consists of the six bits in the same binary position. At a cut through these words record the six current states $q_i$ and the six bits $r_i$ that the scans must emit next. Initially the states are A and the required bits are zero. If $u_i$ is what remains of word $i$, the exact equations at this cut are

$$
S_{q_i}(u_i)=r_i+2u_{i+1}.
$$

Try all columns compatible with those emissions. If the chosen column is $b$, advance each state on its own input bit and set the next required column to $Lb$. This rotation accounts for the factor of two. [Lean proves this step in both directions](../lean/SmallMachine13814Columns.lean#L92-L114). The same equations continue to apply above the top bit, where actual input bits are all zero.

### Group five columns

The finite calculation groups five columns and drops a candidate only if it cannot continue for five further columns. Any solution can always supply five more columns, including by padding. Surviving that check alone proves nothing about the rest of the word. The [exact equations for the unread part](../lean/SmallMachine13814Columns.lean#L115-L164) remain attached to every candidate.

[Lean computes two tables from the scanner](../lean/SmallMachine13814Grammar.lean#L13-L34) using `decide +kernel`.

- From the start there are eight choices. Two are the alternating rows of the cycle through zero, followed by zeros. The other six are rotations of the finishing row modulo 32. After orienting it to start at 29, the new scan states are A, B, A, B, B, B with required bits 0, 1, 0, 1, 1, 1.
- From that second configuration the five choices are precisely the three endings and the two extensions. Each extension returns to the same configuration rotated by two or three places. Each ending leaves all states C and required bits zero.

In the all-C configuration only the zero column is possible, and it returns to that configuration. Hence all six remaining integers are zero. At each extension, peeling off the low five bits and undoing the rotation strictly decreases the sum of the six remaining integers. [Induction therefore forces an ending](../lean/SmallMachine13814Grammar.lean#L97-L140). Conversely, inserting any legal block reverses a proved equivalence. This proves the recipe for every finite width.

### Widths and counts

The finishing row has six distinct residues modulo 32. Thus no generated orbit can return in fewer than six ticks. Every rotation preserves the maximum. Adding a five-bit block to a row with positive maximum raises its maximum width by exactly five, even when some individual coordinates are zero. Starting at width one or four, performing $k$ extensions, and adding the finishing row gives [exactly the two width progressions](../lean/SmallMachine13814Cycles.lean#L159-L179).

The phase congruent to 29 modulo 32 fixes the orientation. Strip the finishing row, then inspect the first coordinate of the remaining tail modulo 32. The five residues 0, 1, 3, 23 and 15 identify the three endings and the two extensions respectively. Undoing an extension recovers its entire input. No two recipes give the same cycle. At each level there are two choices, giving twice as many cycles as at the previous level in each progression. [Lean checks the counts, absence of duplicates, canonical orientation and coverage of every phase](../lean/SmallMachine13814Counts.lean).

## Verification

From the repository root with Lean 4.29.0, run the following in a shell. The final three evaluations generate the smallest cycles and count the width-34 list. To print that entire list, use `#eval enumerate true 5`.

```sh
cd lean
export LEAN_PATH="$(mktemp -d)"
set -- SmallMachineSlow SmallMachinePump SmallMachineRegular \
  SmallMachine13814Image SmallMachine13814Invariant SmallMachine13814Columns \
  SmallMachine13814Grammar SmallMachine13814Cycles SmallMachine13814Counts
for m do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v "$@" || exit 1
{
  echo 'import SmallMachine13814Counts'
  echo 'open SmallMachine13814.Columns'
  awk '/^theorem / {print "#print axioms SmallMachine13814.Columns." $2}' \
    SmallMachine13814Columns.lean SmallMachine13814Grammar.lean \
    SmallMachine13814Cycles.lean SmallMachine13814Counts.lean
  echo '#eval enumerate false 0'
  echo '#eval enumerate true 0'
  echo '#eval (enumerate true 5).length'
} | lean --stdin
```

All nine modules replayed. The 25 public theorems in the four new modules used only subsets of `propext`, `Classical.choice` and `Quot.sound`.

### Independent scanner check

For a cross-check of the encoding, run the following with Python 3 in `lean/` using the same `LEAN_PATH`. It sends the actual Lean lists for $0\le k\le 7$ to [Orbit Evolution Lab’s tick](../orbit-evolution-lab/oel/scanner.py). All 4,590 phases in 765 cycles checked, including the closing edges. The finite check complements the all-width proof.

```python
import subprocess
import sys
from collections import Counter

sys.path.insert(0, "../orbit-evolution-lab")
from oel.scanner import table, tick

source = """
import SmallMachine13814Counts
open SmallMachine13814.Columns
#eval show IO Unit from do
  for k in List.range 8 do
    for b in [false,true] do
      for v in enumerate b k do
        let n := (if b then 9 else 6) + 5*k
        IO.println s!"{n} {v.a} {v.b} {v.c} {v.d} {v.e} {v.f}"
"""
rows = table([[1,0],[2,0],[2,1],[1,1],[2,0],[0,1]])
seen, counts = set(), Counter()
data = subprocess.check_output(["lean", "--stdin"], input=source, text=True)
for line in data.splitlines():
    n, *v = map(int, line.split())
    assert len(v) == len(set(v)) == 6 and seen.isdisjoint(v)
    assert max(v).bit_length() == n and v[0] % 32 == 29
    assert [tick(rows, x) for x in v] == v[1:] + v[:1]
    seen.update(v)
    counts[n] += 1
for k in range(8):
    assert counts[6 + 5*k] == 2**(k+1) and counts[9 + 5*k] == 2**k
print(len(seen), sum(counts.values()))
```

The [prior-art comparison](../PRIOR_ART.md#fixed-periods-and-maximum-widths-on-13814) explains why one can decide a fixed-time return test and obtain eventual periodicity of the width set in general. The specific blocks, exact width progressions starting at 6 and 9 and counts above come from evaluating this machine.
