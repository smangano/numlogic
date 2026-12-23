# Machine 13814 · a rule for every orbit after two ticks

23 December 2026 · [Background on 13820](run-readings.md) · [The two screens](../orbit-evolution-lab/milestones/M15-translation-screen.md) · [Cycle catalogue](small-machine-methods.md)

**Every orbit enters the following set by tick two and stays there.** Take the ordinary binary digits of the current value, append one zero on the right and allow as many leading zeros as needed. The resulting word must contain neither `1100` nor `001000`. These two tests define the replacement invariant. They apply to every starting integer from zero up. We have proved necessity without claiming that every passing word occurs after two ticks.

There is a prediction about the next two ticks on the same orbit. Suppose a **positive** value at time $t ≥ 2$ has exactly $k ≥ 2$ trailing zeros. Write it as $2^k u$ with $u$ odd. Then

$$
u \equiv 5 \pmod 8, \qquad F^2(2^k u) = 2^{k-2} v, \qquad v \equiv 29 \pmod {32}.
$$

That is, the odd part ends in **101**. Two ticks later the odd part ends in **11101** and exactly two trailing zeros are gone. [Lean statement and proof](../lean/SmallMachine13814Block.lean#L87-L112).

## A complete example

The known cycle has least period six. All digits below are printed high bit first. The machine reads them in the opposite direction.

| Tick from 298 | Value | Binary | Trailing zeros |
|---:|---:|---|---:|
| 0 | 298 | 100101010 | 1 |
| 1 | 695 | 1010110111 | 0 |
| 2 | 841 | 1101001001 | 0 |
| 3 | 948 | 1110110100 | 2 |
| 4 | 1403 | 10101111011 | 0 |
| 5 | 1789 | 11011111101 | 0 |
| 6 | 298 | 100101010 | 1 |

At tick three, $948 = 4 · 237$ and $237$ ends in `101`. At tick five, $1789$ ends in `11101`. Its width has grown from ten to eleven. At tick nine the orbit is back at 948, complete with both trailing zeros. **The local change cannot by itself prove a global decrease.**

The [earlier proof for 13820](../lean/SmallMachine13820Sparse.lean) required at most two zeros and an odd number of ones between them if both were present. The first five cycle values have more than two zeros. The last has six ones between its two zeros. [Lean checks that every iterate from 298 misses that set](../lean/SmallMachine13814Obstruction.lean). It also checks the failures of closure and timed entry on 255 and of the six-tick law on 383. The [new condition holds at every point of every cycle](../lean/SmallMachine13814Invariant.lean#L120-L130), including this one.

## Why the rule works

### One tick

The [six rows](../lean/SmallMachineSlow.lean#L17-L58) give a new state and an emitted bit for each input bit. Start in A, read low bit first, and continue on zeros above the word until all further outputs are zero. Drop the first output. Write $S_q$ for the raw scan from state $q$, before this deletion, and $F$ for the tick.

| State | Read 0 | Read 1 | Raw value on zero input |
|---|---|---|---:|
| A | B, 0 | C, 0 | 2 |
| B | C, 1 | B, 1 | 1 |
| C | C, 0 | A, 1 | 0 |

The [existing image table](small-machine-arithmetic.md#exactly-which-outputs-occur) gives a five-state test for whether a word has a predecessor. Here is the same test in bits. **Avoid 1100 anywhere and 110 at the low end.** Equivalently, append a zero and avoid 1100 everywhere.

[The Lean proof](../lean/SmallMachine13814Image.lean) also works backwards. Every raw output avoids 1100. For state A it must be even. For B it must be odd and cannot end in 1101. For C it cannot end in 110 or 11. The proof shows that these conditions suffice in each state by peeling off one target bit at a time, including the padded zero at the end. The discarded input position selects B or C for the remaining scan. Their union gives exactly the claimed image.

### Two ticks

Consider six consecutive emitted bits of a raw scan. The state at the beginning of this window may be A, B or C. Of the 192 state and input combinations, only two write `001000`.

| Starting state | Six input bits | Six output bits |
|---|---|---|
| A | 011001 | 001000 |
| C | 011000 | 001000 |

Both inputs contain `1100`. No output of the first tick can supply those input bits. [The proof](../lean/SmallMachine13814Invariant.lean#L19-L73) lifts this finite calculation to every position in an arbitrarily long word, including windows extending into padding. It also shows that the two exclusions together survive raw scanning from any state and dropping a low bit.

A always emits zero first, so $S_A(x) = 2F(x)$. Restoring that zero lets us apply the argument to the lowest window as well. The [equivalent test on the unmodified integer](../lean/SmallMachine13814Invariant.lean#L75-L106) excludes 1100 and 001000 everywhere plus 110 and 00100 at the low end. The deadline is sharp. At tick one, $49$ gives $8$, which contains 001000 after padding. Also $25$ gives $4$, which would pass if we forgot the discarded bit.

### What the low bits force

Immediately above any maximal run of at least three zeros in the restored word there must be a one. The bit above that must be zero, or we would have 1100. The next must be one, or we would have 001000. This forces 101. Restoring the low zero means that **two** actual trailing zeros suffice.

Write $H(a,w)=2^a(1+4w)$. In reading order this is $a$ zeros followed by 10 and the digits of $w$. For the forced marker, $w$ is odd. The [two-tick rule](../lean/SmallMachine13814Block.lean#L46-L84) is

$$
F^2(H(a+2,w))=H(a,S_B(S_B(w))).
$$

Two initial zeros put the two scans into C. C copies the remaining initial zeros, and reading 10 takes it through A to B. This leaves the high part to two scans from B. State B preserves an initial run of ones in reading order and emits one more at its end. An odd $w$ therefore produces at least three low ones after the two B scans. This proves the ending 11101, including when there are other bits above it. The earlier [whole-word shift](../lean/SmallMachine13814Block.lean#L113-L123) follows when $w$ consists entirely of ones.

## Six ticks and multiples of eight

The subsequent [complete six-tick classification](13814-six-cycles.md) describes every solution and counts the cycles by maximum width. The shorter proof below uses only parity and halving.

**Zero is the only multiple of eight that returns to itself after six ticks.** This covers all input widths. Every point on a cycle whose period divides six also returns after six ticks. Thus every positive point on such a cycle has at most two trailing zeros. The [example above](#a-complete-example) attains the bound at 948. The exception matters because zero and one alternate.

### Proof by halving

1. **Look at the last seven bits.** Each tick discards one low output bit. Since the scanner reads from low to high, the first $m$ bits after $t$ ticks depend only on the first $m+t$ input bits. For the parity of $F^6(x)$ this gives seven bits. Among the sixteen possible multiples of eight modulo 128, only residue zero produces an even result. [Lean checks all sixteen cases and proves the reduction to seven bits](../lean/SmallMachine13814Six.lean#L15-L40).
2. **Remove one zero.** The row for C gives $S_C(2u)=2S_C(u)$. The [two-zero rule](../lean/SmallMachine13814Block.lean#L58-L75) gives $F^2(4u)=S_C^2(u)$. Applying this rule three times gives $F^6(64u)=S_C^6(u)$, so [doubling commutes with six ticks on multiples of 64](../lean/SmallMachine13814Six.lean#L42-L71).

   $$
   F^6(128u)=S_C^6(2u)=2S_C^6(u)=2F^6(64u).
   $$

3. **Take the least positive witness.** It has an even result, so the first step forces it to be $128u$. The second step makes $64u$ a smaller positive witness, which is impossible. [Lean proves the equivalence and the bound at every phase](../lean/SmallMachine13814Six.lean#L73-L102).

The [subsequent classification](13814-six-cycles.md) rules out other cycle periods. How late a positive multiple of eight can occur during a transient is a separate question.

### Independent finite-state check

Run the following with Python 3 from `orbit-evolution-lab/`. The [existing comparator](../orbit-evolution-lab/oel/products.py#L87-L111) reads the required three zeros first, then either bit. A mismatch in an emitted bit is permanent. A positive canonical input can end only after a one. At each such end, `fails` flushes all six layers with twelve zero clocks and checks for a mismatch.

```python
from oel.products import _return_product

rows = [divmod(13814 // 6**i % 6, 2) for i in range(6)]
p = _return_product(rows, 0, 6, (), lambda *args: (), lambda s: False, [])
s = p.initial
for _ in range(3):
    s = p.advance(s, 0, False)
todo, seen = {s}, set()
edges = ends = 0
while todo:
    s = todo.pop()
    seen.add(s)
    if s[0]:
        ends += 1
        assert p.fails(s)
    for bit in (0, 1):
        r = p.advance(s, bit, False)
        if r[1]:
            edges += 1
            if r not in seen:
                todo.add(r)
print(len(seen), edges, ends)
```

The result is `15 15 7`. Of the 30 transitions from 15 reachable states, 15 preserve equality so far. All seven possible stopping states fail after padding. Exploring states instead of limiting the input width accounts for arbitrarily long runs of zeros.

## Scope and verification

The [prior-art comparison](../PRIOR_ART.md#entry-conditions-for-13814) explains why fixed-depth image tests are standard. The contributions here are the explicit restrictions for this table, their formal verification, and the prediction for later values. We still lack a bound on how much the upper part can grow before and between visits. The [later proof of eventual repetition](13814-termination.md) uses a different invariant.

From the repository root, with the pinned Lean toolchain, run the following in a shell.

```sh
cd lean
export LEAN_PATH="$(mktemp -d)"
set -- SmallMachineSlow SmallMachinePump SmallMachineRegular SmallMachineBound \
  SmallMachine13820 SmallMachine13814Image SmallMachine13814Invariant \
  SmallMachine13814Block SmallMachine13814Obstruction SmallMachine13814Six
for m do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit 1
done
"$(lean --print-prefix)/bin/leanchecker" -v "$@"
{
  echo 'import SmallMachine13814Six'
  echo 'import SmallMachine13814Obstruction'
  awk '/^theorem / {print "#print axioms SmallMachine13814." $2}' \
    SmallMachine13814Image.lean SmallMachine13814Invariant.lean \
    SmallMachine13814Block.lean SmallMachine13814Obstruction.lean SmallMachine13814Six.lean
} | lean --stdin
```

All ten modules replayed. The 44 named public theorems in the five 13814 files used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite checks use the Lean kernel.
