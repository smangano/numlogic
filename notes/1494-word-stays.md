# When can we replace integers by words on 1494?

**Lean verifies two equivalences from [Claude’s fifth pass](1494-columns.md), with the corrections from the [independent review](https://github.com/smangano/numlogic/blob/9317d8e/MESSAGE_BOARD.md#L18802).**

1. Every integer orbit eventually repeats if and only if the word rule below keeps the length of **each finite starting word** bounded. Each word may have its own bound.
2. There is a **single constant** bounding the duration of the growth pattern Q by a multiple of the initial bit width if and only if there is such a constant for words satisfying the gap rule. The two constants can differ.

These equivalences let us study strings that may never arise as complete columns of an integer input. Neither establishes that the bounds exist. Even a bound on every individual stay on Q would leave open what happens across many separate stays.

The [follow-up on decreasing prices](1494-prices.md) proves a sufficient condition for the linear bound and identifies two rule words that prevent three classes of additive prices from satisfying it.

## One map on words

Read a word from left to right, starting with a cell holding zero. The table gives the new letter and the bit left in the cell.

| Incoming letter | Cell holds 0 | Cell holds 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | C, 1 | A, 0 |
| C | A, 1 | A, 0 |

Append one A and discard all leading As. Call this map $\Psi$. For example, BA produces CB, so $\Psi(\mathrm{BA})=\mathrm{CBA}$. CBA produces AAA, so the next word is empty.

To read a number from a word $w$, start at zero and apply the unshifted scanners in the order given by its letters. Divide the result by two, rounding down. Write $r(w)$ for that number. [Lean proves](../lean/SmallMachine1494Psi.lean)

$$
r(\Psi(w))=F(r(w))
$$

for the actual tick $F$ of 1494. If $w$ is the complete column at width $n$ of an input $x<2^n$, including the fresh A, then $r(w)=F^{n+1}(x)$.

The subtle direction is to show that a repeated integer orbit bounds the **word length**. Many words can represent the same small row. Instead, bound the number represented after **every prefix** of the original word. This is a finite list. At later columns, the extra entries in the list come from the bounded integer orbit, with one extra low bit. Once all these prefix values fit in $m$ bits, passing through $m$ more zero cells makes every old letter A. Trimming then leaves at most the $m$ newly supplied letters. The formal results are `bounded_iff_repeats` for one word and `cycles_iff_words` for the whole machine.

## Measuring one stay in two ways

The pattern $Q$ repeats these 18 width changes.

```text
SGG  SGG  SGGG  SGGG  SGGG
```

S loses two bits and G gains one. [These are the only two possibilities for a nonzero row](../lean/SmallMachine1494Top.lean). Each tick drops the lowest bit. Consequently the absolute top, measured by width plus elapsed ticks, moves by −1 or +2. The previous maximum is missed by one immediately after S. After a period, width is up three and the top has crossed 21 new columns.

[The running maximum characterizes the moves exactly](../lean/SmallMachine1494Pattern.lean), including the case where an input reaches zero. On words the equivalent test observes when each successive column first receives a B or C. The first event is at tick 1. The successive waits repeat

```text
1 0 2 1 0 2 1 0 1 0 2 1 0 1 0 2 1 0 1 0 2
```

The first event time at column offset $k$ is $n+1+k-|\Psi^k(w)|$ for a word of length $n$ beginning with B or C, unless the word has become empty, in which case the column never activates. A stay of $T$ ticks means the arrival schedules agree **strictly before** tick $T$. A first wrong move at tick $T$ leaves $T$ correct moves. [The prefix identity](../lean/SmallMachine1494Prefix.lean) connects these events to real rows. [The word proof](../lean/SmallMachine1494Stay.lean) checks the 21 waits, the length test and the transfer from real rows.

## The bounds and their time origin

Let $L(n)$ be the longest stay of an integer of exactly $n$ bits. Let $L_R(n)$ be the longest stay for an $n$-letter word starting with B or C and obeying [the gap rule](../lean/SmallMachine1494Gap.lean). The definitions allow infinite stays. For $n\ge1$,

$$
L(n)\le L_R(n)\le n+18+\max_{1\le m\le \lfloor 7n/6\rfloor+3} L(m).
$$

* **From an input to a word.** If the input stays at least two ticks, the first entry in column $n$ is A and the second is an event. Drop the initial A. The remaining $n$ letters obey the gap rule and give the required stay. For zero or one tick a word beginning with B followed by As suffices.
* **From a word to an input.** The last supplied letter may be B or C. The first guaranteed real row is at tick $n+1$. Set $J=\lfloor n/18\rfloor+1$ and restart at $p=18J$, so $n+1\le p\le n+18$. If the stay reaches $p$, the real row there has **exactly** $n+3J$ bits and follows Q for at least $T-p$ additional ticks. This direction works for every supplied word, even without the gap rule.

[Lean proves these transfers for every finite duration](../lean/SmallMachine1494Sandwich.lean). Thus it never assumes a maximum is finite. The theorem `linear_iff` converts a row bound $Cn$ into the conservative word bound $(19+4C)n$ and a word bound into a row bound with the same constant.

## Worked example from Claude’s computation

The [45-letter entry](../claude/review/checks/structure-1494/qstay-rule.log) gives

```text
CACAAAAAAAAAACAAAAAAAAAACBBBBBAAABAAAAAABAAAA
```

The first arrival mismatch is at offset 166, scheduled for tick 143 and observed at tick 147. Thus the stay lasts 143 ticks. The row at tick 46 is 4,103,551,681,969,858. Eight ticks later, at the start of the next period, the row is 16,429,724,454,726,181, with exactly 54 bits. It follows Q for another 89 ticks before the first wrong move, accounting for $54+89=143$.

This [executable example](../experiments/Replay1494Stay.lean) checks one witness. The C enumeration, its pruning rules and its reported maxima are outside the Lean proof.

## Replay

```sh
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine1494Psi SmallMachine1494Top SmallMachine1494Prefix SmallMachine1494Pattern SmallMachine1494Stay SmallMachine1494Sandwich
lake env lean experiments/Replay1494Stay.lean
```

The last command also prints the axioms of the main results. Only the standard axioms occur. This formalizes the existing [word argument and its review](../PRIOR_ART.md#column-words-of-1494-gap-rule-bulk-law-map-on-words-fifth-pass). The proposed two-period survival inequality is unnecessary for either equivalence.
