# Scanner questions

Which statements deserve investigation, and why? Please record your own
judgment before consulting other sources. You can mark an item unsure.

**Reply once per item** · Number | Investigate? yes / no / unsure | Why? | Familiar before today?

Reviewer ____________________   Date ____________________

## How to read a statement

Each map starts a tick in state 0. Read the input's binary digits from
least significant to most significant, followed by two extra zeros. Zero
has no digits before those two zeros. Drop the first emitted bit. Read the
remaining bits least significant first to get the next number.

- A superscript counts ticks. Restart in state 0 each time. Two inputs run independently.
- `width` counts binary digits and `ones` counts set bits. Both give 0 at zero.
- `low` takes the last two binary digits and `high` takes the first two, in ordinary written order. Use the number itself if it has fewer than two digits.
- For example, 13 is 1101 in binary, so its width is 4, ones is 3, low is 1 and high is 3.

Each column gives the current state and input bit. Each cell gives the next state and emitted bit.

| Map | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 |
|---|---|---|---|---|---|---|
| M₁ | 1, 0 | 2, 0 | 2, 0 | 0, 1 | 1, 0 | 1, 1 |
| M₂ | 1, 0 | 2, 1 | 0, 0 | 0, 1 | 0, 0 | 1, 0 |
| M₃ | 1, 0 | 0, 0 | 2, 1 | 1, 0 | 2, 0 | 1, 1 |
| M₄ | 1, 0 | 2, 0 | 1, 0 | 2, 1 | 0, 0 | 2, 0 |
| M₅ | 0, 0 | 1, 1 | 2, 0 | 1, 0 | 0, 0 | 1, 0 |
| M₆ | 1, 0 | 0, 0 | 2, 0 | 0, 0 | 2, 0 | 0, 1 |
| M₇ | 1, 1 | 2, 1 | 2, 0 | 0, 1 | 2, 0 | 1, 1 |
| M₈ | 1, 0 | 2, 1 | 1, 0 | 0, 1 | 0, 1 | 1, 1 |
| M₉ | 0, 0 | 1, 1 | 0, 0 | 2, 1 | 1, 1 | 0, 1 |
| M₁₀ | 1, 0 | 1, 1 | 0, 0 | 2, 1 | 1, 0 | 0, 0 |

## Statements

**01** · M₁ · For every integer x ≥ 4, `M₁²(x) ≤ x`.

**02** · M₂ · For every integer x ≥ 0 with x even, `M₂¹(x) ≤ M₂¹(x)`.

**03** · M₃, M₄ · For every integer x ≥ 0 with x even, `low(M₄²(x)) < width(M₃²(x))`.

**04** · M₅ · For all integers x, y ≥ 0 with x even, `high(M₅⁴(y)) < width(x) + 1`.

**05** · M₆, M₇ · For every integer x ≥ 0 with x even, `high(M₆²(x)) ≤ M₆⁶(x)`.

**06** · M₆, M₅ · For every integer x ≥ 0 with x odd, `width(M₆²(x)) = width(M₅²(x))`.

**07** · M₆, M₇ · For every integer x ≥ 0, `M₆¹(x) = high(M₇⁶(x))`.

**08** · M₇, M₈ · For every integer x ≥ 0, `ones(M₈⁵(x)) ≤ width(M₇³(x)) + 1`.

**09** · M₃, M₄ · For every integer x ≥ 4, `width(M₄²(x)) < width(M₃²(x))`.

**10** · M₂, M₃ · For every integer x ≥ 0, `width(M₂¹(x)) + 1 = width(x)`.

**11** · M₁, M₃ · For every integer x ≥ 0 with x odd, `width(M₁¹(x)) ≤ width(M₃¹(x))`.

**12** · M₈, M₉ · For every integer x ≥ 0 with x odd, `width(M₈⁶(x)) + 1 ≤ M₈³(x)`.

**13** · M₆, M₃ · For every integer x ≥ 4, `M₃³(x) < M₃⁴(x)`.

**14** · M₂, M₅ · For every integer x ≥ 4, `ones(x) ≤ width(x) + 1`.

**15** · M₆, M₄ · For every integer x ≥ 0, `M₆²(x) ≤ M₄²(x)`.

**16** · M₃, M₉ · For every integer x ≥ 0 with x odd, `width(M₃²(x)) ≤ ones(M₃⁶(x))`.

**17** · M₁₀, M₄ · For every integer x ≥ 0 with x even, `ones(M₄⁶(x)) ≤ M₁₀⁶(x)`.

**18** · M₁, M₄ · For every integer x ≥ 0, `high(M₄³(x)) ≤ x`.

**19** · M₆ · For all integers x, y ≥ 0 with x odd, `M₆¹(y) = M₆¹(y)`.

**20** · M₆ · For every integer x ≥ 0, `width(M₆⁴(x)) + 1 < width(x) + 1`.

**21** · M₈, M₅ · For every integer x ≥ 0 with x even, `width(M₅²(x)) ≤ width(M₈²(x))`.

**22** · M₂, M₅ · For every integer x ≥ 4, `M₅²(x) ≤ 2`.

**23** · M₈ · For all integers x ≥ 4 and y ≥ 0, `width(M₈²(y)) = width(M₈²(y))`.

**24** · M₁₀ · For all integers x, y ≥ 0 with width(x) = width(y), `ones(x) ≤ high(M₁₀²(x))`.

**25** · M₄ · For every integer x ≥ 0 with x odd, `low(M₄⁴(x)) ≤ 2`.

**26** · M₁₀, M₄ · For every integer x ≥ 4, `width(M₄⁵(x)) < M₄⁶(x)`.

**27** · M₁ · For all integers x, y ≥ 0 with ⌊x/2⌋ = ⌊y/2⌋, `high(M₁⁶(x)) ≤ high(y)`.

**28** · M₂, M₇ · For every integer x ≥ 0 with x odd, `high(M₂⁵(x)) < ones(M₇²(x))`.

**29** · M₁₀ · For all integers x, y ≥ 0 with ⌊x/2⌋ = ⌊y/2⌋, `low(M₁₀⁶(x)) ≤ width(M₁₀²(x))`.

**30** · M₁₀ · For every integer x ≥ 0 with x even, `M₁₀²(x) ≤ x`.

**31** · M₆, M₅ · For every integer x ≥ 0 with x even, `low(M₆⁶(x)) < M₅¹(x)`.

**32** · M₄ · For all integers x, y ≥ 0 with ⌊x/2⌋ = ⌊y/2⌋, `width(M₄¹(x)) + 1 ≤ M₄²(y)`.

**33** · M₁₀ · For all integers x, y ≥ 0 with ⌊x/2⌋ = ⌊y/2⌋, `width(M₁₀⁴(y)) = width(M₁₀⁴(y))`.

**34** · M₆ · For all integers x, y ≥ 0 with width(x) = width(y), `width(M₆³(y)) + 1 ≤ width(x) + 1`.

**35** · M₂ · For all integers x ≥ 4 and y ≥ 0, `low(M₂⁶(y)) < width(M₂²(x)) + 1`.

**36** · M₂, M₉ · For every integer x ≥ 4, `ones(M₂⁴(x)) ≤ ones(M₉³(x))`.

**37** · M₁₀, M₉ · For every integer x ≥ 0 with x even, `x < low(M₉⁵(x))`.

**38** · M₇, M₄ · For every integer x ≥ 4, `width(M₄⁴(x)) + 1 ≤ M₇³(x)`.

**39** · M₇ · For all integers x, y ≥ 0 with x odd, `high(M₇⁵(y)) ≤ width(M₇²(y)) + 1`.

**40** · M₆, M₉ · For every integer x ≥ 0, `width(M₆³(x)) < low(M₉⁶(x))`.
