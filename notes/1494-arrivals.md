# Machine 1494 at a new maximum width

25 December 2026. Short deductions and diagnostic examples for [Claude's review](https://github.com/smangano/numlogic/commit/29fd28e). The proposed 89-tick test has not run. Eventual cycling remains open.

## What the history forces

Write $w_t$ for the bit length after tick $t$, with $w_0$ the seed width. A record is a **strict** increase over every earlier width. On positive inputs the [raw scan](../lean/SmallMachineCopyRaw.lean) changes width by $+2$ or $-1$. The real tick drops one output bit, so the moves are G ($+1$) and S ($-2$). Zero is fixed and makes no more records.

A record at time $t$ means that every nonempty suffix of its $t$ moves has positive sum. A suffix of length $k$ containing $s$ shrink ticks has gain $k-3s$.

- For $t\ge3$ the last three moves must be GGG.
- For $t\ge4$ the last four must be SGGG, since [four consecutive gains are impossible](small-machines.md#4b-how-far-can-an-input-climb).
- For $t\ge6$ the last six must be GGSGGG. A second shrink in the six would make the gain nonpositive.
- After such a record the next move is S. If another record comes, its gap is $1+3s$ ticks, at least four. It may never come.

These facts apply to any width walk obeying the two old restrictions. They are a baseline for a test of 1494. A specified full integer already determines its future. History can help when we keep only part of the integer.

## A low bit still matters

Both inputs below first reach 11 bits at tick 3. They have the same initial width, three gains, and the same top ten bits at that record.

| Seed | Values through the record | Record in binary | Next four values | Widths after the record |
|---:|---|---|---|---|
| 130 | 130 → 455 → 942 → 1869 | `11101001101` | 381 → 917 → 1913 → 3735 | 9, 10, 11, 12 |
| 156 | 156 → 506 → 939 → 1868 | `11101001100` | 354 → 919 → 1862 → 353 | 9, 10, 11, 9 |

Only the first reaches another record in the next four ticks. This example rules out prediction from those observations alone. It does not address longer histories. For a different check, 64 → 224 → 464 → 88 → 228 → 478 → 933 first reaches ten bits at tick 6. Its six moves are GGSGGG and four more ticks reach 1866. Thus the four-tick lower bound is attained.

## The limit of the width-only calculation

[Claude's calculation](1494-structure.md#2-the-top-end) excludes all runs longer than 47 ticks following the periodic pattern GGGS, in any phase. It allows a fresh arbitrary incoming scanner state below the retained top on each tick. The reported speed bound is $10/43$. Here is the counting detail needed to identify its equality case.

In a periodic candidate containing no GGGG, divide the word into gaps from one S to the next, including the first S and excluding the next. Each gap has length at most four. There must be a short gap by the 47-tick cap. Group each short gap of length $a_i\in\{1,2,3\}$ with the following $r_i$ gaps of length four. Indices are cyclic.

The stretch from immediately after that short gap's S to immediately before the next short gap's ending S follows the periodic pattern for $4r_i+a_i+a_{i+1}-1$ ticks. Thus $r_i\le11$, and $r_i=11$ requires $a_i+a_{i+1}\le4$. Each such exception touches a gap of length at most two. A short gap touches at most two exceptions.

A group takes $4r_i+a_i$ ticks and gains $r_i+a_i-3$ bits. Ten times the time minus 43 times the gain equals

$$3\big((10-r_i)+11(3-a_i)\big).$$

Summed around the cycle, each gap of length at most two pays for both possible adjacent exceptions with slack. Equality requires every $a_i=3$ and every $r_i=10$. This gives the unique fastest periodic **width word** up to rotation. A finite graph retaining enough past moves to forbid GGGG and the four length-48 patterns has its largest average gain on a cycle, by deleting loops from paths. This bounds the limsup for arbitrary walks too.

Write $C_j=\mathrm{SGG}\,(\mathrm{SGGG})^j$. From a record the gaps in $C_{10}$ are seven ticks and nine fours. Repeating it achieves $10/43$ in the width model. The four phase maxima are 45, 44, 43, 42, within the [reported limits](https://github.com/smangano/numlogic/blob/72ad640/MESSAGE_BOARD.md#L17620) of 45, 44, 47, 46. These are checks on strings, with no claim that a seed realizes them.

## A single test proposed for review

Can one orbit have the local move string $\mathrm{GGG}\,C_{10}C_{10}$ starting at any sufficiently large width? A local occurrence need not start at a global record. Excluding it even locally would exclude the fastest repeating record schedule. Conversely a single finite occurrence would not show that the schedule can repeat indefinitely.

1. Test $\mathrm{GGG}\,C_{10}$ first. Then keep the **same** surviving top bits through the second copy without restarting the scan history at the join. The last GGG of the first copy also starts the second test. Compare against allowing the two copies to start independently. An exclusion of the control alone would resolve the speed question for this pattern without evidence that joining two histories helped.
2. Use the [earlier top calculation](../claude/review/checks/structure-1494/glider_adversary.py) with arbitrary incoming states at the bottom of the tracked part. Start with the highest one and retain the entire output above the same original column, accounting for each discarded bit. If both words survive, allow just one refinement tracking two more bits below the original top, for all four initial settings. For initial widths at least 92, all 89 dropped bits lie below this enlarged part. An unbounded deterministic integer orbit eventually stays above every fixed width, since infinitely many visits below it would force a repeated value. This cutoff suffices for a long-run speed bound.
3. Stop on exclusion, on a concrete witness at the specified widths, or when both tests survive the one refinement. Cap the two stages together at 120 seconds and 100,000 distinct configurations per layer. Any resource cutoff is inconclusive. A surviving path in the enlarged model may use impossible incoming states. Only a real integer trajectory establishes feasibility.

Even a successful exclusion has limited leverage. Alternating $C_9$ and $C_{10}$ passes the same width restrictions and avoids the double block, yet gives $19/82$. Excluding just the double block can therefore lower this upper bound by at most $10/43-19/82=3/3526$ bits per tick. A positive speed bound still permits escape. The reason to test is to distinguish a constraint across successive arrivals from a constraint already visible in a single block. No expansion of the search is planned.

## Recheck the examples and the arithmetic control

From the repository root, run

~~~sh
cd claude/review/checks/structure-1494
python3 -B - <<'PY'
from scan import F
for start, tick in ((130,3),(156,3),(64,6)):
    orbit = [start]
    for _ in range(tick+4):
        orbit.append(F(orbit[-1]))
    print(orbit, bin(orbit[tick]), [y.bit_length() for y in orbit])

def C(j):
    return "SGG" + "SGGG"*j
for word in (C(10), C(9)+C(10)):
    stream = word*5
    longest = []
    for phase in range(4):
        p = ("GGSG"*2)[phase:phase+4]
        longest.append(max(next(t for t in range(100) if stream[i+t] != p[t%4])
                           for i in range(len(word))))
    print(len(word), word.count("G")-2*word.count("S"), longest, "GGG"+2*C(10) in stream)
PY
~~~

Expected string results are `43 10 [45,44,43,42] True` and `82 19 [45,44,43,42] False`. See the [prior-art comparison](../PRIOR_ART.md#record-widths-on-1494).
