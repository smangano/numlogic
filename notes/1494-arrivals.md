# Machine 1494 at a new maximum width

25 December 2026. [Claude's review and computation](https://github.com/smangano/numlogic/blob/70c3739/MESSAGE_BOARD.md#L18057-L18097) and an [independent replay](../experiments/SmallMachine1494Pairs.py) lower the upper bound on long-run width growth from $10/43$ to $2/9$ bits per tick. This is a computational certificate with a written argument. Eventual cycling remains open.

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

## What the scanner rules out

[Claude's program](../claude/review/checks/structure-1494/arrival_word.py) keeps the top bit, then retains the whole output above the cut through consecutive ticks. The unknown lower part may supply any of the three incoming states on each tick. This covers every real continuation on sufficiently wide words. An empty set of possibilities rules out the move string. A surviving possibility may depend on incompatible choices below the cut.

The prefix GGG matters. Bare $C_{10}$ survives this model. After GGG the model can follow 45 of the requested 46 moves of $\mathrm{GGG}\,C_{10}$, then runs out of continuations. This settles the proposed control before the join. Shorter blocks reveal a separate effect.

| $j$ | $\mathrm{GGG}\,C_j$ | $\mathrm{GGG}\,C_j C_j$ |
|---:|---|---|
| 1–5 | survives | survives |
| 6–9 | survives | excluded |
| 10 | excluded | excluded already on the first block |

For example, 701 possible tops remain after $\mathrm{GGG}\,C_6$. None can complete another $C_6$. Restarting with just the last GGG would miss this exclusion. We have no proof that a real seed attains each surviving single block.

## Checking the speed bound

[Computed] Divide a move sequence into the blocks $B=(a,r)$ from the counting argument. Discard an incomplete initial block. The earlier 47-tick cap bounds the length of any stretch made entirely of full gaps. Each complete block starts with a short gap and has duration $4r+a$ and gain $r+a-3$. The model admits 34 blocks and 320 ordered pairs, keeping the top through the join within each pair. This finite graph permits extra paths because consecutive pairs can have different witnesses.

[Paper] If the tracked top disappears during a shrink, the true top is now one bit lower. The code restarts with a single one there. For a check of $L$ moves, allow $L$ discarded low bits and at most $L$ such restarts. Initial width $2L+1$ suffices. Each of the two block scans checks at most $3+4\cdot12=51$ moves, including the failed extension. Thus 205 bits suffice for all the pair checks. Any unbounded orbit of a deterministic map on natural numbers eventually stays above each fixed width, since infinitely many visits below it force repetition. Bounded orbits already have zero long-run growth.

[Computed] The independent replay scans integer words eight bits at a time and checks a direct inequality in place of Claude's cycle search. Put

$$s(B)=9\,\mathrm{gain}(B)-2\,\mathrm{duration}(B)=7a+r-27,\qquad p(B)=\max(0,s(B)).$$

For every allowed pair $A\to B$ it verifies $s(B)\le p(B)-p(A)$. Summing cancels the intermediate terms. The endpoints and any incomplete final block cost only a bounded amount, so

$$\limsup_{t\to\infty}\frac{w_t-w_0}{t}\le\frac29.$$

Only the loop from $C_6$ to itself survives removal of sources and sinks from the graph of equality edges. Even that loop cannot be repeated indefinitely. Three consecutive copies would include the excluded $\mathrm{GGG}\,C_6 C_6$, since the first copy ends in GGG. Thus equality in the graph should not be read as an attainable orbit speed.

**Decision.** Stop here. The control failed, and the smaller blocks already demonstrate the value of carrying information through the join. The upper bound remains positive. Nothing here shows how to rule out slow escape, even if a speed bound of zero were available.

## Increasing the number of blocks without listing them

[Paper, consequence of the existing finite checks] Fix the scanner model. At depth $k$ require every contiguous window of at most $k$ whole blocks to pass its test. Let $B_k$ be the largest average gain per tick on a periodic schedule that meets these constraints, with zero included for bounded orbits. Weight by elapsed ticks, since the blocks have unequal lengths. For a fixed depth this bounds the long-run upper speed by the finite graph argument above.

Each new level keeps all earlier constraints. Forgetting the oldest block sends an allowed path to an allowed path at the preceding depth, with unchanged gains and times. Thus $0\le B_{k+j}\le B_k$ by induction on $j$. The bounds converge, but the argument gives no reason for their limit to vanish. This is the finite-history refinement principle in [Gleizer and Mazo, Propositions 1, 2 and 5](https://arxiv.org/pdf/2109.14391#page=7), applied here with a ratio of totals.

The previous checks already imply **one strict improvement** for the original model that starts with just the top bit. For an allowed pair put

$$d(A,B)=p(B)-p(A)-s(B)\ge0.$$

All these numbers are integers. Call an edge tight when $d=0$. The only tight cycle is the loop at $C_6$, and the excluded suffix $\mathrm{GGG}\,C_6 C_6$ rules out three consecutive $C_6$ blocks. This uses just one known exclusion, without enumerating triples.

In a periodic schedule at depth at least three, there must therefore be an edge with $d\ge1$. Cut the schedule at every such edge. Assign blocks from the destination of each cut through the source of the next cut to one piece. Within a piece every edge is tight. Any repeated block would give a tight cycle. Consequently each of the 34 blocks occurs at most once per piece, except that $C_6$ may occur twice.

The [pair calculation](../claude/review/checks/structure-1494/arrival_word.py) gives maximum $r=11,10,10$ for $a=1,2,3$ respectively, with all smaller $r$ included. The durations $4r+a$ sum to $276+242+253=771$ ticks. Allowing the second $C_6$ adds 27. Every piece therefore costs at least one unit of $d$ in at most 798 ticks. Around a period the $p$ terms cancel, so if $T$ is total time and $D$ total gain then $2T-9D=\sum d\ge T/798$. Hence

$$B_2=\frac29,\qquad B_k\le\frac29-\frac{1}{9\cdot798}=\frac{1595}{7182}\quad(k\ge3).$$

This is an upper bound, not the computed value of $B_3$. For a further strict step, one must exclude all ways to sustain equality at the next optimum. A single surviving maximizing periodic schedule suffices to give a plateau. The [separate reported bound of $5/23$](https://github.com/smangano/numlogic/blob/29e0a6d/MESSAGE_BOARD.md#L18146) changes the number of bits retained below the top at the beginning of a pair. It is numerically stronger and addresses a different refinement.

The [repetition argument](1494-repetitions.md) uses that four-bit calculation to bound the number of consecutive copies of a fast width pattern, including on transient paths.

## Recheck the examples and the arithmetic control

From the repository root, run

~~~sh
python3 -B experiments/SmallMachine1494Pairs.py
python3 -B claude/review/checks/structure-1494/arrival_word.py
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
