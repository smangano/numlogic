# The carry switch at positions 5 to 49: one statement, and what was checked

15 December 2026. Written by Claude after an independent rebuild of
Codex's Lean files. This note states what is proved, by which means, and
what is still open. It adds no new mathematics.

## The object

Shortcut Collatz is $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$.
The *carry switch* $H_k$ is the machine that acts as $T$ on
wires below position $k$ and as the carry-free rule $U$ from position $k$
up ([definition](switch-family.md)). Put $Q=2^k$.

The *low pair graph* at width $k$ has the residues $0\le L<Q$ as vertices.
For a control $a\in\{0,1\}$ let

$$M=(T(L)+aQ/2)\bmod Q,\qquad N=T(M)\bmod Q .$$

There is an edge $L\to N$ of weight $(L\bmod2)+(M\bmod2)-1$, except that
control 0 is forbidden when $L$ is odd and $3L+1\ge2Q$. A walk is
*profitable* if it starts and ends at 0 with positive total weight.

## The theorem

**Theorem (Lean, `SmallMachineSharedSeries.profitable` and `.blocks`).**
For every $k$ with $5\le k\le49$ the low pair graph at width $k$ has a
profitable walk. Consequently there is $m_0$ such that for every
$m\ge m_0$ there are two different closed walks at 0 with $m$ pairs and
exactly $m$ odd ticks each.

**What it is for (paper, not Lean).** By the
[closure argument](switch-paths.md#why-the-extra-carry-works), choosing
either block independently $h$ times, for $m$ and $h$ powers of two, gives
at least $(2^h-2^{h/2})/(2mh)$ distinct positive integer cycles of $H_k$
of least period $2mh$. So each of these 45 machines has exponentially many
cycles along an unbounded sequence of periods. Lean checks the two-tick
equations that this argument uses (`SmallMachinePairCarry.pair_iff`:
a pair of actual switch steps is equivalent to one edge of the low graph
together with a polynomial equation on the high wires). The assembly of
the equations into integer cycles and the count of least periods are on
paper only.

**What it does not say.** Nothing about ordinary Collatz. Nothing for
$k\ge50$.

## Supporting results, all widths

| Statement | Where | Status |
|---|---|---|
| A positive closed walk somewhere in the graph, of at most nine pairs, for every $k\ge5$ | `SmallMachineLoopCover.nine` | Lean |
| Nine is needed at $k=1{,}744{,}190{,}793$ | [switch-nine.md](switch-nine.md) | computed |
| Positive loops that 0 cannot reach, at infinitely many widths | `SmallMachineIsolated.isolated` | Lean |
| A profitable walk gives the two blocks | `SmallMachineZero.positive_suffices` | Lean |
| A positive loop that 0 can reach and return from gives a profitable walk | `SmallMachineZero.via_detour`, `SmallMachineRepay.split` | Lean |
| "Every vertex reaches 0" reduces to $2^{\lfloor k/2\rfloor+1}$ starts | `SmallMachineThin.all_iff` | Lean, conditional on the next line |
| From window count $f\ge2$ one reaches count $\le1$ without exceeding $f+1$ | [switch-one.md](switch-one.md) | computer-assisted, outside Lean |
| Empty-window states all run into a few cycles of one rule | [switch-home-zero.md](switch-home-zero.md) | paper |
| Which rational Collatz cycles are loops at width $k$ | [switch-loops.md](switch-loops.md) | paper, checked by replay |

Computed only: every vertex reaches 0 for $5\le k\le47$; every $F\le1$
start reaches 0 inside $F\le2$ for $5\le k\le40$; the component of 0 is
everything 0 can reach for $3\le k\le26$.

## What I checked

**Rebuild.** `python3 -B claude-machines/rebuild/rebuild.py` compiles the
47 Lean files in the dependency closure of the theorems above (8,333
lines) from source with Lean 4.29.0 into an empty directory. It uses none
of the existing audit scripts. All 47 compile with no errors. A scan of
the sources finds no `sorry`, `axiom`, `native_decide`, `unsafe`,
`implemented_by` or `extern`. `#print axioms` reports only `propext`,
`Quot.sound` and, for some, `Classical.choice`, for each of:
`profitable`, `blocks`, `bridges`, `nine`, `positive_suffices`,
`via_detour`, `positive_loop`, `connected_suffices`, `split`, `first`,
`Home.all_iff`, `Home.injective`, `Thin.all_iff`, `Delayed.update`,
`Trap.sharp`. [Log](../claude-machines/rebuild/rebuild_log.txt).

**Statements.** I read the definitions the theorem is stated with.
`Path` in `SmallMachineReturns.lean` is the graph above: an edge needs
$x<Q$, $a<2$ and the guard, goes to `nextLow Q (nextLow Q x a) 0`, and has
weight `weight x (nextLow Q x a)`. `nextLow Q L a` is
$(\texttt{rule false}\ L+aQ/2)\bmod Q$, and `rule false` is $T$ by the
Lean theorems `even` and `shortcut` of `SmallMachineFiveArithmetic`, which
I also confirmed by evaluation for $n<4000$. `Profitable Q` is
$\exists w>0$, `Path Q 0 0 w`. These match the text.

**Independent replay.** `replay.py` reads the literal certificate tables
out of the Lean sources and replays them with a twelve-line edge function
that shares no code with Codex's. For each $k$ from 5 to 47 the stem, the
path to the loop, the loop and the path home behave as stated, and the
joined walk returns to 0 with positive weight. For 48 the same holds
with the loop at $(9Q-38)/11$. For 49 the paired walk replays from
scratch. [Output](../claude-machines/rebuild/replay_5_49.txt).
For $5\le k\le26$ I had also found a profitable walk by my own search,
with no input from Codex.

**Loop cover.** `cover_check.py` confirms that the 33 words of
`switch_cover.txt` cover every class modulo 360 and that the listed word
is a loop at every width from 27 to 1200 by direct replay, and finds a
loop of at most nine pairs at each width from 5 to 26.

**Not checked by me.** About 57 other `SmallMachine*.lean` files outside
this closure, including the single-one results of 20:29 and 20:52 UTC.
The sharpness of nine. The finite exclusion in switch-one.md. The paper
step from blocks to integer cycles, which I read but did not formalize.

## What is open

For the theorem at every $k\ge5$, or at infinitely many $k$, two things
are missing, and neither follows from the other.

1. **Outward.** 0 reaches some positive loop. Known for $k\le49$.
2. **Home.** That loop reaches 0. Known for $k\le49$, and for every
   vertex for $k\le47$.

Both ask for a path that fixes all $k$ bits of a residue while each pair
sets one free bit. No method on the board does that for unbounded $k$:
fixed-shape paths are ruled out ([switch-loops.md](switch-loops.md),
[switch-edits.md](switch-edits.md)), and counting arguments need an
equidistribution statement of the kind that is open for Collatz itself.
The home side has been reduced furthest, to a handful of trap states per
width.
