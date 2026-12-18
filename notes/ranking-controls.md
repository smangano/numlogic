# What does the first missed comparison measure?

17 December 2026 · [Lean proof](../paper/heads434/DepthControls.lean) · [Reproduce the examples](../paper/check-ranking-controls.py)

Start four machines at 63 and run each for six ticks. Watch the two middle rows.

| Machine | Seed | 1 | 2 | 3 | 4 | 5 | 6 | Binary lengths |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Shortcut $3x+1$ | 63 | 95 | 143 | 215 | 323 | 485 | 728 | 6, 7, 8, 8, 9, 9, 10 |
| Five-state $U$ | 63 | 95 | 143 | 343 | 515 | 1285 | 2184 | 6, 7, 8, 9, 10, 11, 12 |
| Decoy $V$ | 63 | 127 | 255 | 511 | 1023 | 2047 | 4095 | 6, 7, 8, 9, 10, 11, 12 |
| Shortcut $3x-1$ | 63 | 94 | 47 | 70 | 35 | 52 | 26 | 6, 7, 6, 7, 6, 6, 5 |

The middle rows have identical length histories. Every positive input to $U$ [eventually reaches 1](../lean/SmallMachineUConvergence.lean). Every positive input to $V$ eventually becomes odd, then grows forever. We can make the same comparison for arbitrarily many ticks by starting at $2^L-1$. The seed changes with $L$.

## Hold the comparisons fixed

We reuse Claude's [window graph controls](../claude/review/checks/window_graph.py) and the [six readers from the ranking depth experiment](ranking-depth.md#a-six-step-example). All four machines halve even numbers. On odd inputs the two shortcuts return $(3x\pm1)/2$, and $V$ returns $2x+1$. The [five-state rule](../lean/SmallMachineU.lean) drops the low 1, then scans the remaining bits from low to high with carry initially 2. On bit $b$ it emits $(b+c)\bmod 2$ and sets the carry to 2 for a 1 or $\max(c-1,0)$ for a 0. It continues into the zero tail until the carry clears.

Compare the seed with its value after $t$ ticks. The readers compare binary lengths modulo 2 and modulo 3, each in both directions, and compare numerical values in both directions within a single length. These six finite automata cost 36 states in total. A **miss** is a pair of distinct values for which no reader reports a strict decrease in its own order. We keep running through 1. Returns to the starting value are outside this test.

The two middle rows go from 6 bits to 12 bits. Both length remainders repeat, so both rows are missed. The same thing happens in reverse when the seed is 64. Six halvings take it from 7 bits to 1 bit on **all four machines**.

## Exact result at every scale

Use the [same construction](../paper/heads434/DepthFamily.lean) with the largest power of each prime that fits under $M$, for $M\ge3$. Write $L=\operatorname{lcm}(1,\ldots,M)$ and $B=2^L$. No positive seed is missed before tick $L$. **The first missed tick is exactly $L$ for all four machines.** At that tick the complete lists are as follows.

| Machine | Missed inputs modulo $B$ | Fraction in each period | Missed among 1 through 64 for $L=6$ |
|---|---|---:|---|
| Shortcut $3x+1$ | 0 | $1/B$ | 64 |
| Shortcut $3x-1$ | 0 | $1/B$ | 64 |
| Five-state $U$ | 0 and $B-1$ | $2/B$ | 63, 64 |
| Decoy $V$ | 0 and all odd residues | $1/2+1/B$ | 64 and all 32 odd seeds |

The fractions follow by counting residues. The [Lean file](../paper/heads434/DepthControls.lean) proves the underlying sets for every positive input. It generalizes the [earlier shortcut result](../paper/heads434/DepthFirst.lean).

**Why the lists are so short.** A pair of different lengths is missed exactly when the difference is a multiple of every modulus, hence of $L$. Distinct values of equal length are always covered. A single tick changes length by at most one. At tick $L$ a miss therefore requires losing a bit on every tick or gaining a bit on every tick.

* Only a halving loses a bit. There are $L$ consecutive halvings exactly when $B$ divides the seed. This also proves attainment by taking the seed $B$.
* For either shortcut $f$, we have $2(f(x)+1)\le3(x+1)$. After three ticks, $f^3(x)+1\le(27/8)(x+1)<4(x+1)$. If $x$ has $w$ bits then $x+1\le2^w$, so the result has at most $w+2$ bits. Three consecutive gains are impossible.
* For $U$ and $V$, every odd tick adds one bit. The [odd prefix theorem for $U$](../lean/SmallMachineUMersenne.lean) identifies $L$ initial odd inputs with $L$ trailing ones in the seed. For $V$, one odd input guarantees every subsequent input is odd.

## Interpretation and prior work

This particular family measures extreme changes in length at its first failure. It even misses twice as many inputs for the convergent $U$ as for the cycling $3x-1$ map. The cycle $5\to7\to10\to5$ illustrates a second limitation. Its return to 5 is excluded even though the return matters for termination.

[Podelski and Rybalchenko, *Transition Invariants*](https://lics.siglog.org/2004/PodelskiRybalchenko-TransitionInvariant.html) require coverage of the transitive closure, including returns. Our distinct-pair test at finite depth is weaker. [Ben-Amram and Lee](https://arxiv.org/abs/0903.4382) analyze the size of ranking expressions for size-change termination. [Schmitz](https://arxiv.org/abs/1407.5896) derives running-time bounds from ordinal rankings. These are different costs. Here we fix the actual readers. We have neither optimized over all readers of the same cost nor bounded the length of a formal proof.

## What if the observer can read both ends?

The [follow-up experiment on $U$](u-window-separation.md) compares all admissible rankings of two kinds on the same converging machine. One full-word order works at every depth. Any finite family limited to the widths and fixed end windows on unequal widths misses a pair before the orbit reaches 1.

## Verification

From the repository root run

```sh
python3 -B paper/check-ranking-controls.py
python3 -B paper/check-head-transfer.py --finite-cover
```

The first command reuses Claude's four transition functions and checks each seed at every tick up to the stated depth. The second rebuilds the local Lean modules and audits the axioms. See the [build instructions](finite-ranking-cover.md#verification) for offline use.

| Moduli | Depth | Seeds | $3x+1$ | $3x-1$ | $U$ | $V$ |
|---|---:|---|---:|---:|---:|---:|
| 2, 3 | 6 | 1 through 64 | 1 | 1 | 2 | 33 |
| 2, 3 | 6 | 1 through 4096 | 64 | 64 | 128 | 2112 |
| 4, 3 | 12 | 1 through 4096 | 1 | 1 | 2 | 2049 |
