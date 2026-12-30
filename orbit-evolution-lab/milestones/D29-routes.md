# D2.9 · How much memory do the two routes into zero require?

**A low-first reader needs at least 84 states to distinguish the routes and at least 99 for a clock.** Both bounds are [kernel-checked in Lean](../examples/d2/D29Routes.lean). A machine with six bits of state has at most 64 states. Even the simpler of these tasks therefore takes at least seven bits in our model.

[Wolfram notebook](../wolfram/D29Routes.nb) · [Frozen protocol and sources](https://github.com/smangano/numlogic/blob/bbc8669/orbit-evolution-lab/milestones/D29-protocol.md) · [All prefix sets](../examples/d2/d29-routes.json) · [Proof checker](../lean/OELRoutes.lean) · [Invariant and clock corollaries](../examples/d2/D29Meaning.lean)

## What must the reader do?

Scanner 14031 has two entrances to zero, $1\to0$ and $2\to0$. There is also a step $0\to1$, so following a trajectory past its first zero can hide the entrance we care about.

A deterministic reader starts in the same state on every input. It reads the binary digits of the starting number once, low bit first, up to and including its highest 1. Zero is the empty word. The final state gives its answer. There is no free position counter or length input. One reader must handle every width.

| Task | Requirement | States forced after eight low bits | States forced using several prefix lengths |
|---|---|---:|---:|
| Route | Distinguish any start first entering zero via 1 from any first entering via 2 | 23 | **84** |
| Positive clock | Advance one phase on every step from a positive input | 23 | **99** |

For the route problem, starts that never reach zero impose no requirement. The theorem even allows different answers within a route as long as the two sets of answers are disjoint. In particular, any label preserved on all steps from $x>2$ that distinguishes 1 and 2 solves this problem. The [Lean corollary](../examples/d2/D29Meaning.lean) proves the implication by following the label until the last positive term.

A Positive clock satisfies $c(F(x))=(c(x)+1)\bmod g$ for $x>0$, with $g\ge2$. The step out of zero is exempt. The [D2.8 cycle proof](../examples/d2/D28Clocks.lean#L172-L182) on $23\to57\to116\to23$ forces $g$ to divide three. Thus $g=3$. If the first zero is at tick $t$, then $c(x)-c(0)\equiv -t\pmod 3$. We use this necessary condition only on starts that actually reach zero. D2.8 had excluded clocks through four states by enumerating readers.

## Why two prefixes need different states

The strings below are in **reading order**, with the low bit on the left. Append the same final bit to two different prefixes.

| Low prefix | Common ending | Completed number | Path | Entrance | Phase relative to zero |
|---|---|---:|---|---:|---:|
| `01` | `1` | 6 | $6\to14\to2\to0$ | 2 | 0 |
| `11` | `1` | 7 | $7\to1\to0$ | 1 | 1 |

If the reader had reached the same state after `01` and `11`, the final 1 would force it to answer both alike. A reader for either task must already remember a difference before that last bit. Try **Work through 6 and 7** in the notebook, then enter 2 for the high part. The same two prefixes now make 10 and 11, which agree on both answers. One distinguishing ending suffices.

For the full proof a prefix is a pair $(k,p)$ consisting of exactly $k$ low bits with value $0\le p<2^k$, including any padding zeros. An ending is the canonical binary word for $h\ge1$. Together they give $p+2^k h$. Connect two prefixes if **some common** $h$ forces different answers. Every pair in a clique is connected, possibly by a different ending. A clique with $s$ vertices therefore forces $s$ distinct reader states. This is the standard [Myhill–Nerode argument](D29-protocol.md#baseline-and-attribution) applied to partial labels.

## Why the two questions separate

[The common scanner law](../experiments/groupings-sixth/ScannerStarts.lean#L18-L44) gives a width change of $+1$ or $-2$ whenever $x\ge2$. Both equal 1 modulo three. The exceptional final step $1\to0$ changes width by $-1$. Summing changes to the first zero gives

$$-t\equiv \operatorname{width}(x)+\mathbf{1}_{\text{entrance via 1}}\pmod 3.$$

At a fixed cut, the same ending makes inputs of equal width. Different routes are then equivalent to different required phases. This explains the identical curves in **Cuts**. For different prefix lengths the width term can cancel or create a phase difference.

* Append 1 to the empty prefix and to `0`. Inputs 1 and 2 use different entrances but each takes one tick.
* Append 1 to the empty prefix and to `1`. Inputs 1 and 3 both enter via 1, but take one and three ticks.

The Lean certificates use actual hitting times, so they are independent of the width argument. Neither mixed-length bound transfers to a reader that gets the input length or the current position for free. The single-cut argument still works with a free position counter alone.

## Results and limits

The [search](../oel/d29.py) used every positive start below $2^N$ for each $N$ from 4 to 16. At 16 bits, **2,327** reached zero via 1, **15,005** via 2, and **48,203** repeated away from zero. Those are counts of starts. Every start was decided within 121 ticks, well inside the 1,024-tick limit. Intermediate values were never truncated to the input width.

| Maximum width | Best single cut, either task | Route clique | Clock clique |
|---:|---:|---:|---:|
| 4 | 2 | 4 | 5 |
| 6 | 4 | 7 | 9 |
| 8 | 6 | 13 | 14 |
| 10 | 7 | 19 | 25 |
| 12 | 10 | 34 | 38 |
| 14 | 14 | 52 | 59 |
| 15 | 17 | 61 | 74 |
| 16 | 23 | 84 | 99 |

At 16 bits a proper coloring of the mixed route graph uses 84 colors. This proves **84 is the largest route clique in this sample**. The analogous clock coloring uses 100, placing its maximum clique between 99 and 100 by these certificates. A coloring groups compatible histories without supplying consistent transitions on the next bit. Neither coloring gives an upper bound on reader size.

The distinction matters for OEL. With the same low-first representation, a three-state width clock suffices on 1494. On 14031 the one exceptional edge already forces a much larger memory budget for any repair. These certificates rule out small readers without enumerating their transition tables. They leave open whether any finite reader suffices or whether every orbit eventually repeats. We stopped at the [agreed width](D29-protocol.md#locked-comparison).

## Reproduction and trust

From `orbit-evolution-lab` run

```sh
python3 -B -S d2.py routes > /tmp/d29-routes.json
cmp /tmp/d29-routes.json examples/d2/d29-routes.json
python3 -B -S d2.py routes --check examples/d2/d29-routes.json --lean > /tmp/D29Routes.lean
cmp /tmp/D29Routes.lean examples/d2/D29Routes.lean
python3 -B -S -m unittest discover -s tests -p 'test_d29*.py' -v
WolframKernel -noinit -noprompt -script wolfram/D29RoutesTest.wls --full
```

* **Python** regenerates the panel. The [independent checker](../oel/d29verify.py) reads the scanner with a separate loop, checks every pair by trying positive completions, reconstructs all 286 graphs and validates the colorings. Omit `--lean` for this check alone.
* **Lean** verifies the 23-, 84- and 99-prefix witnesses. Each row stores the prefix length, its value and facts giving a common ending, first hitting time and entrance. The [generator](../oel/d29lean.py) keeps the first distinguishing ending per pair. The checker proves the four-bit acceleration agrees with the original scanner, verifies all selected paths, then proves the state lower bounds by pairwise distinctness. Replay uses `decide +kernel`, `leanchecker` and an axiom audit. The counts, graph colorings and search optimality are outside this proof.
* **Wolfram** recomputes the selected paths offline. The [full test](../wolfram/D29RoutesTest.wls) checks the notebook controls, all 65,535 starts and 26,590 pair comparisons including repeats across cuts and widths. See the [notebook guide](../wolfram/README.md).
