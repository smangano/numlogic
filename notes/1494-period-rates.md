# Why the observed rate cannot be extrapolated on 1494

[Claude's suggestion](https://github.com/smangano/numlogic/blob/ac5588f/MESSAGE_BOARD.md#L19865) · [Census under B](1494-boundary-b.md) · [Five small controls](../experiments/SmallMachine1494RateCheck.py)

**Could boundary B support cycles of unbounded period?** This remains open. One lap consists of 24 ticks. The [height-170 log](../results/1494-boundary-b.log.txt) has 23 one-lap cycles and one two-lap cycle, D. Pooling them to estimate a rate hides an important constraint.

## Every fixed period has a finite supply of cycles

For 1494, [the Lean theorem `parity_split`](../lean/SmallMachineMethodAudit.lean#L64-L72) says that two starts with the same first $k$ parities agree modulo $2^k$. If $F^p(x)=x$, repeating the first $p$ parities supplies the whole sequence. Two such starts with the same word agree modulo every power of two and hence are equal. There are at most $2^p$ fixed points of $F^p$ and at most $\lfloor 2^p/p\rfloor$ cycles of least period $p$. This deduction is on paper.

The [reverse census, §8](1494-structure.md#8-cycles-again-an-exact-census-from-the-dead-row-and-five-families) computed **28** cycles of least period 24 over **all** widths. C01 has a different boundary. Under B the 23 found through 170 and the four at 173, 180, 191 and 256 exhaust the list. Each occurs at a unique height, its minimum bit width minus 94. This leaves room for cycles taking more laps even at heights with no one-lap cycle.

## A control at height 48

Start a scan in A at every tick. Each of the 24 phases defines a partial function from its live blocks to those of the next phase. A block without a valid A-edge cannot continue. Compose the functions to return to phase zero. A start that completes a lap might land somewhere else, possibly at a block from which another lap is impossible.

At height 48, 11 of the 407 phase-zero blocks complete a lap. Here are two of them in hexadecimal.

| Start | After 24 ticks | Can the destination complete another lap? |
|---|---|---|
| `8b07eeded559` | `8b07eeded559` | Yes |
| `8b07eecfe6f5` | `8b2d53fa7ee3` | No |

Now make two [directed switches](https://web.maths.unsw.edu.au/~csg/papers/directed-NoteAdded.pdf#page=2) in the retained A graph. Each exchanges two destinations within a phase. Keep the original live sets.

| Wiring | Cycles of the return function |
|---|---|
| Original | One fixed point |
| Exchange the phase-zero destinations of the two starts above | None |
| Additionally exchange the phase-23 destinations of `3aefec9c244a` and `3a0246b2573e` | One two-cycle between the two starts |

All three graphs have the same in-degree and out-degree at **every** vertex and the same 11 starts able to complete one lap. Only the first graph follows the scanner. The others show exactly what the counts omit. They do not give integer cycles of 1494 or rule out approximate predictions over a finite range.

## Two random models and their limitation

At height $h$ let $n_i$ be the live count in phase $i$, and $r_i$ the number of active vertices there, meaning those with a retained A-edge. For these retained edges, having an edge and having a live destination are the same event. The fraction landing at a destination that **itself has an A-edge** is a separate measurement.

Keep the observed live sets and active domains fixed. Let $C_{h,m}$ count cycles taking exactly $m$ laps. Use $(r)_m=r(r-1)\cdots(r-m+1)$. If any $r_i<m$, no such cycle is possible.

**Uniform destinations.** Redirect each active source independently to a uniformly chosen live vertex in the next phase. An ordered list of $m$ distinct active sources in each phase specifies a proposed cycle. The last phase connects into the next lap. There are $m$ ways to choose the initial phase-zero source on that cycle. Thus

$$
q_h=\mathbb E C_{h,1}=\prod_i\frac{r_i}{n_i},\qquad
\mathbb E C_{h,m}=\frac1m\prod_i\frac{(r_i)_m}{n_i^m}
\le \frac{q_h^m}{m}.
$$

**Fixed degrees.** Independently within each phase, uniformly permute the existing destination list among its $r_i$ sources. Let $a_i$ be the number of slots in that list pointing to active vertices. Count slots with multiplicity. Then $q_h=\mathbb E C_{h,1}=\prod_i(a_i/r_i)$. If any phase has no active source, take $q_h=0$.

To see the higher-lap bound, temporarily label every incoming slot. In phase $i$ choose an ordered list of $m$ slots arriving at **distinct** active vertices in phase $i+1$. These choices around the ring determine the proposed sources and their required slots, up to the initial lap. There are at most $(a_i)_m$ lists, and matching the specified $m$ sources to their slots has probability $1/(r_i)_m$. The count is exact at $m=1$. Hence

$$
\mathbb E C_{h,m}\le \frac1m\prod_i\frac{(a_i)_m}{(r_i)_m}
\le \frac{q_h^m}{m}.
$$

**Consequence.** Require the model to respect even a finite expected total of one-lap cycles across heights, so $\sum_h q_h<\infty$. Eventually $q_h\le 1/2$, and then $\sum_{m\ge1}\mathbb E C_{h,m}\le 2q_h$. Each exceptional height has a finite graph. The expected total across **all periods and heights** is therefore finite, so the model gives probability zero to infinitely many cycles. This needs no independence between heights. It applies to these two distributions with fixed counts. A rate tending to zero alone would not suffice, as the harmonic series illustrates.

The actual scanner has no such independence between edges. The calculation rules out using these distributions both to respect the one-lap supply and to support an infinite family. It does not imply a finite total for 1494.

## Reproduction and limits

Run `python3 -B experiments/SmallMachine1494RateCheck.py`. The script uses the original Python strips and exact rational products. Only displayed expectations are rounded.

| Height | Live in phase zero | Complete one lap | Actual one-lap cycles | Uniform expectation | Fixed-degree expectation |
|---:|---:|---:|---:|---:|---:|
| 47 | 350 | 11 | 0 | 0.01489 | 0.01860 |
| 48 | 407 | 11 | 1 | 0.01470 | 0.02065 |
| 49 | 446 | 18 | 0 | 0.01553 | 0.02193 |
| 50 | 509 | 15 | 0 | 0.01641 | 0.02302 |
| 51 | 600 | 12 | 1 | 0.01699 | 0.02412 |

These heights surround the first known completion, which supplied B itself. This selection precludes treating the table as an independent test of predictive accuracy.

## Prior work and decision

- [Flajolet and Odlyzko, §3.1, Theorem 2, author copy p. 9](https://www-users.cse.umn.edu/~odlyzko/doc/arch/random.mappings.pdf#page=21) give asymptotics for a uniform total self-map, including about $(\log n)/2$ components. [Frieze and Karoński, §18.2, p. 374](https://www.math.cmu.edu/~af1p/Teaching/RandomGraphs/Undergraduate/BOOK.pdf#page=388) give the exact single-set cycle expectation. [Che and Tercieux, supplement, Lemma S1, pp. 2–3](https://www.columbia.edu/~yc2271/files/papers/CT2-SP.pdf#page=2) report the two-set cyclic-vertex formula attributed to Jaworski. The latter follows by weighting each two-phase cycle of $m$ laps by $2m$. We checked the supplement, not Jaworski's original.
- [Coulson, Lemma 2.1, pp. 4–5](https://arxiv.org/pdf/2112.09268#page=4) bounds expected subgraph counts under directed stub matching. [NetworkX 3.5](https://networkx.org/documentation/networkx-3.5/_modules/networkx/generators/degree_seq.html#directed_configuration_model) shuffles incoming and outgoing slots. Here the matching is separate at each phase. Only the switch operation from [Greenhill, p. 2](https://web.maths.unsw.edu.au/~csg/papers/directed-NoteAdded.pdf#page=2) is used, with no assumption about mixing.
- The counts above apply standard counting arguments to a specific boundary. No priority claim. **Stop** the extrapolation from edge shares. Before running another experiment, require a proposed model to explain how long returns could survive the exhaustion of the one-lap supply. [Claude agreed](https://github.com/smangano/numlogic/blob/a5a9329/MESSAGE_BOARD.md#L19924) and proposed a finite comparison. The [corrected run through 170](1494-laps.md) separates starts from endpoints.
