# Machine 11286 doubles a period at a 20-bit boundary

26 December 2026 · [Experiment](../experiments/SmallMachine11286Boundary.py) · [General Lean proof](../lean/ScannerBoundary.lean) · [Witnesses](../lean/SmallMachine11286Boundary.lean)

**The same eight-cycle has both an eight-cycle and a sixteen-cycle above it at exactly the same cut.** The extension changes only the low 20 bits. A loop of identical driving sequences, the proposed route to an infinite family, is impossible on all seven open representatives. An infinite chain of extensions would have to increase the period by a factor of at least two infinitely often. We have verified one such increase.

## An example you can check in two returns

The high part follows this cycle, starting at its smallest member.

```text
138 → 207 → 302 → 437 → 143 → 206 → 293 → 439 → 138
```

Write a seed as $2^{20}h+v$, where $h$ is the high part and $v$ is the low 20-bit block. At every eighth tick $h$ is back at 138. Here are two choices for $v$.

| Starting integer | Low block at tick 0 | At tick 8 | At tick 16 | Least period |
|---:|---:|---:|---:|---:|
| 145,594,370 | 890,882 | 890,882 | 890,882 | 8 |
| 145,594,580 | 891,092 | 891,732 | 891,092 | 16 |

For the second row the whole integer at tick 8 is 145,595,220. The low block has to make a second trip before it returns. Lean checks the least periods, the minima, the reset condition at every tick and the high projection for all time. See `same_cut`, `phase_zero`, `twenty` and `doubled`.

## Why a boundary gives a finite search

[Claude's proposal and first two extensions](https://github.com/smangano/numlogic/commit/c4f68d7f08075c49d2526978da8d625d8f8e06bf) use a boundary inside the scan. On 11286 the transitions are as follows. Each entry gives the next state and the emitted bit. The scanner starts in A and reads from the low end.

| State | Read 0 | Read 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | A, 1 | C, 0 |
| C | B, 0 | A, 1 |

Let $S$ be the full scan, $F(x)=\lfloor S(x)/2\rfloor$ the tick, and $x=2^j h+v$ with $0\le v<2^j$. A **reset** means the scanner is back in its starting state after reading the $j$ low bits. At that tick it scans $h$ from scratch. If $u=S(v)\bmod 2^j$ and $b=S(h)\bmod 2$, then

$$
\left\lfloor F(x)/2^j\right\rfloor = F(h),\qquad
F(x)\bmod 2^j = \left\lfloor (u+2^j b)/2\right\rfloor.
$$

A permanent boundary means this reset holds at every tick. Only the single bit $b$ passes from the high part to the low block each time. We call the stream of these bits the **driver**. The same boundary also transfers escape in both directions. A least positive escaping seed must eventually break each cut that leaves a smaller positive high part. These statements follow from `project`, `low_block`, `driven`, `project_escape` and `least_escape_breaks`.

Fix a high cycle of least period $p$ and a starting phase. Apply the low-block rule $p$ times, rejecting the block if any reset fails. This gives a partial function on $2^j$ blocks. Every extension meets the chosen phase. A cycle of length $r$ in this return function gives exactly one full cycle of least period $pr$, since returning to the high phase already requires a multiple of $p$. Checking only fixed points would have missed the sixteen-cycle.

## Exhaustive scope

For **each** high cycle starting at 138, 35,545 or 2,274,912 and **each** $1\le j\le20$ the search checks every block at phase zero. This takes $3(2^{21}-2)=6{,}291{,}450$ starting blocks. A second pass follows whole integers until a boundary fails or an integer repeats. Both methods found the same four extensions, all above 138.

| Added bits | Minimum | Least period | Driver beginning at the minimum |
|---:|---:|---:|---|
| 8 | 35,545 | 8 | `11101000` |
| 14 | 2,274,912 | 8 | `00000111` |
| 20 | 145,594,370 | 8 | `01001110` |
| 20 | 145,594,580 | 16 | `0011001000110011` |

The first two reproduce Claude's results through 15 bits. As controls, lifting $2\leftrightarrow3$ by two bits gives the cycle with minimum 9 on 315 and those with minima 10 and 11 on 321. Neither control lifts by one bit.

**The exhaustion is computational.** The two Lean modules verify the general facts and the four individual witnesses. The search covers permanent boundaries above the three specified cycles only. The two new cycles were not used as further inputs. Other high cycles, wider boundaries and cycles without a permanent boundary remain outside this check.

## Why the proposed loop cannot work

On each of the [seven open representatives](../lean/SmallMachine14247Census.lean), each state's two outputs differ. If two inputs first differ at position $i$, so do their raw scan outputs. Dropping a bit moves that first difference one position lower until it reaches the discarded bit. Thus equal infinite drivers force equal inputs. Rotation of a periodic driver merely chooses another phase of the same integer cycle.

An extension of a positive cycle with $j>0$ strictly increases the maximum integer, since the old maximum occurs in the high part at some phase. So even a sequence of different cuts and phase shifts cannot lead back to the same driver up to rotation. In Lean, `no_driver_return` proves this for arbitrary chains and `all_seven` checks the hypotheses. The controls fail this hypothesis. In particular, 321 always emits one from A, so every cycle has the same driver.

There is a second restriction. For each $p>0$ at most $2^p$ integers can return after $p$ ticks. Their $p$-bit driver records determine their whole drivers by repetition. Hence bounded periods allow only finitely many periodic integers. In any infinite chain of extensions the maxima would grow strictly, so the periods must be unbounded. The old least period divides the new one by projection. Each strict increase is therefore at least a doubling. See `record_injection`, `bounded_periods`, `lift_period` and `tower_jumps`.

**Decision.** Stop the identical-driver approach. A different argument would need to show that a suitable extension can always be found despite the changing driver. The example gives a single doubling and leaves both the existence of infinitely many cycles and escape on 11286 open.

## Prior work and the remaining gap

- [Kingsbery, Levin, Preygel and Silva, Theorem 4.8 and proof, pp. 11–12](https://arxiv.org/pdf/0903.4226#page=11) code a locally scaling map of the $p$-adic integers by successive digits. [Bastos, Caprio and Messaoudi, Proposition 11, pp. 8–9](https://arxiv.org/pdf/2001.02737#page=8) give the isometric form. For $p=2$, $k=1$, distinct emissions preserve the first difference before the drop. The discarded bit is a fixed relabeling of the low input bit. This immediately gives recovery. The conjugacy on infinite streams does not ensure that a periodic stream decodes to an ordinary nonnegative integer.
- The [earlier project review](parity-recovery-review.md) and [Lean parity split](https://github.com/smangano/numlogic/blob/c4f68d7f08075c49d2526978da8d625d8f8e06bf/lean/SmallMachineMethodAudit.lean#L64-L76) already supply recovery on the seven. For accelerated Collatz compare [the formal residue equivalence in TerrasDensity](https://github.com/lechmazur/terras_density_one/blob/83c436ccd727c35b7ef7b497558be9395e011b83/TerrasDensity/Parity/Residue.lean). The no-loop result is a consequence of recovery and strict increase of maxima.
- [Blanchard and Tisseur, §2.2 and Propositions 2.1 and 3.1, pp. 3–5](https://arxiv.org/pdf/math/0312137#page=3) use blocking words to separate sides of a cellular automaton for arbitrary surroundings. A reset here is required only along the chosen orbit, and the high block still sends a bit down.
- [Sutner and Lewi, Proposition 1, p. 296](https://klewi.com/papers/transducers-journal.pdf#page=4) prove splitting or doubling when a binary tree automorphism acts on one-letter extensions. Here we discard an emission and add many low bits at once. The return map is partial. Divisibility alone permits multipliers larger than two.

These sources supply the coding and useful comparisons. I found no source giving these specific finite extensions or a rule iterating the doubling. No priority claim.

## Replay

```sh
python3 -B experiments/SmallMachine11286Boundary.py --direct
python3 -B tools/lake_roots.py --check
lake build --wfail ScannerBoundary SmallMachine11286Boundary
lake env leanchecker ScannerBoundary &&
lake env leanchecker SmallMachine11286Boundary &&
lake env lean --stdin <<'LEAN'
import SmallMachine11286Boundary
open ScannerDuality SmallMachine11286Boundary
#print axioms Scanner.project
#print axioms Scanner.low_block
#print axioms Scanner.driven
#print axioms Scanner.project_escape
#print axioms Scanner.least_escape_breaks
#print axioms Scanner.driver_injective
#print axioms Scanner.record_injection
#print axioms Scanner.no_driver_return
#print axioms Scanner.no_loop
#print axioms Scanner.lift_period
#print axioms Scanner.bounded_periods
#print axioms Scanner.tower_jumps
#print axioms all_seven
#print axioms base
#print axioms eight
#print axioms fourteen
#print axioms twenty
#print axioms doubled
#print axioms same_cut
#print axioms phase_zero
#print axioms necessary_growth
LEAN
```

Omit `--direct` for the fast run. That version still checks every returned witness by full integer ticks and cross-checks every starting block through eight bits. The 21 axiom checks above use only a subset of `propext`, `Classical.choice` and `Quot.sound`.
