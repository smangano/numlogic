# Can Lean check a grouping that a program supplies?

[Checkpoint brief](M15-abstraction-estimate.md#effort-and-checkpoints) · [Generic proof](../../lean/OELCoverage.lean) · [Submitted data](../../lean/OELCoverage1494Data.lean) · [Meaning of the data](../../lean/OELCoverage1494.lean) · [Prior art](../../PRIOR_ART.md#checking-a-submitted-graph-and-protecting-random-entrants)

**Yes, for one tick on a stated set of inputs.** A program can submit a reader that groups binary words, a graph of allowed transitions between groups and an upper bound on each change in a measurement. Lean can verify the claim for arbitrarily long inputs directly against the scanner. The demonstration uses a hand-designed reader and a known restriction on the open machine 1494. No evolutionary search ran here.

## What the example proves

Read the following strings in the usual order, highest bit first. The stars stand for arbitrary finite strings, including the empty string. They can differ on the two sides.

~~~text
       input                next value
       1110100*     ──→     1011*           loses at least two bits

 116   1110100      ──→     10110       22
1869   11101001101  ──→     101111101  381
1868   11101001100  ──→     101100010  354
~~~

The last two inputs occur after [three successive width gains](../../notes/1494-arrivals.md#a-low-bit-still-matters). The next step is forced to shrink even if we know nothing about the lower bits. This checks the last step of the [earlier growth restriction](../../notes/small-machines.md#4b-how-far-can-an-input-climb). It gives no guarantee that an orbit reaches this set of inputs, visits it often or eventually cycles.

The reader tracks partial matches of the two reversed patterns as the scanner runs from low to high. It assigns label 1 to the input pattern, label 2 to the output pattern and 0 elsewhere. It charges one unit per digit. The **guard** selects words in the first group. The graph contains exactly one edge, from 1 to 2 with bound −2.

The [interpretation proof](../../lean/OELCoverage1494.lean) matters. A program could pick a guard containing only 116 and pass a nonemptiness test. Lean proves both directions of the intended guard and target tests, and proves the measurement equals binary width. In particular, `top_drop` uses the ordinary condition that dividing the input by some power of two, rounding down, yields 116. Its statement makes no reference to the generated states.

## What the checker accepts

For a scanner from [SmallMachineSlow](../../lean/SmallMachineSlow.lean) whose zero tail flushes in two wires, set $y=F(x)$. A finite reader starts in a specified state, reads the canonical bits of a word low first, accumulates signed integer charges and adds a final fee. Zero has no digits. The final state supplies a group label. Multiple final states may share a label. The guard tests the final input state.

[Checked.sound](../../lean/OELCoverage.lean) proves that for every guarded input there is an edge from its label $i$ to the successor label $j$ with bound $b$ satisfying

$$
H(y)-H(x) \le b.
$$

A missing edge rejects the transition. A graph may contain extra edges. If a separate proof also gives $b+p(j)\le p(i)$ on every edge, `Covers.priced` gives $H(y)+p(j)\le H(x)+p(i)$ on guarded inputs. Nonincrease alone leaves termination open.

### How one finite table covers arbitrary words

1. Check a witness for the guard and check inputs 0 and 1 directly. On longer words, consume the first input bit and discard its output as the real tick does.
2. At each cut through a word, keep the scanner state, input and output reader states, and a flag guessing whether **all** remaining output bits are zero. Store an upper bound on output charges minus input charges accumulated so far.
3. Check both initial guesses and every consistent continuation for each possible next bit. A zero below a higher one advances the output reader. Once only padding remains, freeze that reader. An incoming credit may be smaller than the stored bound at its destination.
4. Check every possible ending by feeding the last input 1 and processing the scanner flush. Verify the guard, edge and bound with the final fees. For any real input the true emptiness flags form a consistent path. Induction on the remaining input proves coverage.

The [Python producer](../oel/coverage.py) keeps the greatest credit seen at each cut and one prefix attaining it. This lets it return concrete failures. A positive credit cycle may defeat this producer, even outside the guard. In that case it reports **unsupported**, which is inconclusive. The [emitter](../oel/coverage_lean.py) supplies data to Lean. Neither the search for the table nor a sample of observed orbits is trusted. The generic proof imports only the scanner module. It has no access to the old 13814 frame graph.

## Results and limits

- The 12-state reader used **80** of $3\times12\times12\times2=864$ possible cut keys. Credits ranged from −4 to −1. `decide +kernel` accepted the table.
- The tick $116\to22$ rules out deleting the edge or tightening its bound to −3, **for every proposed certificate**. Lean also rejects an empty guard and the saved table with its first row removed.
- A second control uses the halving machine, a two-state reader, negative and positive charges, nonzero final fees, three edges and a guard accepting every input. Its four rows cover the dropped bit and the short cases, including zero.
- On the Studio with Lean 4.29.0, separate `leanchecker` processes took 0.95 seconds wall time for the generic proof and 1.59 seconds for the 1494 data module (0.96 user and 0.49 system seconds for the latter). These are individual replay measurements including process overhead. They exclude generation and elaboration. The interpretation and rejection module took 2.43 seconds wall time in a separate replay.

**Checkpoint passed.** A single replay fits inside the [earlier 120 CPU-second allowance](M15-scoring-protocol.md). Table lookup scans a list, so verification may grow quadratically with the number of rows. This measurement cannot justify checking every birth in Lean. The full 13814 phase, fixed-tail and marked-position argument, a population driver and transfer to other problems remain outside the checkpoint.

## How this helps discovery

The previous experiment supplied the graph. A program could succeed by recovering prices on a graph we already understood. Here the reader and graph are replaceable data. The next evaluation should record three separate outcomes.

| Question | Evidence to keep |
|---|---|
| What did the search contribute? | Identify the supplied hypotheses, the proposed grouping and the strongest verified statement. Compare the statement with known results after removing state renamings, redundant distinctions and weakened bounds. |
| Did that contribution help later? | Archive checked partial laws with their domains. Replay a later proof with and without the helper, or reuse it on a different target. Count a complete proof separately from a local lemma. |
| What did it cost? | Report proposals, CPU, memory and verification cost for each method under comparable budgets. Faster recovery is useful calibration. A slower method can still supply the only new useful lemma. |

Freeze the mathematical target outside the candidate. Require a proof that the proposed guard includes the intended domain and that the measurement means what the target says. Otherwise a singleton guard or a constant measurement can make a task arbitrarily easy. Any claim of mathematical novelty requires the usual literature and independent review.

## Replay

From the repository root, with Python 3.10 or newer and the pinned Lean toolchain, run

~~~sh
python3 -B tools/lake_roots.py --check
lake build --wfail OELCoverage1494
(cd orbit-evolution-lab && python3 -B -m unittest discover -s tests -p test_coverage.py -v)
(cd orbit-evolution-lab && python3 -B -m oel.coverage_lean) | cmp - lean/OELCoverage1494Data.lean
(cd orbit-evolution-lab && python3 -B -m oel.coverage_lean --signed) | lake env lean -DwarningAsError=true --stdin
lake env /usr/bin/time -p leanchecker -v OELCoverage
lake env /usr/bin/time -p leanchecker -v OELCoverage1494Data
lake env /usr/bin/time -p leanchecker -v OELCoverage1494
lake env lean --stdin <<'LEAN'
import OELCoverage1494
#print axioms OELCoverage.Checked.sound
#print axioms OELCoverage.Covers.priced
#print axioms OELCoverage.Submission1494.checked
#print axioms OELCoverage.Submission1494.top_drop
#print axioms OELCoverage.Submission1494.missing_impossible
#print axioms OELCoverage.Submission1494.too_strict_impossible
LEAN
~~~

The six declarations above use only `propext` and `Quot.sound`.
