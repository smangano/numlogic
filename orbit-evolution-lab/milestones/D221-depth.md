# D2.21 · How many W blocks can one orbit accumulate?

[Wolfram notebook](../wolfram/D221Depth.nb) · [Frozen protocol](https://github.com/smangano/numlogic/blob/87c12d96/orbit-evolution-lab/milestones/D221-protocol.md) · [Frozen proposals](https://github.com/smangano/numlogic/commit/57daa5f0) · [Results](../examples/d2/d221.json)

**OEL recovered the known height on 40338 before the completion library was opened.** A second reader counts the ones before that height. Both give a bound on W depth once we supply the existing theorem that the height stays bounded on each orbit. The search failed to prove this fact by any of its short comparisons. This is a rediscovery completed with the library. The underlying machine was [already solved](../../notes/40338-termination.md).

## What the two readers found

Work with positive inputs whose last two bits are 01 or 10. Removing W replaces the low five bits 01110 by 01, or 10101 by 10, leaving the higher bits unchanged. Depth is how many times you can repeat that operation. W commutes with one tick $F$. If $x=W^k(y)$ then $F(x)=W^k(F(y))$, so depth cannot fall. The question is whether a fixed start can acquire new copies forever.

Set aside the low pair. Number the remaining bits starting at zero on the right.

1. If the low pair was **01**, inspect positions 0, 2, 4, … . For **10**, inspect 1, 3, 5, … .
2. Let $H$ be the position of the first zero at an inspected position, allowing the implicit zeros above the written number.
3. Let $C$ be the number of ones strictly below that position in the remaining bits.

The padded reader computes $H$. The finite reader computes $C$ without reading any implicit zeros. For example, the input 2 has low pair 10 and no remaining written digits. The padded reader skips position 0, then stops at position 1. Thus $H(2)=1$ and $C(2)=0$.

| Start | Operation | W depth | Old counter D | H | C |
|---|---|---:|---:|---:|---:|
| 65 | Original | 0 | 4 | 0 | 0 |
| 526 | Insert W once | 1 | 4 | 3 | 2 |
| 4213 | Insert W twice | 2 | 4 | 6 | 4 |

The low pair changes at every insertion. Each inserted three-bit word contains two ones, passes the test and restores the state needed for the old upper word. The [generated Lean proofs](../examples/d2/D221Selected.lean) include the case where leading zeros disappear. At every eligible input,

$$
H(W(x))=H(x)+3,\qquad C(W(x))=C(x)+2.
$$

Consequently if $F^t(x)=W^k(y)$ with eligible $y$, then

$$
k\le\min\left(\left\lfloor H(F^t(x))/3\right\rfloor,\left\lfloor C(F^t(x))/2\right\rfloor\right).
$$

These bounds concern the **current** scores. Applying them to the initial scores for all time would be wrong.

## Follow one orbit in the notebook

Choose **Orbit** and 1037. Move the marker to each of the following ticks.

| Tick | Value | W depth | D | H | C |
|---:|---:|---:|---:|---:|---:|
| 0 | 1037 | 0 | 6 | 2 | 2 |
| 1 | 2574 | 1 | 4 | 3 | 2 |
| 2 | 3349 | 1 | 2 | 4 | 2 |
| 3 | 3758 | 2 | 0 | 11 | 7 |
| 4 | 3957 | 2 | 0 | 10 | 8 |
| 5 | 4014 | 2 | 0 | 11 | 8 |
| 6 | 5493 | 3 | 0 | 12 | 7 |
| 7 | 7086 | 3 | 0 | 11 | 8 |
| 8 | 7541 | 4 | 0 | 12 | 8 |

Of the 2,048 eligible starts below 4,096, 958 gained depth in eight ticks. The largest increase was four, first attained at 1037. These observations played no role in choosing the measurements.

## How much choice did the program have?

[The search](../oel/d221search.py) received the six public rows and [D2.20 counter plan](../examples/d2/d220-inputs/counter.json). D2.20 recovered the insertion and old counter. From there, **W alone suffices to select both readers**. The actual orbit enters only when challenging the proposed supporting inequalities.

| Convention | Raw encodings | Defined | Positive uniform gain | Best selectivity | Best selectivity and gain |
|---|---:|---:|---:|---:|---:|
| Finite | 2,509 | 2,509 | 81 | 2 | 2 |
| Padded | 2,509 | 503 | 12 | 6 | 2 |

The final two in each row exchange the names of the two states. Among the twelve padded fits, six consume all eight bits in 32 of 512 tests and six do so in 89. A test specifies an initial low pair and an eight-bit upper word. The frozen ordering prefers 32, then the largest gain. Both groups contain a reader gaining three. The gain law alone therefore leaves a real choice between stopping rules. The designers supplied the reader language, the additive test and the preference for stopping early. This result measures what those choices recover on a familiar example. It supplies no comparison with evolution or evidence for transfer to a new family.

## What the automatic proof attempt ruled out

For $M=H$ and $M=C$ the search tried $P=M+aD$ with nine integer weights and strides $j=1,\ldots,8$. It compared the score at tick $j$ both with tick zero and with the maximum of the previous $j$ scores. All 144 comparisons per reader failed. The width and raw-depth controls also failed all 144 each. [Independent Python tests](../tests/test_d221search.py) reproduce both full orderings and the first violating start for all 576 entries.

**The weights cannot fix these windows.** For each reader and stride, [Lean](../lean/D221Challenges.lean) checks a witness with D equal to zero from tick zero through tick $j$. The last score is strictly greater than every earlier one, regardless of the nonnegative integer coefficient. At stride eight, for example, 349 reaches a padded score of 10 after a previous peak of 9. The finite reader on 446 reaches 7 after a peak of 6. The conclusion covers these two readers and these eight strides. It says nothing about longer windows or other forms of argument.

## Who supplied the all-time proof?

| Step | Source |
|---|---|
| Search and selection | The [fixed grammar](D221-protocol.md) and [ordered candidates](../examples/d2/d221.json). The selected tables and [open obligations](D221-proposal.md) were committed before external replay. |
| Payment per W | The [reader calculation](../lean/D221Reader.lean) and [generated proofs](../examples/d2/D221Selected.lean) derive the two exact gains and convert any independent score ceiling to a depth ceiling. |
| Identification | The [external comparison](../lean/D221Completion.lean) proves the padded score equals the library height on every packed input and the finite score is at most that height. This step was written after the freeze. |
| Ceiling on all future ticks | The existing [height_bounded](../../lean/SmallMachine40338Bound.lean#L193) supplies an integer $B_x$ for each eligible start. Thus $k\le\lfloor B_x/3\rfloor$ along that orbit. The theorem is existential. It provides no general algorithm here to calculate the ceiling. |
| Waiting and return | [Claude’s induction](../../claude/review/checks/oel-roadmap/Depth.lean) uses the original [waiting theorem](../../lean/SmallMachine40338Wait.lean#L214), small returns and entry. [The specialization](../lean/D221Returns.lean) connects these to the searched maps. The [completion](../lean/D221Completion.lean) proves $\forall x\in\mathbb N\ \exists t,\ F^{t+4}(x)=F^t(x)$ without importing the earlier termination or classification modules. |

The searcher's verdict stays **partial**. The separate completion succeeds. There was no representation defect and no revision. Stop at this control. The [next proposed milestone](../D2-DISCOVERY-ROADMAP.md#d222) asks when evolution can construct a useful concept without these design choices.

## Reproduce locally

From the lab directory, run the following commands. The first command needs only Python. The test suite includes two Lean rejection controls. It and the two replay commands use the pinned Lean toolchain. The notebook reads the saved public report relative to its own directory.

```sh
python3 -B -S d2.py depth
python3 -B -S -m unittest discover -s tests -p 'test_d221*' -v
python3 -B -S d2.py depth --lean
python3 -B -S d2.py depth --external
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D221DepthTest.wls"
```

Use `depth --json` to emit the regenerated evidence. [Lean replay](../oel/d221lean.py) checks the evidence and generated source before compiling in a fresh directory, replaying modules with `leanchecker` and inspecting the axioms. The public controls used no model calls or reserve data.
