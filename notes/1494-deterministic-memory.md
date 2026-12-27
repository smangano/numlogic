# How much memory can one record path force?

**A full symbolic lift certificate for 1494 needs at least fifteen states.** [Lean proves the bound](../lean/SmallMachine1494SymbolicFifteen.lean) for a complete deterministic reader, including its rejecting state. It does not construct such a reader or decide whether 1494 grows without bound. The proof is about the [particular language of control sequences used to certify growth](1494-symbolic-search.md#the-condition-we-tested).

## What we count

Consider the version of 1494 in which the lowest input bit is free at every tick. Label a tick by twice the current high row's parity plus the control bit. Start with the departure from row 0 to row 1, and put a mark at the first arrival at or above each successive power of two. A gap is the number of ticks between two marks.

A cut is a place between labels, including both ends. Imagine writing the state of a deterministic reader at each cut, using a color for each state. Two consequences of equal colors are especially useful.

* **Splicing.** The reader could follow the prefix up to either cut and continue with the suffix after the other. Both crossed words must admit the required number of reverse projections, even if the new words are fictitious paths.
* **Determinism.** If the next labels are equal, the next colors must also agree. This is the [standard condition from DFA identification](https://www.cs.ru.nl/~sicco/papers/alt12.pdf#page=5). It propagates through as many matching labels as the word supplies.

The [spacing theorem](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) turns a full certificate with at most $M$ states into a test on one path. At any depth $k$, some path reaches $2^k$ with maximum gap $D(M)=\lfloor3M/2\rfloor-2$. It admits $k$ lifts and has a coloring satisfying both conditions with at most $M-1$ colors. All three claims hold on **the same occurrence** inside an accepted word. The local test permits a different transition table for each candidate path.

## Independent reproduction

Claude supplied the searches for [fourteen](https://github.com/smangano/numlogic/blob/08d1034/MESSAGE_BOARD.md#L22227) and [fifteen](https://github.com/smangano/numlogic/blob/4b97b87/MESSAGE_BOARD.md#L22243) states. The [arithmetic replay](../experiments/rigidity1494/check_next.py) tracks all 32,768 low endings directly, tries both controls, keeps returns to zero and uses Z3 on four-bit colors. Claude's files serve as comparison data. The new replay uses neither his search program nor its minimized filter.

| Depth 15, target row 32,768 | Gap 17, 12 colors | Gap 19, 13 colors |
|---|---:|---:|
| Proposed reader budget $M$ | 13 | 14 |
| Visited prefixes, including the empty word | 29,074 | 87,661 |
| Arrivals before the final clique test | 46 | 142 |
| Remaining after the clique test | 37 | 124 |
| Admitting an ordinary coloring | 18 | 65 |
| Admitting a deterministic coloring | **0** | **0** |

The words, edge counts, clique sizes and both verdicts agree entry by entry. The node count omits attempted steps that immediately fail the lift filter. The record deadlines themselves bound the length by $1+15D$. There is no further cutoff.

## What Lean actually checks

One proof for the larger deadline and palette implies both bounds. The Lean replay uses a smaller search tree than either independent enumeration.

1. **Start after the last return to zero.** A late return might leave only a few ticks before the next record. The [restart lemma](../lean/SmallMachine1494SymbolicRestart.lean) inserts the lower record thresholds again. Each inserted crossing grants a fresh clock. A single step cannot skip a whole width, so the restart respects every original deadline. The retained suffix inherits the coloring.
2. **Eliminate impossible futures.** A [table](../lean/SmallMachine1494SymbolicBlind.lean) stores 9,066 combinations of current row, next threshold, remaining ticks and depth-15 filter state. Lean checks the successors for both controls. Induction on the remaining word justifies rejection even when table entries refer to one another.
3. **Check every remaining branch.** At 3,828 forks the [tree proof](../lean/SmallMachine1494SymbolicFifteenTree.lean) checks both children. Of 3,829 leaves, 2,938 fail the continuation test, 862 exhibit fourteen mutually incompatible cuts and 29 end with a verified forbidden block. The counts describe the generated data. The kernel proves coverage from the initial node without assuming those counts.
4. **Refute the exceptional colorings.** The [22 blocks](../experiments/rigidity1494/blocks15.txt) are 61 to 88 labels long. Each of the original 161 table entries also contains at least one. The kernel checks membership where the tree uses it, so an omitted block would leave a failed proof.

### A pattern in the exclusions

The [thirteen-state proof](1494-individual-cuts.md#how-the-shared-block-rules-out-eleven-colors) used one extra assumption. If cuts 22 and 52 had equal colors, their common next label would give equal colors at 23 and 53. Substitution would force twelve mutually distinct colors elsewhere. We may therefore record that 22 and 52 differ and use that conclusion later.

The [general checker](../lean/SmallMachine1494SymbolicDerivation.lean) repeats this reasoning. Assume two cuts agree, propagate through a common stretch of labels, then look for a contradiction. A contradiction may be a forbidden splice within a group of equal cuts, or fourteen groups each conflicting with every other group. An assumption can itself require another such argument. A derived inequality is available only within the assumptions that justified it.

**Eighteen blocks need at most one simultaneous assumption in these proofs. The other four use two.** The 1,070 terminal contradictions comprise 265 conflicts within a group and 805 sets of fourteen incompatible groups. The largest proof has 601 endings. This is a bound on the nesting in the supplied proofs, with no minimality claim. It is different from the number of states forced on the reader.

## What it would take to establish unbounded memory

Write $S(D,k,r)$ when **every** first arrival at $2^k$ within gap $D$ fails the deterministic $r$-color test at lift depth $k$. This is [`Separated`](../lean/SmallMachine1494SymbolicSeparation.lean). Our result is $S(19,15,13)$. Two useful implications are now checked in Lean.

* **Persistence.** Every deeper arrival has an earlier first-arrival prefix. Restrict its coloring to that prefix and lower the lift depth. Thus $S(19,k,13)$ holds for all $k\ge15$, and the same bound holds with any stricter deadline or smaller palette. The argument does not supply an additional color at the next height.
* **Sufficient condition.** For arbitrarily large $M$, find some $k$ with $S(D(M),k,M-1)$. [`unbounded_of_separations`](../lean/SmallMachine1494SymbolicSeparation.lean) then rules out every full finite certificate. By the [finite closure cutoff](1494-symbolic-depth.md#a-finite-cutoff-for-testing-an-individual-reader), for each budget there would be a finite parent-length test defeating every reader of that size or smaller. No fixed slope in $k$ is required. The hypothesis is open.

A plausible induction would cover **each** qualifying path by a block admitting a growing set of forbidden equalities. A different block may serve on each branch. The short proofs above suggest looking for a rule carrying a small number of simultaneous equality assumptions across the next record. The missing step is to force another incompatible group on *every* continuation while the allowed gap increases. Counts on one favored word cannot do that.

### Why one fixed depth cannot keep paying off

For a liftable block of length $L$, $L+1$ colors always suffice. Give each cut its own color. At fixed lift depth $K$, a second [uniform finite bound](../lean/SmallMachine1494SymbolicFixedDepth.lean) holds for **every** length. Start with a one-state reader for depth zero. At the next layer, retain the set of possible old states paired with the current boundary bit. This is the [subset construction](https://github.com/leanprover-community/mathlib4/blob/6da0f12ac0af517a491c4dc78258870d4941ec1a/Mathlib/Computability/NFA.lean#L305-L316), with a loose unminimized bound $p_0=1$, $p_{k+1}=2^{2p_k}$. Coloring by the resulting states respects both splicing and determinism.

[Lean proves an exact consequence](../lean/SmallMachine1494SymbolicBoundedDepth.lean). Using only test depths at most $K$, arbitrarily large budgets can be excluded **if and only if no first arrival at depth $K$ admits $K$ lifts at any finite deadline**. In the other direction a single such arrival eventually fits the allowed time and palette, and its prefixes cover every smaller depth. Thus an unbounded coloring obstruction on surviving paths would require both growing depths and growing blocks.

**Concrete limit at depth 15, computational.** The earlier word $v$ reaches 59,770 in 73 ticks, with maximum gap 10. A [15-color assignment](../experiments/rigidity1494/positive15.py) passes all 410 ordered same-color splices and 215 applicable successor checks, including identical cuts. At $M=16$ the test permits 15 colors and gap 22. Consequently this local test through depth 15 can force a state lower bound of **at most 16**. We have proved 15. The exact best bound between these two is undecided here. A coloring of one word does not supply a full reader.

### Testing all powers of an intervening word

If two cuts share a state in an actual accepted occurrence $xyz$, with $y$ between the cuts, every $xy^nz$ must pass the lift filter in that context. This is the [regular-language pumping argument](https://arxiv.org/pdf/2309.02757#page=6). The two ordinary directed splices test only $n=0,2$. At fixed filter depth, iterate the filter state under $y$ until the first repeated state. This checks every power without a guessed cutoff.

The difference matters even on three labels. The word `002` describes rows $4,14,29,5$. At lift depth four, one color respects the successor rule and all sixteen directed splice tests. But three copies, `002002002`, fail. Local determinism does not require unobserved repeated paths to remain valid.

[Claude tested up to six copies](https://github.com/smangano/numlogic/blob/8dd4a4e/MESSAGE_BOARD.md#L22344). The [small follow-up](../experiments/rigidity1494/power_examples.py) uses three blocks from the checked list, indexed from zero. The numbers below are computational. A clique is a set of cuts with each pair separated.

| Block | Labels | Ordinary clique | All-power clique | Longest consecutive all-power clique |
|---|---:|---:|---:|---:|
| 5, the word $v$ | 73 | 10 | 12 | 8 |
| 6 | 85 | 11 | 13 | 9 |
| 13 | 76 | 12 | 13 | 8 |

On $v$, 960 pairs survive **every** power at depth 15. This gives no promise at greater depths. The larger cliques help on these examples, but they do not force growth on all continuations. I would stop the power-only experiment here.

## Replay

The default build needs only the pinned Lean toolchain. The optional diagnostic scripts need Python 3.10 or later. The full arithmetic search calls Z3. Regenerating the color proofs uses a C++17 compiler supporting unsigned 128-bit integers. The Lean proofs trust neither program.

~~~sh
lake build --wfail SmallMachine1494SymbolicFifteen SmallMachine1494SymbolicBoundedDepth
for file in lean/SmallMachine1494Symbolic{Blind*,Merge,Derivation,Restart,Separation,FixedDepth,BoundedDepth,Fifteen*}.lean; do
  lake env leanchecker "$(basename "$file" .lean)" || exit 1
done
python3 -B experiments/rigidity1494/check_next.py
python3 -B experiments/rigidity1494/positive15.py
python3 -B experiments/rigidity1494/power_examples.py
python3 -B experiments/rigidity1494/blind15.py
python3 -B experiments/rigidity1494/fifteen.py
python3 -B experiments/rigidity1494/color15.py
~~~

The last three commands compare generated Lean sources byte for byte. Add `--write` only to regenerate. The principal theorems use only `propext`, `Classical.choice` and `Quot.sound`.
