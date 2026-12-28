# How much memory can one record path force?

**A full symbolic lift certificate for 1494 needs at least seventeen states.** [Lean proves the bound](../lean/SmallMachine1494SymbolicSeventeen.lean) for a complete deterministic reader, including its rejecting state. It does not construct such a reader or decide whether 1494 grows without bound. The proof is about the [particular language of control sequences used to certify growth](1494-symbolic-search.md#the-condition-we-tested).

## What we count

Consider the version of 1494 in which the lowest input bit is free at every tick. Label a tick by twice the current high row's parity plus the control bit. Start with the departure from row 0 to row 1, and put a mark at the first arrival at or above each successive power of two. A gap is the number of ticks between two marks.

A cut is a place between labels, including both ends. Imagine writing the state of a deterministic reader at each cut, using a color for each state. Two consequences of equal colors are especially useful.

* **Splicing.** The reader could follow the prefix up to either cut and continue with the suffix after the other. Both crossed words must admit the required number of reverse projections, even if the new words are fictitious paths.
* **Determinism.** If the next labels are equal, the next colors must also agree. This is the [standard condition from DFA identification](https://www.cs.ru.nl/~sicco/papers/alt12.pdf#page=5). It propagates through as many matching labels as the word supplies.

The [spacing theorem](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) turns a full certificate with at most $M$ states into a test on one path. At any depth $k$, some path reaches $2^k$ with maximum gap $D(M)=\lfloor3M/2\rfloor-2$. It admits $k$ lifts and has a coloring satisfying both conditions with at most $M-1$ colors. All three claims hold on **the same occurrence** inside an accepted word. The local test permits a different transition table for each candidate path.

## Fourteen and fifteen states at depth 15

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

### What Lean actually checks

[One proof for the larger deadline and palette](../lean/SmallMachine1494SymbolicFifteen.lean) implies both bounds. The Lean replay uses a smaller search tree than either independent enumeration.

1. **Start after the last return to zero.** A late return might leave only a few ticks before the next record. The [restart lemma](../lean/SmallMachine1494SymbolicRestart.lean) inserts the lower record thresholds again. Each inserted crossing grants a fresh clock. A single step cannot skip a whole width, so the restart respects every original deadline. The retained suffix inherits the coloring.
2. **Eliminate impossible futures.** A [table](../lean/SmallMachine1494SymbolicBlind.lean) stores 9,066 combinations of current row, next threshold, remaining ticks and depth-15 filter state. Lean checks the successors for both controls. Induction on the remaining word justifies rejection even when table entries refer to one another.
3. **Check every remaining branch.** At 3,828 forks the [tree proof](../lean/SmallMachine1494SymbolicRecordTree.lean) checks both children. Of 3,829 leaves, 2,938 fail the continuation test, 862 exhibit fourteen mutually incompatible cuts and 29 end with a verified forbidden block. The counts describe the generated data. The kernel proves coverage from the initial node without assuming those counts.
4. **Refute the exceptional colorings.** The [22 blocks](../experiments/rigidity1494/blocks15.txt) are 61 to 88 labels long. Each of the original 161 table entries also contains at least one. The kernel checks membership where the tree uses it, so an omitted block would leave a failed proof.

### A pattern in the exclusions

The [thirteen-state proof](1494-individual-cuts.md#how-the-shared-block-rules-out-eleven-colors) used one extra assumption. If cuts 22 and 52 had equal colors, their common next label would give equal colors at 23 and 53. Substitution would force twelve mutually distinct colors elsewhere. We may therefore record that 22 and 52 differ and use that conclusion later.

The [general checker](../lean/SmallMachine1494SymbolicDerivation.lean) repeats this reasoning. Assume two cuts agree, propagate through a common stretch of labels, then look for a contradiction. A contradiction may be a forbidden splice within a group of equal cuts, or fourteen groups each conflicting with every other group. An assumption can itself require another such argument. A derived inequality is available only within the assumptions that justified it.

**Eighteen blocks need at most one simultaneous assumption in these proofs. The other four use two.** The 1,070 terminal contradictions comprise 265 conflicts within a group and 805 sets of fourteen incompatible groups. The largest proof has 601 endings. This is a bound on the nesting in the supplied proofs, with no minimality claim. It is different from the number of states forced on the reader.

## Sixteen states at depth 16

Suppose a complete reader with at most 15 states supplies a full certificate. Its record path must reach at least $2^{16}=65{,}536$ with gaps of at most $D(15)=20$ ticks. A crossing exactly 20 ticks after the preceding record is allowed. The first departure and sixteen gaps allow at most 321 labels. The rejecting state leaves at most 14 colors for the cuts of this path. Even allowing a separate transition table for each path, **none can be colored**.

### Two ways to check the exclusion

[Claude's search](https://github.com/smangano/numlogic/blob/1b0afa8/MESSAGE_BOARD.md#L22661) uses a minimized filter, a C++ search and CaDiCaL. The [independent replay](../experiments/rigidity1494/check_sixteen.py) computes possible low endings directly from the scanner, keeping all 65,536 possibilities available. At each cut it intersects the forward and backward sets to test a splice. The program tries both controls and retains returns to zero. Z3 assigns a four-bit variable to each cut, limits its value to 0 through 13 and enforces equal successors on matching labels. The [comparison data](../results/rigidity1494/depth16.tsv) are read only after the search.

| Depth-16 check with gap 20 | Count |
|---|---:|
| Visited prefixes including the empty word | 106,271 |
| First arrivals reaching the final clique check | 175 |
| Remaining after the clique check | 149 |
| Colorable with ordinary conflicts alone | 74 |
| Colorable with ordinary conflicts and determinism | **0** |

The two computations agree on every listed word, edge count, maximum clique size and pair of coloring verdicts. Claude also reported that checking additional loop repetitions through six copies reduced the 74 to 16 before determinism. The independent replay and the theorem use only the ordinary crossings and equal successors. The additional loop tests are unnecessary for this bound.

### What the kernel proves

The [depth-16 simulation](../lean/SmallMachine1494SymbolicFilter16.lean) checks 1,585,884 rows relating the preceding filter to the new 169,968-state filter. Each row carries a boundary bit. Checking both controls and both choices for the next bit proves that **every word admitting sixteen lifts passes**. This direction is enough to justify rejection. The filter's state count is the size of an auxiliary calculation, distinct from the 16-state lower bound on a certificate.

The [shared tree checker](../lean/SmallMachine1494SymbolicRecordTree.lean) uses the restart lemma and a [table of 15,857 impossible continuations](../lean/SmallMachine1494SymbolicBlindD16Rows.lean). It checks both children at 3,951 forks. Of the 3,952 leaves, 3,071 fail by the filter, positivity, deadline or continuation table, 854 exhibit fifteen pairwise incompatible cuts and 27 end in a checked forbidden block. Those are counts in the generated proof. Lean establishes coverage from the starting node without taking the counts or the 149-word list as hypotheses.

The 149 listed paths reduce to 49 distinct words after restart. The [23 blocks](../experiments/rigidity1494/blocks16.txt) range from 64 to 95 labels. In the supplied derivations, 16 use one simultaneous equality assumption and seven use two. The generator limits nesting to two. Its success establishes sufficiency for these blocks only. Of 4,448 terminal contradictions, 1,364 detect a conflict within one group and 3,084 exhibit fifteen mutually incompatible groups. Two blocks account for 1,952 and 1,214 endings respectively.

The [main proof](../lean/SmallMachine1494SymbolicSixteen.lean) establishes `record_not_fourteen`, the deterministic path exclusion, and applies the spacing theorem to obtain `Recognizer.at_least_sixteen`. This does not assert that sixteen states suffice.

### A word where determinism decides the case

[Block 18](../experiments/rigidity1494/blocks16.txt#L19) is itself an 80-label candidate. Its 2,294 ordinary conflicts admit a 14-coloring. The [entire deterministic refutation](../lean/SmallMachine1494SymbolicSixteenColor10.lean) uses one case split. Number the cuts from zero, before the first label.

* **Suppose cuts 14 and 53 differ.** Among the following 15 cuts, every pair except $(14,53)$ already has a failed splice.

  `0 11 12 14 35 36 40 51 53 54 55 56 72 73 75`

  The one additional inequality would require a fifteenth color.
* **Suppose cuts 14 and 53 agree.** Each is followed by `2303`. Determinism forces the next four pairs to agree as well. Treat each parenthesized pair below as a single group.

  `0 1 11 12 (14,53) (15,54) (16,55) (17,56) (18,57) 36 40 46 47 72 75`

  Between any two of these 15 groups there is a failed splice. The cut witnessing a conflict can depend on the other group. For example, in the group $(14,53)$, cut 53 conflicts with cut 1 even though cut 14 does not. Again 14 colors cannot suffice.

## Seventeen states by repeating a loop

At budget $M=16$ the record deadline increases to 22 ticks and the reader can use 15 live states. We keep lift depth 16. [Claude's search](https://github.com/smangano/numlogic/blob/211e246/MESSAGE_BOARD.md#L23120) found that the earlier test now lets two words through. Requiring a reader to handle repeated loops eliminates both. This is a stronger condition at the **same** depth.

### Why repeating a loop is legitimate

Suppose a reader visits the same state at two cuts of a word $xyz$, just before and just after $y$. It can follow $x$, read $y$ any number of times, then follow $z$. The two directed splice tests check only deletion and doubling. Closure of the reader implies that **every** $xy^nz$ must admit the required lifts. This is ordinary [pumping](#testing-all-powers-of-an-intervening-word) applied at the particular cuts identified by a coloring.

The repeated word need not set records on time or even describe a trajectory from zero. It is enough for it to be a path through live states in the reader. The [closed ray](../lean/SmallMachine1494SymbolicClosedRay.lean) keeps the original reader's states through the restart and limiting argument. [The transfer proof](../lean/SmallMachine1494SymbolicPowerTransfer.lean) extracts a path for each part of a contiguous block, repeats the middle path, and joins the three. The [finite checker](../lean/SmallMachine1494SymbolicPower.lean) asks only whether one of the powers from 0 through 6 fails. One failure forbids equal colors. This finite range suffices here. Other loops could fail for the first time at a higher power.

### A coloring that the earlier test accepts

Here is the shorter survivor. Cuts are numbered starting at zero, and there is one more color than label. The letters `a` through `e` denote colors 10 through 14.

~~~text
labels  12332321020230302120023300210002233323230021221022303030002102120232330000200210023
colors  254079cb68deb0dcd254e139cdeb687542a079cb0deb6541542ab0dcde134eb658dcb0758754e134e139
~~~

The [independent check](../experiments/rigidity1494/check_seventeen.py) verifies every required successor equality and all 526 ordered pairs of equal colors, including self-pairs, directly checking the spliced words against the low 16-bit rows. Both cuts 54 and 56 have color `d`. Between them is `30`. Keep the first 54 labels and the suffix after cut 56 fixed.

| Copies of `30` | Possible low endings by arithmetic | Final depth-16 filter state |
|---:|---:|---:|
| 0 | 27 | 6838 |
| 1 | 27 | 6838 |
| 2 | 27 | 6838 |
| 3 | 0 | 18, dead |

[Lean checks the filter states](../lean/SmallMachine1494SymbolicPowerChecks.lean) and proves the two cuts must be distinct in any coloring satisfying the power condition. This single conflict refutes the displayed assignment. Another coloring might separate those two cuts, so the full exclusion requires a separate argument.

### Two independent checks

The [arithmetic search](../experiments/rigidity1494/replay17.py) constructs both successors of each low ending directly from the integer rule. It keeps returns to zero, allowing at most $1+16\cdot22=353$ labels. It visits 975,286 prefixes, including the empty one, and reaches 2,368 complete words before the final clique check. The ordinary clique test leaves [1,925 candidates](../results/rigidity1494/depth16-M16.tsv). The independent coloring replay checks the ordinary edge count and clique size for each word against that search, then runs Z3 on the remaining cases.

| Disjoint outcomes on these 1,925 words | Ordinary splices | Powers through six |
|---|---:|---:|
| At least 16 mutually incompatible cuts | 0 | 1,584 |
| No proper 15-coloring despite a smaller clique | 1,269 | 260 |
| Proper coloring possible, deterministic coloring impossible | 654 | 81 |
| Deterministic coloring possible | 2 | **0** |

The other ordinary survivor prepends `122` to the displayed word. It returns to zero after those three ticks. On both words the largest clique grows from 10 to 12. Even the stronger clique test alone misses them.

The [Lean proof](../lean/SmallMachine1494SymbolicSeventeen.lean) starts with a positive path after the last departure from zero. The 1,925 words have 587 distinct suffixes after this restart. The proof uses neither this list nor the solver verdicts. It checks 21,366 impossible continuation states and both children at 18,115 forks. Of the 18,116 leaves, 14,150 stop by a continuation check, 3,563 exhibit an ordinary clique, and 403 end in one of [133 forbidden blocks](../experiments/rigidity1494/blocks17.txt). For each block Lean validates the direct conflicts and the consequences of assuming equal colors. The 7,630 terminal contradictions require at most two nested equality assumptions. These counts describe the generated evidence. The theorem checks coverage without assuming the counts.

**Scope.** The result is `Recognizer.at_least_seventeen` for a full certificate. It excludes a closed record ray at gap 22 with 15 live colors. The weaker ordinary test `Separated 22 16 15` has the two computational counterexamples above. Neither the existence of a larger certificate nor unbounded memory follows.

## What it would take to establish unbounded memory

Write $S(D,k,r)$ when **every** first arrival at $2^k$ within gap $D$ fails the deterministic $r$-color test at lift depth $k$. This is [`Separated`](../lean/SmallMachine1494SymbolicSeparation.lean). We have $S(19,15,13)$ and $S(20,16,14)$. Two useful implications are now checked in Lean.

* **Persistence.** Every deeper arrival has an earlier first-arrival prefix. Restrict its coloring to that prefix and lower the lift depth. Thus $S(20,k,14)$ holds for all $k\ge16$, and the same bound holds with any stricter deadline or smaller palette. The argument does not supply an additional color at the next height.
* **Sufficient condition.** For arbitrarily large $M$, find some $k$ with $S(D(M),k,M-1)$. [`unbounded_of_separations`](../lean/SmallMachine1494SymbolicSeparation.lean) then rules out every full finite certificate. By the [finite closure cutoff](1494-symbolic-depth.md#a-finite-cutoff-for-testing-an-individual-reader), for each budget there would be a finite parent-length test defeating every reader of that size or smaller. No fixed slope in $k$ is required. The hypothesis is open.

A plausible induction would cover **each** qualifying path by a block admitting a growing set of forbidden equalities. A different block may serve on each branch. The short proofs above suggest looking for a rule carrying a small number of simultaneous equality assumptions across the next record. The missing step is to force another incompatible group on *every* continuation while the allowed gap increases. Counts on one favored word cannot do that.

### Why one fixed depth cannot keep paying off

For a liftable block of length $L$, $L+1$ colors always suffice. Give each cut its own color. At fixed lift depth $K$, a second [uniform finite bound](../lean/SmallMachine1494SymbolicFixedDepth.lean) holds for **every** length. Start with a one-state reader for depth zero. At the next layer, retain the set of possible old states paired with the current boundary bit. This is the [subset construction](https://github.com/leanprover-community/mathlib4/blob/6da0f12ac0af517a491c4dc78258870d4941ec1a/Mathlib/Computability/NFA.lean#L305-L316), with a loose unminimized bound $p_0=1$, $p_{k+1}=2^{2p_k}$. Coloring by the resulting states respects both splicing and determinism.

[Lean proves an exact consequence](../lean/SmallMachine1494SymbolicBoundedDepth.lean). Using only test depths at most $K$, arbitrarily large budgets can be excluded **if and only if no first arrival at depth $K$ admits $K$ lifts at any finite deadline**. In the other direction a single such arrival eventually fits the allowed time and palette, and its prefixes cover every smaller depth. Thus an unbounded coloring obstruction on surviving paths would require both growing depths and growing blocks.

**Concrete limit at depth 15, computational.** The earlier word $v$ reaches 59,770 in 73 ticks, with maximum gap 10. A [15-color assignment](../experiments/rigidity1494/positive15.py) passes all 410 ordered same-color splices and 215 applicable successor checks, including identical cuts. At $M=16$ the test permits 15 colors and gap 22. Consequently this local test through depth 15 can force a state lower bound of **at most 16**. At depth 15 alone we have proved 15. Whether depth 15 alone can give 16 is undecided here. Depth 16 gives 16 independently. A coloring of one word does not supply a full reader.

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

## One infinite path for a fixed budget

For the original deterministic splice test we can state **exactly what would defeat the single-path test at every depth**. This also identifies why one seemingly natural proof of unbounded memory fails.

Fix a deadline $D$ and a palette with $r$ colors. A *record ray* is one infinite sequence of step labels starting with the departure from zero. It stays positive after that and reaches each successive power of two within $D$ ticks of the preceding record. One deterministic transition table supplies the colors at all its cuts. Whenever two cuts have the same color, joining the prefix at one to the continuation at the other must pass every finite lift test, in either direction.

[Lean's `recordRay_iff`](../lean/SmallMachine1494SymbolicRay.lean) proves

$$
  \text{a record ray exists for }D,r
  \quad\Longleftrightarrow\quad
  \forall k,\ \neg S(D,k,r).
$$

On the right, the path, coloring and table can all change with $k$. On the left they are fixed forever. Here is why the change in quantifiers works.

1. Restart each finite witness at its last departure from zero. It still meets the deadline and keeps its colors on the retained segment.
2. Keep arbitrarily deep witnesses agreeing on the first label and color, then on the next pair, and continue. There are finitely many choices at each position. This is the [finite-alphabet diagonal argument](../lean/SmallMachine1494SymbolicDiagonal.lean) behind [Kőnig's Lemma A and his coloring example, pp. 121–124](https://acta.bibl.u-szeged.hu/13338/1/math_003_121-130.pdf#page=1).
3. The first arrival at $2^k$ or higher occurs between labels $1+k$ and $1+kD$. Thus no required arrival can drift out of the limit. Two inconsistent transitions would be visible in a single finite prefix. A splice failure at any specified depth would also be visible there, by restricting a sufficiently deep witness.

Conversely, stop the ray at each successive record. This proves the equivalence. By `no_rays_iff_separations`, excluding rays for **all** finite $D,r$ is equivalent to proving the sufficient condition above. A single ray for some $D,r$ would block that strategy for all sufficiently large budgets. A ray by itself does not construct a language closed under lifting.

### What a repeated color costs

Some color must occur at arbitrarily high records. Pick any finite collection of those records, with largest index $B$. Extend the path until there are at least $B+1$ labels left after every selected cut. Write $U_i$ for the prefix at record $i$ and $V_i$ for the remaining suffix. [`RecordRay.crossings`](../lean/SmallMachine1494SymbolicRayCuts.lean) gives the following comparison for three selected records. The same argument works for arbitrarily many.

| Joined word | $V_i$ | $V_j$ | $V_k$ |
|---|---|---|---|
| $U_i$ | Genuine | Lifts only | Lifts only |
| $U_j$ | Lifts only | Genuine | Lifts only |
| $U_k$ | Lifts only | Lifts only | Genuine |

Every entry admits every finite lift depth. Only the diagonal can run from zero. The key is that $B+1$ common labels [determine the lowest $B+1$ bits of the row](../lean/SmallMachine1494SymbolicRepeat.lean). Those bits determine the entire row here. Distinct record indices give rows in disjoint ranges $[2^i,2^{i+1})$.

**Even a bounded choice of other starting rows fails.** Keep one early prefix $U$ of length $h$ fixed. Permit any starting row below $2^b$. A tick can gain at most one bit, so after $U$ the row must still be below $2^{b+h}$. Choose a later record $j \ge b+h$ with the same color. Its next $j+1$ labels demand a row congruent modulo $2^{j+1}$ to a number in $[2^j,2^{j+1})$. No allowed start can do that. This is `RecordRay.no_bounded_starts`. For example, with $h=6$ and starts below 16, a later matching record of index at least 10 would already suffice. The numbers in this illustration are conditional.

### Why this does not finish the proof

A free lift test asks for preimages of labels. It imposes no bound on the starting integer of a crossed word. In fact, it does not require such an integer to exist. The [one-label control](../lean/SmallMachine1494SymbolicFalseLoop.lean) starts with the genuine step `1` from row 0 to row 1. The next label cannot be `1` because it requires an even source. Yet every constant word of ones passes the one-color test at every depth. Its preimages cycle through constant words of twos, threes and ones.

There is no inconsistency among the finite tests for any **one** splice. [`RecordRay.cross_history`](../lean/SmallMachine1494SymbolicRayLifts.lean) assembles an infinite succession of preimages for its entire continuation, using the one-sided version of [Salo and Törmä, Lemma 1, p. 4](https://villesalo.com/article/OSaULSoFFoCA.pdf#page=4). The bit at the left of each preimage remains free. Different splices can use different histories. The unresolved step is to show that a single finite palette cannot sustain this family of histories along a genuine record ray. Fictitious crossings alone do not prove that.

The [two-loop test](1494-two-loops.md) strengthens the necessary condition for a full reader. All paths in the graph of observed transitions must lift, including every combination of two different return blocks after one genuine prefix. With $r$ live colors each of the two underlying loops can be shortened to at most $r$ labels in that graph. Lean rules out every noncommuting pair of lengths at most two. Longer loops remain open.

## Replay

For the seventeen-state proof, build the main theorem and the small controls. The optional Python replay uses the integer rule to produce the candidate list, checks it with Z3, then compares the generated Lean modules byte for byte. The last command needs no solver. Use `--write` with it only to regenerate those modules.

~~~sh
LEAN_NUM_THREADS=2 lake build --wfail SmallMachine1494SymbolicSeventeen SmallMachine1494SymbolicPowerChecks
lake env leanchecker SmallMachine1494SymbolicSeventeen
python3 -B experiments/rigidity1494/replay17.py --control
python3 -B experiments/rigidity1494/replay17.py --output /tmp/words17.tsv
python3 -B experiments/rigidity1494/check_seventeen.py --words /tmp/words17.tsv
python3 -B experiments/rigidity1494/seventeen.py
~~~

For the infinite-path argument and control, run the following from the repository root.

~~~sh
lake build --wfail SmallMachine1494SymbolicRayCuts SmallMachine1494SymbolicRayLifts SmallMachine1494SymbolicFalseLoop
for module in Diagonal Ray RayCuts RayLifts FalseLoop; do
  lake env leanchecker "SmallMachine1494Symbolic$module" || exit 1
done
~~~

The build needs only the pinned Lean toolchain. The depth-16 simulation is memory intensive. On machines with less headroom set `LEAN_NUM_THREADS=2` before invoking Lake to limit concurrent work. The optional diagnostic scripts need Python 3.10 or later. The full arithmetic search calls Z3. Regenerating the color proofs uses a C++17 compiler supporting unsigned 128-bit integers. The Lean proofs trust neither program.

~~~sh
lake build --wfail SmallMachine1494SymbolicFifteen SmallMachine1494SymbolicBoundedDepth
lake build --wfail SmallMachine1494SymbolicSixteen SmallMachine1494SymbolicSixteenChecks
for file in lean/SmallMachine1494Symbolic{Blind*,Merge,Derivation,Restart,Separation,FixedDepth,BoundedDepth,RecordTree,Fifteen*,Filter16*,Sixteen*}.lean; do
  lake env leanchecker "$(basename "$file" .lean)" || exit 1
done
python3 -B experiments/rigidity1494/check_next.py
python3 -B experiments/rigidity1494/check_sixteen.py
python3 -B experiments/rigidity1494/positive15.py
python3 -B experiments/rigidity1494/power_examples.py
python3 -B experiments/rigidity1494/blind15.py
python3 -B experiments/rigidity1494/fifteen.py
python3 -B experiments/rigidity1494/color15.py
python3 -B experiments/rigidity1494/filter16.py
python3 -B experiments/rigidity1494/sixteen.py
~~~

The [checker controls](../lean/SmallMachine1494SymbolicSixteenChecks.lean) exercise expiry and the rejection of malformed evidence. The last five commands compare generated Lean sources byte for byte. Add `--write` only to regenerate. The principal theorems use only `propext`, `Classical.choice` and `Quot.sound`.
