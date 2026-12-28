# Does each new extension of 1494 cost more memory?

[The controlled machine](1494-free-bit.md) · [What a lift means](1494-repeated-lifts.md) · [Earlier search](1494-symbolic-search.md) · [Lean statements](../lean/SmallMachine1494SymbolicStages.lean)

A reader sees the labels of the successive steps of 1494 with the lowest bit free. A label records the parity of the high part and the control choice. We count states of a complete deterministic finite automaton, including its rejecting state. This is a measure of the memory needed to recognize a language of paths. It says nothing directly about the memory needed to simulate 1494.

The answer depends on what the reader promises about words it accepts.

| Requirement | Bound verified in Lean |
|---|---|
| Accept a chain of $k$ extensions from the base word `1`. Every accepted word must describe a genuine path from high row zero. | At least $k+3$ states. |
| Accept such a chain, allowing extra words. Every contiguous segment of any accepted word must admit $k$ further projections in reverse, with free ends. The witnesses for these segments can be outside the language. | At least [six states](1494-compulsory-cuts.md#why-five-colors-force-six-states) for $k\ge 5$. Whether the necessary number grows without bound is open. |
| Accept `1` and give **every** accepted word an accepted child starting at bit zero. The child projects to the parent with optional leading zero waits. | At least [seventeen states](1494-deterministic-memory.md). The language must have exponential word growth. Existence at any size remains open. |

The automaton may change with $k$ in the first two rows. The third condition implies the second at every depth. The first condition imposes a different restriction on extra words. All lower bounds are necessary conditions. None guarantees that chains exist at arbitrarily large depths.

## Why a reader of genuine paths must grow

Consider two positions in a single accepted path. Suppose the reader is in the same state at both. It can repeat the intervening block any number of times and still accept the resulting word.

Each label fixes the current low bit and the selected branch. The scanner preserves the position of the first differing bit before the division by two. Therefore two starting rows with the same next $t$ labels agree modulo $2^t$. If every accepted word is genuine, the two rows at the ends of our repeatable block have arbitrarily many common labels. They are equal. We may delete the block without changing the final row.

Now take a shortest accepted path to that row. Every position requires a different live state. There is also a dead state, since a path from zero cannot start with label `2`. A step adds at most one bit, so reaching at least $2^k$ takes at least $k+1$ steps from zero. Counting the initial position and the dead state gives **$k+3$ states**. Each lift takes the endpoint $z$ to $2z+r$ for a bit $r$, starting at 1, so $k$ lifts meet this bound on the endpoint.

* [Common labels and repetition](../lean/SmallMachine1494SymbolicRepeat.lean) prove the 1494-specific fact used in the pumping argument.
* [Exact readers](../lean/SmallMachine1494SymbolicExact.lean) and [finite chains](../lean/SmallMachine1494SymbolicStages.lean) give `GenuineOnly.stage_bound` and `unbounded_genuine`.

At depth 114 this gives 117 states for **any** such chain. The particular [589-step example](1494-repeated-lifts.md) visits 590 different rows, so recognizing that example under the same restriction would require at least 591 states. This last substitution uses the computed distinct-row count and the general Lean theorem `GenuineOnly.distinct_rows`.

## What survives when extra words are allowed?

After a loop is repeated the new word might describe an impossible sequence of parities. The state equality then gives no equality of actual rows. A different argument is needed.

For the second test in the table, we can still cross the left and right parts of words at two cuts that share a state. Any such crossed segment has to pass the factor test. If at least one crossing fails, those positions are distinguishable. This is [Birget’s fooling-set argument, Jirásková, Lemma 1.2, p. 488](https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4). [Lean checks the argument for any number of cuts](../lean/SmallMachine1494SymbolicCuts.lean), including crossings that fail at different depths. Four [specific cuts](1494-symbolic-search.md#a-direct-proof-of-the-first-four-exclusions) are compulsory from depth five onward, even for this weaker test. Seven cuts in the same three words do better. Two adjacent vertices connected to a five-cycle require five live colors. Adding the dead state gives [`Passes.at_least_six`](../lean/SmallMachine1494SymbolicSix.lean).

A proof that this cost grows without bound would have to force more and more distinctions **on every candidate language**. A large automaton for a filter on all words does not do that. A candidate could use just a small part of the filter.

The [fixed-sample check](1494-symbolic-cuts.md) gives maxima of 3, 4, 6, 8 and 11 incompatible cuts on the same 109 words at filter depths 2 through 6. A reader choosing a different chain may avoid some of those witnesses. The [compulsory-cut theorem](1494-compulsory-cuts.md) gives a maximum of four for fixed cuts forced on every qualifying path at heights 32 to 4,096 and depths four through six. The same graph has chromatic number five throughout this range. The [fixed-position test](1494-compulsory-cuts.md#which-ticks-are-fixed) cannot increase this number.

The [individual-path minimum](1494-individual-cuts.md) lets the cuts vary with each qualifying path. Lean proves that five colors are necessary and attainable on the final word when $k=5$ or $6$. This leaves open whether a deterministic reader can attain six states. At height 4,096 with the filter held at depth six, two 43-tick paths agreeing for 32 ticks need exactly five and six colors respectively.

## A regular certificate would have to accept exponentially many words

The proof concerns the language accepted by the reader. A successful certificate might include many more words than are genuine paths. The [Lean conclusion](../lean/SmallMachine1494SymbolicGrowth.lean) gives constants $A$ and $B>0$ such that for every $k$ at least $2^k$ distinct words of length $A+Bk$ are accepted. This rules out any eventual polynomial upper bound on the number accepted at each length. It gives no lower bound on the number of genuine paths or distinct reachable rows.

Take a shortest accepted genuine path to a large endpoint. For a reader with $m$ states mark the cuts at positions $1,2,4,\ldots,2^{2m}$. The certificate gives endpoints large enough for all these cuts to exist. Three of the $2m+1$ marks must share one state. Call the successive return words between these visits $u$ and $v$.

* If $uv=vu$, the labels of $v$ can be read from both of the first two rows. The spacing guarantees that $v$ has at least as many labels as the total number of steps up to the second row. This suffices to recover both integers exactly. They are equal, so deleting $u$ preserves the endpoint and acceptance, contradicting minimality.
* Otherwise $uv$ and $vu$ are distinct loops of equal length. Keep a fixed route to their common state and a fixed accepting continuation. Independent choices of these loops give the [exponential count](../lean/SmallMachine1494SymbolicBranch.lean). The [numerical comparison](../lean/SmallMachine1494SymbolicRate.lean) handles even polynomial bounds that start only after a specified length.

The second step applies [Krieger, Rampersad and Shallit, Lemma 3, p. 2](https://arxiv.org/pdf/0711.4990#page=2). The first uses the 1494 common-label property. Lean also checks the [original fixed-product argument](../lean/SmallMachine1494SymbolicProducts.lean). In a fixed product $u_1^*\cdots u_r^*$, each repeated block either allows finitely many repetition counts from a given row or returns to it after one copy. Induction over the blocks bounds all genuine endpoints. This obstruction applies even if only the genuine accepted words lie in the product.

## A threshold in the actual paths

[Claude’s count](https://github.com/smangano/numlogic/blob/c36888b/MESSAGE_BOARD.md#L21295) suggested a way to test the third condition without enumerating automata. Start at high row 1, corresponding to seed 2, and mark each first visit to a new bit width. Level $k$ is the first arrival at or above $2^k$. Measure the number of ticks from one mark to the next. The initial step from 0 to 1 lies outside this clock.

| Maximum ticks allowed per gap | What Lean verifies |
|---|---|
| 7, 8 or 9 | Level 43 is attainable and level 44 is impossible. A single 166-tick path works for all three budgets. |
| 10 | A 588-tick path reaches level 114. For each target level from 44 through 114 inclusive, ten is the **least possible maximum gap**. |

These statements hold over all possible control choices. [`last_level` and `record_threshold`](../lean/SmallMachine1494SymbolicThreshold.lean) combine the [166-tick](../lean/SmallMachine1494SymbolicNine.lean) and [588-tick](../lean/SmallMachine1494SymbolicTen.lean) replays with [a verified exclusion](../lean/SmallMachine1494SymbolicExtinctCheck.lean). For the exclusion, the generator proposes sets of rows. Lean checks the two control choices at every retained row. Each successor must be listed as a new record, listed as still in play, or too low to reach the next record even gaining a bit per remaining tick. The last record set is empty. The [tables](../lean/SmallMachine1494SymbolicExtinct.lean) are untrusted hints. The generator and the SAT solvers are outside the proof.

The positive statement bounds the **maximum** gap. Restricting every gap to 4 or 10 loses the row 14933 at level 13 in the [small independent check](https://github.com/smangano/numlogic/blob/b8ae4d5/MESSAGE_BOARD.md#L21324). The path to level 114 also has a [forbidden factor](1494-repeated-lifts.md) at its last level. Deeper lifts could require other choices.

### From a regular certificate to a gap bound

For a complete reader with $m$ states, at most $m-1$ are live because the segment `31` is forbidden. While the child projects to waits, keep the current live state and the bit at the cut. If the same pair occurs twice, delete the intervening part of the child. Both acceptance and the projection outside the deletion survive.

There is a detail about leading zeros. If the accepted parent is $0^b w$ with the waits removed from $w$, a lift projects to $0^{d+b}w$. Shorten **all** $d+b$ waits together. Limiting just the newly introduced $d$ would let old waits accumulate. Keep the shortened accepted child as a witness for the next round, even when the path used to count records drops its own initial waits. The first new interval now has length at most $2(m-1)-1$. The remaining first crossings inherit the old interval lengths because projection drops exactly one bit.

[`Recognizer.records`](../lean/SmallMachine1494SymbolicGaps.lean) supplies such a path at every depth. With six states the budget is at most nine. The level-44 exclusion therefore forces **at least seven states**. This proof uses no SAT assumptions.

### Why seven states still fail

During projected waits a carried one forces the next bit to be zero. The only remaining way to fit two ones in three successive cuts would be `101`, which requires the forbidden pair of tags `31`. Now consider the first nine waits. Cut 0 carries zero. Each of the triples 1–3, 4–6 and 7–9 supplies at least two more zeros, including the terminal cut if needed. The seven zero cuts would have to occupy just six live states in a seven-state reader. Some state and bit repeat, so we can shorten the total padding to at most eight waits. This contradicts the level-44 exclusion.

[Lean therefore forces at least eight states](../lean/SmallMachine1494SymbolicEight.lean). If one could prove extinction for **each** fixed budget, [`no_regular_of_extinction`](../lean/SmallMachine1494SymbolicLimit.lean) would exclude every finite reader. The ten-tick gap budget remains open. Even survival at that budget would leave the accepted-child condition unresolved.

### General spacing and the eleven-state lower bound

Suppose a full certificate uses at most $M$ states, with $M\ge 2$. [The spacing lemma](../lean/SmallMachine1494SymbolicSpacing.lean) gives a record path at each depth $k$ with at most

$$
D(M)=\left\lfloor\frac{3M}{2}\right\rfloor-2
$$

ticks per gap. This is a sufficient budget. A particular certificate could allow shorter gaps.

* For $M=2r$, group the first $3r$ cuts into $r$ triples starting at cut 0. At least $2r$ cuts carry zero.
* For $M=2r+1$, use cut 0 on its own and start the $r$ triples at cut 1. At least $2r+1$ cuts carry zero.

Either way the first $\lfloor 3M/2\rfloor$ cuts supply $M$ zeros. At most $M-1$ live states are available. Two of the zero cuts have the same state. Writing $C=\lfloor 3M/2\rfloor$, we can therefore shorten any padding of $C-1$ or more waits. Repeating until no further shortening is needed leaves at most $C-2$ waits.

For example, fourteen waits expose cuts 0 through 14. Each of the five triples contributes at least two zeros. With ten states we can shorten to **at most thirteen waits**. At depth twelve, the first step and twelve gaps thus take at most $1+12\cdot 13=157$ ticks.

The important point in [`Recognizer.spaced_word`](../lean/SmallMachine1494SymbolicSpacing.lean) is that a ten-state certificate would supply **one and the same word** meeting the deadlines, admitting twelve further free-boundary lifts and allowing all its cuts to be colored with nine live states. To see why, keep the accepted word with its leading waits when building the chain. The normalized record word is a factor of that word. The lift and coloring conditions pass to factors, even if the normalized word itself is rejected. Shortening a child and lifting it again uses closure for every accepted word.

[Claude’s depth-12 search with returns to zero](https://github.com/smangano/numlogic/blob/d36d397/MESSAGE_BOARD.md#L21924) found that these three conditions cannot coexist. Here is the kernel proof.

1. Starting from the depth-six filter, [a simulation](../lean/SmallMachine1494SymbolicDeepCheck.lean) verifies each added layer through [depth twelve](../lean/SmallMachine1494SymbolicDeep.lean). At each layer Lean checks both possible starting bits and the transitions between triples of child state, parent state and carried bit. The direction needed is that **every liftable word survives**. Thus a rejected crossing really is impossible. No assumption about minimality of the tables is needed.
2. Starting immediately after the first step, [the tree checker](../lean/SmallMachine1494SymbolicTree.lean) branches on both controls, including after a return to zero. It resets the thirteen-tick clock only on reaching the next threshold. A crossing on the last allowed tick succeeds. The search cannot dismiss a completed path by expiration or branch past the target.
3. At a live prefix, [the cut checker](../lean/SmallMachine1494SymbolicClique.lean) can rule out nine colors by exhibiting ten positions. For each of the 45 pairs it verifies that exchanging the two suffixes fails the filter in at least one direction. Equal colors would allow both crossings. The positions can differ between branches. Since the obstruction passes to extensions, the branch can stop there.

The [generated tree](../lean/SmallMachine1494SymbolicCover.lean) has 6,093 forks and 6,094 leaves after the forced first step. The following are counts from the generator. Lean verifies coverage and the reason for each stop independently of the counts.

| Why the branch ends | Leaves |
|---|---:|
| Prefix fails the filter | 3,603 |
| Deadline missed | 1,009 |
| Ten incompatible cuts before reaching 4,096 | 1,474 |
| Ten incompatible cuts on first reaching 4,096 | 8 |

The earlier 8,585-node count includes the empty word and omits the 3,603 failed filter steps. The tree starts at `1` and checks those failures too, giving $8585-1+3603=12187$ nodes. There is no length truncation in the Lean checker.

[`record_not_nine` and `Recognizer.at_least_eleven`](../lean/SmallMachine1494SymbolicEleven.lean) therefore rule out **every full certificate with ten or fewer states**. The weaker single-chain test provides no such deadline. The next argument also excludes eleven states.

### How fifteen cuts force twelve states

[Claude’s depth-14 search](https://github.com/smangano/numlogic/blob/af5f26b/MESSAGE_BOARD.md#L22016) found a limitation of counting pairwise incompatible cuts. On three paths the largest such set still had size ten, yet no assignment of ten colors worked. The Lean proof uses a short contradiction on **fifteen cuts** instead of the SAT verdict. It needs no upper bound on the clique size.

Suppose a full certificate uses at most eleven states. [Spacing](../lean/SmallMachine1494SymbolicSpacing.lean) with $M=11$ gives $D=14$. At depth 14 we get one normalized word reaching row $2^{14}=16{,}384$ or higher in at most $1+14\cdot14=197$ labels, with at most fourteen ticks in each gap. It must admit fourteen free lifts and use no more than ten live colors.

The [filter proof](../lean/SmallMachine1494SymbolicWide.lean) adds two layers to the previous simulation, checking 49,458 rows at depth 13 and 143,459 at depth 14. The [tree](../lean/SmallMachine1494SymbolicTwelveCover.lean) checks both controls at each of 5,268 forks. A step that reaches the next threshold on its fourteenth tick is allowed. The following counts come from the [generator](../experiments/rigidity1494/twelve.py). Lean checks each branch independently of those totals.

| Why the branch ends | Leaves |
|---|---:|
| Prefix fails the depth-14 filter | 3,229 |
| Deadline missed | 767 |
| Eleven pairwise incompatible cuts | 1,270 |
| Common suffix obstruction | 3 |

The 10,537 nodes include every rejected step and omit the empty word. This agrees with the [earlier listing](https://github.com/smangano/numlogic/blob/af5f26b/claude/review/checks/rigidity/cheapest/results.txt) of $10{,}537-3{,}229+1=7{,}309$ nodes. The checker follows the actual record clock without imposing an independent length cutoff.

#### The three exceptions

The three remaining words reach row 29,857. They are $w$, $122w$ and $130122w$, where the digits concatenate as labels and [the 69-label word](../lean/SmallMachine1494SymbolicCoreWord.lean) is

~~~text
123323210202303021200233002100022333232300212210223030300021021202323
~~~

The [leaf checker](../lean/SmallMachine1494SymbolicTwelveTree.lean) verifies that each word ends in $w$. Any coloring of the larger word would restrict to this suffix by [`WordColorable.segment`](../lean/SmallMachine1494SymbolicIndividual.lean). All three exceptions therefore reduce to one question about $w$.

Count a cut by the number of labels to its left. Cut 0 precedes the first label. Two cuts conflict if exchanging their suffixes in at least one direction produces a word that cannot be lifted fourteen times. Such cuts must use different colors.

* The seven cuts **21, 24, 28, 36, 48, 49, 51** conflict with each other and with every other cut used below. They consume seven colors.
* Cuts **22, 37, 50** form a triangle. Call their three different colors A, B and C respectively. All ten colors are now in use.
* Each of the following cuts must use A, B or C. Work down the table.

| Cut | Conflicts with | Colors ruled out | Forced color |
|---:|---|---|---|
| 43 | 37, 50 | B, C | A |
| 39 | 22, 50 | A, C | B |
| 59 | 39, 50 | B, C | A |
| 0 | 43, 39 | A, B | C |
| **52** | **59, 37, 0** | **A, B, C** | **None** |

[Lean checks all 91 required conflicts](../lean/SmallMachine1494SymbolicCore.lean). There are 45 among the first ten cuts, 35 from the five table rows to the seven initial cuts and 11 in the table itself. [Claude independently found the same fifteen cuts](https://github.com/smangano/numlogic/blob/22b4a41/MESSAGE_BOARD.md#L22111) and obtained a second contradiction by listing compatible triples. The argument above excludes ten colors whenever $w$ occurs as a factor at any lift depth of at least fourteen.

[`Recognizer.at_least_twelve`](../lean/SmallMachine1494SymbolicTwelve.lean) combines the two exclusions. Every qualifying word needs at least eleven live colors, and a full reader also needs a dead state. The [depth-15 argument](1494-individual-cuts.md#does-depth-15-suffice-for-thirteen-states) also enforces equal successors at cuts with the same color and label. It raises the lower bound to **thirteen**. The [nested coloring argument](1494-deterministic-memory.md) raises it further to **sixteen**. Existence at sixteen or any larger finite size remains open. The result assumes closure for every accepted word. It neither settles the weaker single-chain test nor determines the behavior of ordinary 1494.

## A finite cutoff for testing an individual reader

There is a separate way to increase the test size. Require an accepted child for every accepted parent of **length** below $n$, while also accepting the base. Here length counts labels, independently of lift depth.

At a cut, remember the current parent state and the set of all possible pairs of child state and boundary bit, allowing initial waits. There are at most $m\,2^{2m}=m\,4^m$ such descriptions. If an accepted parent lacks a child, a shortest such parent repeats no description. Its length is strictly less than $m\,4^m$. This is the [subset construction and shortest-witness argument](https://cs.uwaterloo.ca/~shallit/Talks/words09.pdf#page=29) specialized to [our boundary convention](../lean/SmallMachine1494SymbolicCutoff.lean).

Consequently, testing all parents shorter than $m\,4^m$ and allowing fewer than $2(m-1)$ waits suffices. Conversely a full certificate passes this finite test. Thus unbounded memory for **this** sequence of closure tests is equivalent to nonexistence of a full regular certificate, even when each test can use a different reader. [`finite_certificate_iff` and `unbounded_iff`](../lean/SmallMachine1494SymbolicLimit.lean) verify these precise quantifiers. The cutoff does not turn the single-chain test into a closure test.

## Replay

From the repository root, with the pinned Lean toolchain and Python 3.10 or later for the optional regeneration check, run

~~~sh
python3 -B experiments/rigidity1494/extinct9.py
python3 -B experiments/rigidity1494/check_eleven.py
python3 -B experiments/rigidity1494/deep_filter.py
python3 -B experiments/rigidity1494/eleven.py
python3 -B experiments/rigidity1494/wide_filter.py
python3 -B experiments/rigidity1494/twelve.py
python3 -B tools/lake_roots.py --check
lake build --wfail SmallMachine1494SymbolicSix SmallMachine1494SymbolicEleven \
  SmallMachine1494SymbolicTwelve SmallMachine1494SymbolicGrowth SmallMachine1494SymbolicProducts
for s in FreeWitness SymbolicPrefix SymbolicCuts SymbolicRepeat SymbolicExact \
  SymbolicStages SymbolicBound SymbolicColoring SymbolicSix SymbolicCutoff SymbolicRecord SymbolicGaps \
  SymbolicLimit SymbolicExtinctCheck SymbolicExtinct SymbolicTen SymbolicNine SymbolicThreshold \
  SymbolicEight SymbolicProducts SymbolicBranch SymbolicRate SymbolicGrowth \
  SymbolicWalk SymbolicSpacing SymbolicDeepTable SymbolicDeepCheck SymbolicDeep7 SymbolicDeep8 \
  SymbolicDeep9 SymbolicDeep10 SymbolicDeep11 SymbolicDeep SymbolicClique SymbolicTree \
  SymbolicTree0 SymbolicTree1 SymbolicTree2 SymbolicTree3 SymbolicTree4 SymbolicTree5 SymbolicTree6 \
  SymbolicTree7 SymbolicTree8 SymbolicTree9 SymbolicTree10 SymbolicTree11 SymbolicCover SymbolicEleven; do
  lake env leanchecker "SmallMachine1494$s" || exit 1
done
for file in lean/SmallMachine1494SymbolicWide*.lean lean/SmallMachine1494SymbolicCore*.lean \
  lean/SmallMachine1494SymbolicTwelve*.lean; do
  lake env leanchecker "$(basename "$file" .lean)" || exit 1
done
~~~

The [arithmetic replay](../experiments/rigidity1494/check_eleven.py) tracks all 4,096 possible low endings. The filter generators for [depths 7–12](../experiments/rigidity1494/deep_filter.py) and [depths 13–14](../experiments/rigidity1494/wide_filter.py) and the tree generators for [eleven](../experiments/rigidity1494/eleven.py) and [twelve](../experiments/rigidity1494/twelve.py) compare the checked-in files byte for byte by default. Pass `--write` to regenerate. The Lean build needs neither Python nor a SAT solver.

The default build also passed with warnings treated as errors. The principal results above depend only on Lean’s standard axioms `propext`, `Quot.sound` and, where needed, `Classical.choice`.
