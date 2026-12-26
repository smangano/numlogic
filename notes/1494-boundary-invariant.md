# How much information does a 48-tick proof need on 1494?

26 December 2026 · [Boundary B and its census](1494-boundary-b.md) · [Cut 27 of D](1494-period-96.md) · [Replay](#replay)

**The conjecture for B remains open.** A backward induction works on the control. On B it exposes a specific loss of information. Even if we give every height its own table, the table of 20-bit blocks must accept a 72-tick word at height 96. Running that word through the actual rule gives three different cells exactly where B requires one repeated cell.

| What the proof can see at each tick | D at cut 27, phase modulo 48 | B, phase modulo 24 |
|---|---:|---:|
| One fixed table of allowed block transitions | Minimum 18 bits | More than 20 bits required |
| A separate table for each height | Minimum 12 bits | More than 20 bits required |

These are computational results about **universally checking individual transitions**. A test can see the phase, the entering scanner state, the current $k$-bit block and the next $k$-bit block. The scanner determines all but the top bit of that next block. The table has no memory of which path supplied an allowed transition. A general automaton could have that memory. We do not have a lower bound growing with height.

There is also a fully kernel-checked obstruction. Any fixed test that inspects at most 17 successive **temporal cells** at a time on legal bottoms fails on B, even with the absolute tick available. These two memory measures count different things.

[Follow-up on disagreement runs](1494-swap-runs.md) classifies what a longer cycle would have to do at its last differing column and tests three-tick weights.

## The induction

At each bit position read down the rows of an orbit. A cell is the state $q$ entering that bit and its emission $e$. Write a whole column as $c(t)=(q_t,e_t)$. The input bit is $x_t=e_t\mathbin{\mathrm{XOR}}[q_t\ne A]$. The column one bit higher is

$$
U(c)(t)=(\operatorname{next}(q_t,x_t),x_{t+1}).
$$

Here a 1 emission advances the state cyclically through A, B, C, and a 0 emission resets it to A. The second coordinate uses the **next** tick, including the wrap at the end. At the bottom all states are A and the emissions are the parity bits of the actual integers.

For a boundary $b$ seek a collection $L$ of periodic columns with three properties.

1. It contains $b$.
2. If $U(c)$ belongs and $c$ is periodic, then $c$ belongs.
3. Every member whose states are all A repeats after 48 ticks.

Pulling back through the height of any completion proves the desired return. Conversely a legal periodic bottom that reaches $b$ constructs an actual integer cycle. Start with the specified upper integers at $b$ and prepend the decoded bit at each level. One scan gives the next integer after dropping its low emission. Equality of the parity streams forces equality of the integers by [driver recovery](../lean/ScannerBoundary.lean).

Thus the unconstrained existence of $L$ is equivalent to the desired result. Taking the exact set of predecessors simply restates the difficulty. The point of the tables is to make the induction checkable. [Lean verifies the equivalence](../lean/SmallMachine1494BoundaryInvariant.lean) and [checks the boundary data](../lean/SmallMachine1494BoundaryWitness.lean). B has least period 24. C02 matches it at 48 and D at 155, including the upper integers. Their least periods are 24 and 48. Any common return time must be a multiple of 48. A proof at 48 would leave exactly those two possible least periods, without classifying the individual cycles.

## First control with the full blocks

The [rank checker](../experiments/SmallMachine1494CutInvariant.py) independently reproduces the earlier cut-27 exclusion. At each height vertices are pairs of phase and block. Give each vertex an integer rank. On every edge demand either a strict increase or two zeros. Around any closed walk the only possibility is all zeros. Negative and positive ranks let the generator remove sources and sinks respectively.

First allow all entering states. Each taller closed walk projects by dropping its low bit, so only children of the surviving vertices need consideration. Then test A alone at that height. Never use the A restriction to prune future heights. The verifier recomputes edges from the base-six digits of 1494, independently of the generator's incremental rule.

At cut 27 of D the check covers 125,086 candidate vertices, 309,936 free edges and 51,575 bottom edges. At phase zero the only surviving A return has height 27 and block `0x1f10836`. The free layer at 51 is empty. Every greater height is therefore excluded. With the given upper integers this uniquely recovers D. The [rank implication](../lean/SmallMachine1494BoundaryRanks.lean) and [control theorem](../lean/SmallMachine1494BoundaryControl.lean) are in Lean. The rank values and uniqueness test are checked in Python.

## What the table search decides

Let $X_t$ encode the $k$ low input bits read from $c,U(c),\ldots,U^{k-1}(c)$ at tick $t$, low bit first. Write the signature as

$$
V(c,t)=(t\bmod p,X_t,q_t,X_{t+1}).
$$

A column passes table $S$ if every one of its signatures is in $S$. Start with the signatures of $b$. Let $P(S)$ be the signatures of all periodic $c$ for which $U(c)$ passes $S$.

* For a single fixed table iterate $S\gets S\cup P(S)$. Each stage is forced by every candidate. A safe fixed point supplies a proof.
* For separate heights let $S_{h+1}=P(S_h)$. A proof may now use completely different tables at two heights, even with unlimited knowledge of the height. Induction still forces $S_h$ into its table at height $h$. If an unsafe word passes $S_h$, **every** such proof fails. An empty layer closes the induction. More generally a later layer contained in an earlier layer suffices once the intervening safety tests pass.

[Lean proves the fixed-table claims](../lean/SmallMachine1494BoundaryLocal.lean) and [their height-dependent counterparts](../lean/SmallMachine1494BoundaryLayers.lean). To apply them one must actually compute $P$ over arbitrary periods.

### Computing a step without a lap limit

Regard a signature as an edge between phase-labelled blocks. To add a bit $d$ below $X_t$, try every new entering state $r$ with $\operatorname{next}(r,d)=q_t$. Lift the two endpoints to

$$
2X_t+d,\qquad 2X_{t+1}+(X_t\bmod 2\mathbin{\mathrm{XOR}}[q_t\ne A]).
$$

The added destination bit is the old emission. Keep edges whose ends lie in the same strongly connected component, then reduce both blocks modulo $2^k$. This order matters. Projecting first permits a change of the forgotten bit within one traversal.

Every periodic predecessor supplies such a closed walk, repeating its period to align with the clock if necessary. Conversely each retained edge lies on a closed walk. Rotate the walk to phase zero. Read off its entering states and its low bits to recover a column. Consistency of consecutive edges reconstructs every higher bit in the block. Inductively, removing the low bit supplies a coherent walk one level up. The [Lean projection lemmas](../lean/SmallMachine1494BoundaryProjection.lean) prove this reconstruction, the predecessor test and the reduction to fewer bits. Consequently failure at $k$ rules out every smaller block size with that clock.

For the safety test restrict to A. If a component branches, take a return walk through each of two different successors. Follow the first twice, then the second twice. The two departures are separated by a multiple of 48 because every loop has length divisible by 24. Different successors are inconsistent with a 48-periodic bottom, since the block is determined by the next $k$ parity bits. With no branching, each cyclic component is a simple circuit. Its size must divide 48. The program replays a closed word and checks the actual parity discrepancy whenever it reports failure.

### Results

| Boundary | Table | Bits | Round | Vertices | Signatures | Outcome |
|---|---|---:|---:|---:|---:|---|
| D, cut 27 | Fixed | 17 | 67 | 1,178,416 | 3,471,341 | 2,208-tick obstruction |
| D, cut 27 | Fixed | 18 | 53 | 71,004 | 177,191 | Safe fixed point |
| D, cut 27 | Separate | 11 | 64 | 31,667 | 109,879 | 192-tick obstruction |
| D, cut 27 | Separate | 12 | 51 | 0 | 0 | Empty |
| B | Fixed | 17 | 55 | 564,607 | 1,641,542 | 960-tick obstruction |
| B | Fixed | 20 | 73 | 4,536,550 | 13,253,886 | 2,400-tick obstruction |
| B | Separate | 17 | 75 | 564,999 | 1,652,413 | 576-tick obstruction |
| B | Separate | 18 | 81 | 785,042 | 2,229,819 | 72-tick obstruction |
| B | Separate | 20 | 96 | 3,410,000 | 9,796,529 | 72-tick obstruction |

A fixed-table round pools observations from different heights. Only the separate-table round is an exact height index. Neither form keeps the whole history of a path. For example, the 11-bit control still admits words at 64 even though the exact free graph became empty at 51.

### The false positive at 96

Here is the 20-bit obstruction in tick order, split into laps of B.

```text
100010100001010100100100
001100111111100101111100
011001001101110010110101
```

All 72 observed transitions are forced into the table at height 96. The [search](../experiments/SmallMachine1494BoundaryCover.cpp) uses an implicit graph and Tarjan's algorithm. A [second implementation](../experiments/SmallMachine1494BoundaryCheck.cpp) starts with B's 24 codes, directly scans 21 bits, builds the transpose and uses Kosaraju's algorithm. They agree on all 97 layer counts. The second program checks this word has least period 72 and first belongs at 96.

Now apply $U$ exactly 96 times to the entire word. The codes $2q+e$ at ticks 0, 24 and 48 are **4, 1 and 2**. Every rotation of B would have three identical codes. Moreover a period of 48 propagates upward, so a match at any earlier height is impossible too. [Lean verifies this replay](../lean/SmallMachine1494BoundaryReplay.lean) including the seam. It does not exclude a later match.

The exact missing Lean premise is `WalkAt96` in [BoundaryProjection](../lean/SmallMachine1494BoundaryProjection.lean). This says that the 72-tick word passes the least forced layer at 96. Both programs check this finite fact. The Lean theorems `if_walk_no_layers` and `if_walk_no_plain` give the obstruction conditional on it. The actual word is a counterexample to the adequacy of these observations at that height. It supplies no new integer cycle.

## A smaller obstruction entirely in Lean

[The fork proof](../lean/SmallMachine1494BoundaryFork.lean) uses two actual period-24 cycles. C16 reaches B at height 143 and C28 at 256. Their parity words share the 16 bits `0100001101011111` starting at phase 22. At the next bit they disagree. Starting at that common part, alternate 48 ticks of one with 48 of the other and realign to phase zero.

Any 17-cell window crossing a switch uses at most 16 cells from the new word, all of them identical to what the old word would have supplied. Every window occurs in one of the genuine words at exactly the same tick. The splice fails shift 48. Any fixed universal test local to 17 consecutive bottom cells must therefore fail. This argument allows arbitrary behavior of the test away from legal bottoms. It cannot combine different height tables, since the two real cycles reach B at different heights.

The [finite control check](../experiments/SmallMachine1494BoundarySplice.py) also verified all 27 known period-24 completions and both phase-zero alignments of D. They supply 696 different rotated 48-bit words. Their first 17 bits distinguish all 696. For these controls alone a window of 18 bits determines the continuation, with or without phase tags. This says nothing about closure on intermediate columns. A pair of adjacent $k$-bit blocks uses at most $k+1$ temporal cells. Thus `no_small` in Lean rules out fixed block tables through $k=16$ for any clock.

### Ordinary finite automata

For a language test reading a bottom as a finite binary word with a distinguished start, the same controls give lower bounds even with nondeterminism. Each 48-bit word $w$ must be allowed tripled. Split $w^3$ after $48+i$ bits. Use $i=0$ for every aligned word and also $i=24$ for the two alignments of D. Each crossed prefix and suffix has length a multiple of 24. At equal offsets, shift 48 would force equality of the two different end blocks. At unequal offsets, length 120 or 168 would force period dividing 24, impossible at the D end. The accepting paths must occupy distinct states at the splits, giving **31 states** even if a separate check enforces length.

If the recognizer must itself reject lengths outside multiples of 24, shift the splits by all 24 possible residues to get **744**. Another way to obtain 744 is to require all rotations of the controls with external length checking. This gives 648 words of least period 24 and 48 of least period 48, the latter contributing twice. The script checks every crossed pair. These bounds concern ordinary finite-word automata on parity symbols, with no free phase clock in the transition alphabet. They do not rule out a regular invariant.

## Scope and prior work

[Chen et al., pp. 1–3 and 5](https://anthonywlin.github.io/papers/fmcad17_full.pdf#page=3) use regular inductive invariants for safety on parameterised systems. [Cousot and Cousot, Theorem 1](https://pcousot.github.io/publications/CousotCousot-CAV02.pdf#page=4) give the fixed-point framework. [Bouajjani et al., §§4.2.3 and 4.4](https://www.fit.vut.cz/person/vojnar/public/Publications/armc-sttt-12.pdf#page=8) discuss collapsing automaton states and refining after spurious paths. Here we retain one relation of observed transitions, optionally indexed by exact height. These general methods supply proof obligations and explain the risk of splicing. They give no memory threshold for 1494.

For the strip construction see [Jeandel and Rao, §§2 and 3.2.1](https://arxiv.org/pdf/1506.06492#page=5) and [Labbé, §2.4](https://arxiv.org/pdf/1808.07768#page=8). For the distinction between local factors and regularity see [Crespi Reghizzi and San Pietro, Definition 1](https://arxiv.org/pdf/1108.3626#page=3). We use cyclic factors with no end markers. The automaton bound applies [Glaister and Shallit, Theorem 1](https://cs.uwaterloo.ca/`shallit/Papers/nfa.pdf#page=2) to the particular words above. These are applications of established methods. No priority claim is made.

**Decision.** Stop this test at 20 bits. The control closes and the stronger B test has a reproducible obstruction. An invariant could still track compatibility of several observations along the same history. A specific requirement for any proposed refinement at height 96 is that it exclude the displayed word while preserving every genuine predecessor of B.

## Replay

Run from the repository root. The rank file and logs are reproducible and can stay in a temporary directory. The search stops inconclusively at its resource caps of 6.5 million vertices or 120 rounds. No reported case reached a cap.

```sh
work=$(mktemp -d)
python3 -B experiments/SmallMachine1494CutInvariant.py --write "$work/control.json"
python3 -B experiments/SmallMachine1494CutInvariant.py --check "$work/control.json"
python3 -B experiments/SmallMachine1494CutInvariant.py --b-height 48
python3 -B experiments/SmallMachine1494BoundarySplice.py
c++ -O3 -std=c++17 experiments/SmallMachine1494BoundaryCover.cpp -o "$work/cover"
python3 -B experiments/SmallMachine1494BoundaryCover.py "$work/cover" --save "$work"
c++ -O3 -std=c++17 experiments/SmallMachine1494BoundaryCheck.cpp -o "$work/check"
"$work/check" > "$work/replay.txt"
head -n 97 "$work/B-layer-20.txt" > "$work/first"
head -n 97 "$work/replay.txt" > "$work/second"
diff -u "$work/first" "$work/second"
```

Build the nine modules, replay their compiled proofs, and print the dependencies of the public theorems. On this revision the 107 theorems use at most `propext`, `Classical.choice` and `Quot.sound`. The external finite checks are separate from the kernel proofs.

```sh
lake build --wfail SmallMachine1494BoundaryControl
echo 'import SmallMachine1494BoundaryControl' > "$work/axioms.lean"
for f in lean/SmallMachine1494Boundary?*.lean
do
    m=$(basename "$f" .lean)
    lake env leanchecker "$m"
    awk -v m="$m" '/^theorem / {print "#print axioms " m "." $2}' "$f" >> "$work/axioms.lean"
done
lake env lean "$work/axioms.lean"
```
