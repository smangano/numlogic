# How much memory would a repeatable lift need?

[The extension rule](1494-repeated-lifts.md#what-a-symbolic-certificate-would-have-to-prove) · [SAT search](../experiments/rigidity1494/symbolic_lifts.py) · [Replay log](../results/rigidity1494/symbolic-lifts.txt)

**The search excluded every complete deterministic word automaton through eight states** for the certificate defined below. CaDiCaL and Glucose agree using the same encoder. **Lean independently proves that at least seventeen states are necessary** in the [follow-up on deterministic cut colors](1494-deterministic-memory.md). The four cuts below already force five even for a weaker finite-depth test. Lean also proves that any such certificate would imply a single escaping control sequence for 1494 with the lowest bit free.

These results concern a proposed proof of growth. They leave open whether controlled heights are unbounded, whether a larger certificate exists and how the ordinary machine behaves. The states counted here read **step labels in time**. A safety reader instead scans the bits of an integer at a fixed time. Neither lower bound here applies to that reader.

## The condition we tested

Each label gives the parity of the current high part and the chosen control, encoded as twice the parity plus the control bit. Take any language $L$ of finite label words. It can include words that no actual path follows. Require $1\in L$ for the step from 0 to 1. Every $w\in L$ must have a child $v\in L$ with

$$
 a_0(v,r) = 0, \qquad P_r(v) = 0^d w
 \qquad (d\ge 0,\ r\in\{0,1\}).
$$

Here $P_r$ is the [local projection](1494-repeated-lifts.md#two-restrictions-on-a-possible-family) with right boundary bit $r$. The first bit $a_0$ is the parity encoded by the first child tag, or $r$ for the empty word. The empty word may be accepted. This makes the exclusion cover languages that forbid it too.

The wait belongs on the **parent** side. The child labeled `12` with terminal bit 1 projects to `01`. The genuine child path is $0\to1\to3$. On projection it becomes $0\to0\to1$. Demanding a single child step for the one-step parent would incorrectly rule this out. Conversely, an isolated child tag `2` can project to `1` only by starting at bit 1. The checker rejects that shortcut. No number of waits rescues `131`, which contains `31`.

[Lean](../lean/SmallMachine1494Symbolic.lean) checks the local rule against the actual scan. Once the padded parent is genuine, the child is genuine and its endpoint is twice the parent's endpoint plus $r$. Thus the language contains a path from zero to at least $2^j$ for every $j$. The existing [infinite-path theorem](../lean/SmallMachine1494FreeRay.lean) then gives one escaping control from seed 2. This last step uses finite branching of **forward controls**.

## A direct proof of the first four exclusions

A factor is a contiguous segment of an accepted word. Cut the child over that same interval, after the parent's leading waits. Its endpoints may use either extra bit. The segment remains a factor of an accepted word. Repeat this argument four times. Every factor must therefore pass a four-level test with both boundaries free.

The [verified filter](../lean/SmallMachine1494SymbolicDepth.lean) has 17 states. Lean verifies the needed implication at each level by checking how a child transition projects to a parent transition. State 6 is rejecting. The proof needs no minimality claim about the filter.

Choose a genuine accepted path from 0 ending at least at 32. Every such path passing this filter contains all three words below.

| Required factor | Number of entries in the invariant while avoiding it | Largest row in those entries |
|---|---:|---:|
| `123323` | 18 | 7 |
| `233232102` | 23 | 14 |
| `21020230` | 29 | 29 |

Each [invariant](../lean/SmallMachine1494SymbolicBound.lean) remembers the current integer, the test state and a known suffix of the labels read so far. It contains the start. At every legal step either the test rejects, the factor appears, or the table includes a valid new entry. All entries stay below 32, which proves the claim for paths of **any duration**.

Now consider these four cuts inside the three words.

| Cut | Left | Right |
|---|---|---|
| A | `233232` | `102` |
| B | `23323` | `2102` |
| C | `210` | `20230` |
| D | `123` | `323` |

If two cuts used the same state, the left part of either could be joined to the right part of the other, keeping the surrounding accepted contexts. For instance, joining D's left part and A's right part gives `123102`, which already fails at `31`. For each of the six pairs at least one crossed word fails the four-level test. [Lean checks the six conflicts](../lean/SmallMachine1494SymbolicSplice.lean). This is [Birget's fooling set argument as proved by Jirásková, Lemma 1.2](https://www.numdam.org/item/10.1051/ita:2006032.pdf#page=4).

All four states must be live, meaning that some continuation leads to acceptance. There must also be a dead state because nothing containing `31` can be accepted. Thus a complete deterministic recognizer needs at least five states. This argument gives `Recognizer.at_least_five`. The [seven-cut coloring argument](1494-compulsory-cuts.md#why-five-colors-force-six-states) raises this to six even for a finite chain passing the unrestricted factor test at depth five or more.

## How the SAT exclusion works

[The Lean reductions](../lean/SmallMachine1494SymbolicPrefix.lean) justify the following simplifications.

1. Keep only reachable live states. The word `31` forces at least one dead state. With eight total states, at most seven remain.
2. Accept every path from the initial state that stays in this graph. This is exactly the prefix closure. A prefix inherits a child by cutting off the unwanted end and retaining the shared bit at the cut. Every walk from any live vertex occurs as a factor of an accepted word.
3. While projecting waits, remember a live vertex and a bit. Repeating a pair allows the intervening waits to be deleted. With $n$ live vertices a successful lift needs at most $2n-1$ waits. Thus 13 waits suffice at eight total states. No fixed waiting limit for arbitrary languages was assumed.

The remaining verification is computational. [The encoder](../experiments/rigidity1494/symbolic_lifts.py) tries one through seven reachable live vertices. It uses Boolean variables for partial deterministic transitions. An undefined transition goes to the omitted dead state. The vertices are numbered in breadth-first order, examining labels in order 1, 2, 3, 0. This removes only renamings, since any reachable deterministic graph admits this numbering.

Each walk must pass the **six**-level unrestricted test, computed by composing the two-state lift relation, determinizing and minimizing. This test has 44 states, separate from the candidate's state budget. The SAT constraints propagate all reachable pairs of test state and live vertex and forbid the rejecting test state. This preliminary restriction is necessary even when the walk begins inside a word.

For each remaining candidate, a second check explores a finite product. One component reads the parent. The other remembers the **set** of all possible pairs of child vertex and extra bit. For prefixes, begin at the initial vertex with bit zero and saturate under projected zeros. For factors, begin with all pairs. Advance the set on every parent letter, allowing either terminal bit. A reachable empty set gives an uncovered word. Exhausting the product checks every length.

Each uncovered word adds a necessary implication to SAT. If the word is readable then at least one child must be possible. The clauses force every reachable parent mark forward. Every claimed child mark needs an actual predecessor and transition. True reachable sets satisfy both directions of this reasoning. Constraints can therefore exclude many candidates at once. An UNSAT answer for the accumulated implications rules out every graph of that live size, even though only a few candidates needed a full check.

| Complete states, with one sink | CaDiCaL candidates before UNSAT | Glucose candidates before UNSAT |
|---:|---:|---:|
| 2 | 1 | 1 |
| 3 | 2 | 2 |
| 4 | 11 | 10 |
| 5 | 15 | 14 |
| 6 | 23 | 22 |
| 7 | 33 | 31 |
| 8 | 41 | 34 |

One state already fails because the language must accept `1` and reject `31`. Multiple dead states or unreachable states only reduce the live budget. Both solvers used the same Python encoding. Lean does not certify its six-level computation, its clauses or the UNSAT results. We stopped at the planned cap of eight.

[Claude’s review](https://github.com/smangano/numlogic/blob/c8534c7/MESSAGE_BOARD.md#L21210) reproduced the CaDiCaL exclusion and the five Lean replays. His [separate enumerator](../claude/review/checks/rigidity/steer/cert_brute.py) uses its own lift table and inclusion check. It found zero certificates among 8, 4,374 and 12,582,912 partial graphs with the base edge on one, two and three live vertices respectively. This cross-check covers two through four total states. The [record-gap argument](1494-symbolic-depth.md#from-a-regular-certificate-to-a-gap-bound) and [spacing improvement](1494-symbolic-depth.md#why-seven-states-still-fail) now cover sizes five through seven as well. The [depth-twelve argument](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) covers sizes eight through ten independently of both solvers. The [depth-fourteen argument](1494-symbolic-depth.md#how-fifteen-cuts-force-twelve-states) excludes eleven as well. The [depth-fifteen argument](1494-individual-cuts.md#does-depth-15-suffice-for-thirteen-states) excludes twelve by enforcing deterministic transitions. The [nested coloring proof](1494-deterministic-memory.md) also excludes readers with thirteen, fourteen or fifteen states.

## Replay

Run from the repository root. The controls use only Python 3.10 or later. Install `python-sat==1.9.dev27` in the Python environment for the two solver replays. A timeout leaves the unfinished size undecided.

~~~sh
python3 -B experiments/rigidity1494/symbolic_lifts.py --controls-only
for n in 1 2 3; do
  python3 -B claude/review/checks/rigidity/steer/cert_brute.py "$n" || exit 1
done
python3 -B experiments/rigidity1494/symbolic_lifts.py --solver cadical195
python3 -B experiments/rigidity1494/symbolic_lifts.py --solver glucose4
python3 -B tools/lake_roots.py --check
lake build --wfail SmallMachine1494SymbolicBound
for s in Symbolic SymbolicPrefix SymbolicDepth SymbolicSplice SymbolicBound; do
  lake env leanchecker "SmallMachine1494$s" || exit 1
done
~~~

`#print axioms` for `SmallMachine1494Symbolic.Recognizer.at_least_five` reports only `propext` and `Quot.sound`. The escape implication also uses `Classical.choice`.
