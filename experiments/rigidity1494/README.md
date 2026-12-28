# Finite proof memory on 1494

[Results and interpretation](../../notes/1494-rigidity-pilot.md) · [Pilot table](../../results/rigidity1494/bounds.csv) · [Original design](../../notes/rigidity-proposal.md)

Run from the repository root with Python 3.10 or later. Keep assertions enabled. No Python packages are required for the pilot. The separate [symbolic lift search and both solver replays](../../notes/1494-symbolic-search.md#replay) use python-sat.

~~~sh
python3 -B experiments/rigidity1494/controls.py | cmp results/rigidity1494/controls.json -
python3 -B experiments/rigidity1494/conflicts.py --check results/rigidity1494/conflicts.json
python3 -B experiments/rigidity1494/pilot.py
~~~

The last command checks the saved upper certificates, direct conflict cliques, colorings and common-extension witnesses. It reads the recorded SAT exclusion budgets in `pilot.py`. To **recompute** those lower bounds run both commands below. The pilot used CaDiCaL 3.1.0 and Z3 4.15.4 on the same DIMACS encodings. A timeout fails the replay. A longer per-instance limit can be given to either solver.

~~~sh
python3 -B experiments/rigidity1494/pilot.py --solver cadical --seconds 240
python3 -B experiments/rigidity1494/pilot.py --solver z3 --seconds 240
~~~

The exploratory solver runs included timeouts. In particular the uniform eight-message instances at 11 and 12 bits were still unresolved after 200 seconds each with CaDiCaL and 150 seconds each with Z3. The reported lower bounds come only from conflicts, a failed empty summary or solver exclusions reproduced by both solvers. No SAT proof logs are assumed or stored.

## Data and coverage

* [controls.json](../../results/rigidity1494/controls.json) contains the literal transducers and the independent direct and abstract checks. Where a path fails, the substitutions record the step, actual value and replacement. Replay each tick between substitutions. All in-range orbits are followed until repetition or exit.
* [conflicts.json](../../results/rigidity1494/conflicts.json) records both witness incidence counts and deduplicated graph edges. A pair of low words is incompatible if there is a common high word at which one is reached from a start and the other leads to overflow. Low words with identical reached and forbidden masks have identical neighborhoods and no edge between them. The verifier checks each clique by actual trajectories and checks a proper coloring using the same number of colors. This settles the maximum clique and chromatic number of the direct graphs. Further substitutions may still invalidate a coloring.
* [messages.json](../../results/rigidity1494/messages.json) encodes each message function as one base-36 digit per low word in ascending order. Uniform cases inherit a tight table unless overridden. `extend5` gives alternative parent tables, with child message equal to the old message plus the number of parent messages times the appended bit.
* [checks.json](../../results/rigidity1494/checks.json) contains the closure outcomes, failing paths and extension witnesses. For a failure, `inputs` lists one concrete source per edge. At a substituted index the previous output and current input share the same high word and low message. `overflow` is the last actual output. An extension edge `[x,y,j,u]` at width $n$ asserts a direct conflict at width $j$ between $x+2^nu$ and $y+2^nu$, with $0\le u<2^{j-n}$. This includes leading zero bits.
* [bounds.csv](../../results/rigidity1494/bounds.csv) has one row per width and ceiling. `vertices`, `included_highs` and `included_rows` describe the saved upper certificate. `next_lower` and `through14_lower` count exhibited common-extension cliques. Combine them with `messages_lo` by taking the maximum. `next_saved` is the one-step refinement of the saved standalone witnesses. `through14_profiles` and `through14_saved` are the costs of two backward refinements through 14. These three columns are upper bounds. The explicit five-to-six-bit tables do better than blindly refining the standalone tables.

Regenerate the deterministic conflict file with `python3 -B experiments/rigidity1494/conflicts.py > results/rigidity1494/conflicts.json`. To rewrite the CSV and checks after an intentional certificate change use `python3 -B experiments/rigidity1494/pilot.py --write`. The checks also run in write mode.

## Why the closure check is exact

The scanner starts in state 0. In state 0 it copies the input bit. In states 1 and 2 it flips it. An emitted zero resets the state. An emitted one advances it modulo three. Continue over zeros until the state is 0. Discard the lowest emission. The independent controls decode this table directly from the integer 1494 in base six.

At cut $n$, scanning $L$ for exactly $n$ positions leaves state $q$ and low output $y$ after dropping its first bit. Let $S_q(H)$ be the unshifted scan of $H$ including its tail. Then

$$
F(L+2^n H)=y+2^{n-1}S_q(H).
$$

Write $S_q(H)=2H'+e$. The next low word is $L'=y+2^{n-1}e$. [machine.py](machine.py) groups all possible low edges by message, state and bit $e$. Keeping one witness per possible target message preserves the full existential graph. Breadth-first search starts from every message at $H=0$. A path to overflow defeats this partition. Otherwise the reached vertices form a closed set. For each success the code also checks the literal integer tick on **every concrete row included in that set**.

## Why the SAT exclusions apply to arbitrary partitions

[partitions.py](partitions.py) uses $k$ colors. It first lists the high words accessible from zero if the state at the cut can be chosen freely on every tick. This superset includes every possible abstract path up to exit. For example there are 380 such high words at width 14 under the 29-bit ceiling. No real path needs to be guessed in advance.

1. Require at least one label $X(L,i)$ per low word. Set $A(0,i)$ for all colors, where $A(H,i)$ means that pair is allowed.
2. For every low word and possible first emission $e$ above the cut, require $X(L,i)\land X(L',j)\Rightarrow E(i,q,e,j)$.
3. For every high word and $q$, require $A(H,i)\land E(i,q,e,j)\Rightarrow A(H',j)$. If $H'$ exceeds the ceiling the consequent is false.
4. Add the consequences for actually reached rows. The optional `--strong` mode also excludes words known to leave the ceiling by literal iteration. The 11-bit tight exclusion uses it. A checked clique is pinned to different colors by renaming.

Every valid partition supplies a satisfying assignment by taking its labels, allowed pairs and actual edges. Conversely, if several colors are set on a low word, selecting any one can only remove edges. A SAT model therefore yields a partition and the concrete closure referee then checks it. Unused colors are harmless. UNSAT at $k$ excludes all smaller budgets too, and UNSAT at a larger ceiling excludes the same budget at a smaller ceiling.

For the adjacent-width test, the finest child label obtainable from a parent label $i$ and appended bit $b$ is $(i,b)$. Any other deterministic update is a function of that pair. Refinement preserves closure. Thus testing $i+kb$ loses no solution when the number of child messages is unrestricted. The encoder links the parent and child label variables accordingly.

Examples of individual searches follow. Solvers can return different valid upper tables. The saved tables make upper-bound replay independent of solver choices.

~~~sh
python3 -B experiments/rigidity1494/partitions.py 14 tight 7 --seconds 90
python3 -B experiments/rigidity1494/partitions.py 11 tight 11 --strong --solver z3
python3 -B experiments/rigidity1494/partitions.py 5 tight 5 --adjacent
python3 -B experiments/rigidity1494/partitions.py 5 uniform 3 --adjacent
~~~

At widths 1–6 the saved standalone tables came from checking the direct conflict coloring. At 7–14 they came from SAT. [widening.py](widening.py) compares linked summaries. It lifts incompatibility backward using the two common choices of the next higher bit, searches for a clique with a greedy coloring bound, and verifies each reported pair against the direct graph at an explicit larger or equal width. For upper bounds it refines the present label by both child labels and checks closure and deterministic update at every width. No claim of optimal proof memory follows from a lifted clique alone.

## Measuring every cut, widths 14 through 20

[Results and limits](../../notes/1494-all-cuts.md) · [Recorded runs](../../results/rigidity1494/coarsened/trials.csv) · [All cuts](../../results/rigidity1494/coarsened/cuts.csv)

The fast check needs only Python 3.10 or later. It covers both sets of saved graphs and replays a height witness for each width. The last command verifies the 18-bit certificate again for 17-bit starts, after removing two always-zero bits.

~~~sh
D=results/rigidity1494/coarsened
python3 -B experiments/rigidity1494/verify_coarsening.py --self-test --pilot "$D"/*.json
python3 -B experiments/rigidity1494/verify_coarsening.py --pilot --reuse-at 17 "$D"/n18.json
~~~

[verify_coarsening.py](verify_coarsening.py) decodes the raw base-six table in [SmallMachineSlow.lean](../../lean/SmallMachineSlow.lean). There is no dependency on the generator. Each file lists pairs of child IDs in increasing order of bit position, starting at node 0 in layer 0. After $c=2N+1$ bits, terminals 0 and 1 mean reject and accept. IDs are local to each layer. Distinct child pairs and reachability of each listed node are checked, so the reported widths count distinct residuals. The empty residual counts whenever it occurs.

* Counting paths with all high inputs fixed to zero checks that all $2^N$ starts are present. Repeating this count with different numbers of free bits finds the maximum admitted height.
* The verifier reads every possible input symbolically. Its state is the input node, the scanner state and the node reached on the output. The output reader is one bit behind because the tick drops the first emission. All prefixes at the same position with the same triple have identical remaining tests. At the end it runs the zero tail, checks that no extra one crosses the ceiling and checks acceptance of the completed output. The self-test compares all 256 languages of three-bit words against literal ticks, including overflows.
* The optional column comparison checks equality of partitions by testing a bijection between reachable scanner columns and decision nodes at successive cuts. A matching number of states by itself would be insufficient.

### Reproduce the search

Run from the repository root with a C++17 compiler. The driver builds in a temporary directory, checks every completed trial and writes the winning certificates and CSVs after the sweep. Use `--output` to leave the recorded files intact.

~~~sh
python3 -B experiments/rigidity1494/run_coarsening.py --seconds 1800 --output /tmp/1494-replay
c++ -std=c++17 -O3 experiments/rigidity1494/coarsen.cpp -o /tmp/coarsen1494
/tmp/coarsen1494 20 project single 442 /tmp/width20.json
/tmp/coarsen1494 20 subset /tmp/width20-subset.json
python3 -B experiments/rigidity1494/verify_coarsening.py --pilot /tmp/width20*.json
~~~

[check_profiles.cpp](check_profiles.cpp) with `--pilot` enumerates the exact orbits for each width. The generator independently closes the set of starts by iterating symbolic images. The driver requires agreement on cardinality and every cut before recording results. It aborts on timeout, overflow in a proposed forward closure, failed verification or resource error. The graph manager has a five-million-node allocation guard and discards scratch graphs between rounds. No skipped candidate counts as evidence of impossibility.

The main sweep uses two initial sets, two policies and three seeds (42, 442, 8442). The two widths within two states of saving another bit were retried with both starts, the `both` policy and seeds 0–15. These follow-ups are marked separately. Each trial stops at the first round without improvement or after 16 rounds. The primary score is the maximum layer width, with the sum of squared widths breaking ties. The first exact tie wins. Trial seeds determine ordering only.

* `exact` starts at the reachable set. `project` also considers merging **all** profiles at one cut, then deleting rows whose successors leave the envelope until closed. We try cuts 1 through $\lfloor N/2\rfloor+2$, including the widest original layer at every tested width, and keep the best start.
* `single` considers one-sided additions and deletions. `both` also allows them simultaneously with repair by forward closure or backward deletion. In the CSV, step names are `add`, `remove`, `close` or `trim` and the digit denotes the ordering rule. Modes 0, 1 and 2 process requests in shuffled order, largest required set first or least slack first. They prefer the compatible set with smallest symmetric difference from the requirement. Modes 3, 4 and 5 use the same orders and take the first compatible set. We prefer a compatible group already indexed by that requirement. At the first bit we only share identical requirements. The order is shuffled before stable sorting with a fixed Mersenne Twister seed for each mode and round.
* `subset` is a separate control. It considers the widest layers first and redirects profiles to existing supersets only when every incoming prefix permits the change. This cannot increase any layer. Its certificates have filenames starting with `subset-`.
* In `cuts.csv`, `projected` is the separate best projection, even when the winning search started from the exact set. The `final` column reports each width's own search. Transfer from a larger width is checked separately. The plot can be regenerated from that CSV with `python3 experiments/rigidity1494/plot_coarsening.py` and Matplotlib.

## Pair test at the six-bit cut

[Full classification, proof and replay instructions](../../notes/1494-six-bit-pairs.md) · [2,016 rows with witnesses](../../results/rigidity1494/six-bit-pairs.csv)

Run `python3 -B experiments/rigidity1494/pairs.py --explain 5 44` for one pair. The script rechecks all results before displaying the requested path. The optional C++ comparison checks both ceilings using a separate implementation.
