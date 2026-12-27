# Finite proof memory on 1494

[Results and interpretation](../../notes/1494-rigidity-pilot.md) · [Pilot table](../../results/rigidity1494/bounds.csv) · [Original design](../../notes/rigidity-proposal.md)

Run from the repository root with Python 3.10 or later. Keep assertions enabled. No Python packages are required.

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
