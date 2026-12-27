# A chain of 114 extensions on 1494

[Free-bit theorem](1494-free-bit.md) · [Replay the chain](../experiments/rigidity1494/replay_lifts.py) · [Underlying Lean certificate](../lean/SmallMachine1494FreeWitness.lean)

**The chain is finite.** One path supplies 114 compatible lifts. Its first 69 lifts consist of 23 rounds with waits of 4, 4 and 10 ticks. The timing is regular even though the integers do not reproduce themselves. The final path cannot be lifted again, whatever the number of initial waits.

**Follow-up.** The [symbolic certificate search](1494-symbolic-search.md) excludes all complete deterministic recognizers through eight states by SAT. Lean independently [excludes the first ten sizes](1494-symbolic-depth.md#general-spacing-and-the-eleven-state-lower-bound) and verifies the conditional escape theorem.

The chain below is a diagnostic using the previously checked witness. The [deterministic pumping argument](1494-symbolic-depth.md#why-a-reader-of-genuine-paths-must-grow) is now checked in Lean. The nondeterministic and context-free versions remain hand proofs. [Claude’s independent review](https://github.com/smangano/numlogic/blob/ffb73f1/MESSAGE_BOARD.md#L21041) supports the deductions below.

## What counts as an extension?

The controlled machine permits a new choice of its lowest bit before each tick. Remove that bit and write $y$ for what remains. The two possible successors of $y$ are $g_0(y)$ and $g_1(y)$, the scans from A and B respectively, divided by two and rounded down. The original seed 2 has high part 1. Since $1\to0$ and $0\to1$ are both available, we can work from 0.

Take a finite high-part path starting at zero and ending at $z>0$. Insert $d$ initial waits $0\to0$. Replace each vertex $y$ of this padded path with $2y+a$ for a bit $a$ that may differ by vertex. The resulting path must start at zero and obey the same two choices at every step. Its endpoint is at least $2z$.

Here are the first three paths in the chain, with waits counted relative to the preceding path.

| Added waits | High-part path | Endpoint |
|---:|---|---:|
| — | 0, 1 | 1 |
| 4 | 0, 1, 0, 0, 1, 3 | 3 |
| 4 | 0, 1, 0, 0, 1, 3, 0, 1, 3, 7 | 7 |

Divide every entry of the last line by two, rounding down. You get four extra zeros followed by the preceding line. The next lift takes ten extra ticks and ends at 14.

**A sufficient family** contains a genuine base path from zero to a positive endpoint and supplies at least one such lift in the family for each member. Repeating the construction gives arbitrarily high reachable values. The [infinite-path theorem](../lean/SmallMachine1494FreeRay.lean) then gives a single escaping control sequence. This sufficiency argument specializes [Endrullis and Zantema, Definition 1 and Theorem 2](https://arxiv.org/pdf/1505.00478#page=3) to the lift relation. That theorem supplies no family for this scanner.

## Where the numbers come from

Prepend $0\to1$ to the 588-tick high-part trace. Its endpoint is the first 115-bit high part. For $j=114,113,\ldots,0$, divide the full trace by $2^j$, rounding down, and remove only the initial waits at zero. [Projection](../lean/SmallMachine1494Free.lean) preserves legality. Removing one fewer bit gives a child, and the difference in path lengths is its wait count. Equivalently, each wait is the time between two successive width records, read in reverse order.

Run from the repository root with Python 3.10 or later.

~~~sh
python3 -B experiments/rigidity1494/replay_lifts.py
python3 -B experiments/rigidity1494/replay_lifts.py --all
~~~

The second command prints all 115 paths as step labels. The script checks each edge from the base-six table, every parent-child match and the following observations.

* The first 71 waits follow the repeating pattern $4,4,10$. Wait 72 is 4 where the pattern predicts 10.
* In forward time the last 414 moves are exactly 23 copies of the [previously studied pattern Q](1494-speed.md), namely `SGG SGG SGGG SGGG SGGG`. A G gains one bit and an S loses two. The 18 moves gain three bits.
* At each of those 414 recorded rows, both controls give the same next width. Changing the control can still change the row and hence later widths. From this particular endpoint, [Claude’s exhaustive continuation check](../claude/review/checks/rigidity/steer/q_continue.py) finds 357 distinct rows still following Q after another 18 ticks and none after 20. This rules out continuing Q from that endpoint alone.
* For **all 396** comparisons inside those 414 moves, the new high part divided by eight and rounded down differs from the high part 18 ticks earlier. Matching the schedule is a weaker condition than copying the trajectory.
* The final path has 590 distinct vertices. Its labels begin `123203113233`. The `31` at positions six and seven is one of the [three forbidden factors](../lean/SmallMachine1494Lift.lean). Adding waits on the left leaves it intact. Extending the chain would require changing an earlier choice.

## Two restrictions on a possible family

**An exact time translation fails.** Label step $i$ by $d_i=2a_i+b_i$, where $a_i$ is the parity of $y_i$ and $b_i$ the chosen branch. Projecting away one more bit gives a new label at $i$ determined by $d_i,d_{i+1}$. Indeed set $e=a_i\oplus b_i$ and $v=e\oplus a_{i+1}$. The new label is $2v+e(a_i\lor v)$ by the scanner table. Write $P$ for this map on labels.

Suppose a single nonzero infinite path with a zero past reproduces itself after a delay $D\ge1$ and a shift of $k\ge1$ bits. Then $P^k(d)_i=d_{i-D}$, with zeros before the path starts. Each projected branch is unique by [opposite successor parities](../lean/SmallMachine1494Free.lean). A block of $D+k$ consecutive labels therefore determines the immediately preceding label. Two equal blocks starting after the first nonzero symbol would imply equality arbitrarily far backwards, contradicting that first nonzero symbol. A finite alphabet forces such equal blocks. The argument allows varying paths with a shared schedule.

**A language containing only genuine paths is too restrictive.** Two rows that admit the same next $m$ labels agree on their lowest $m$ bits. Each scan preserves the position of a first differing bit and the division then moves it down one place. Equal parities at each step exclude a difference in those $m$ bits.

Suppose a finite automaton accepts only genuine labeled paths from zero. If an accepting run visits a state twice, the intervening block can be repeated arbitrarily often. The two actual rows at the ends of the block then have arbitrarily long common continuations of labels. They must be equal. Consequently an automaton of this kind accepting the 589-step example needs at least 590 states, even with nondeterminism. This is a bound for validating path labels, distinct from the cost of recognizing a safe set of integers.

Even a context-free language of genuine path labels has bounded endpoints. Choose a shortest word in the language for a given endpoint. If it is at least the pumping length, [Karhumäki, Corollary 3.11, PDF pp. 51–52](https://www.math.utu.fi/en/home/karhumak/pdf/automata05.pdf#page=51) gives words $u v^i w z^i s$ for every $i\ge0$, with the chosen word at $i=1$ and at least one pumped block nonempty. If $v$ is nonempty, arbitrary repetition forces it to return its starting row by the same common-continuation argument. The row entering $z^i$ is now independent of $i$, so the same argument works for $z$. Setting $i=0$ gives a shorter word for the same endpoint, a contradiction. Only finitely many shorter words exist.

## What a symbolic certificate would have to prove

A finite automaton could allow additional symbolic words that do not describe genuine paths from zero. It would need to contain one genuine base word and certify a valid lifting choice for every accepted word, including the shared bits and the new zero start. Lifting a genuine parent would then always give a genuine child. This avoids the hypothesis of the pumping argument.

For a concrete test, take a language $L$ of nonempty words containing the one-letter word $1$ for $0\to1$. For a child word $v$ of length $T$, let $P_r(v)$ use the extra bit $a_T=r$ at the last step. The first bit $a_0$ is the parity encoded by the first letter of $v$. Require

$$
\forall w\in L\quad \exists v\in L,\ d\ge 0,\ r\in\{0,1\}
\quad a_0(v)=0\quad\text{and}\quad P_r(v)=0^d w.
$$

The waits go on the **projected** side. For example, the child $0\to1\to3$ has labels `12` and terminal bit 1. Projecting gives $0\to0\to1$ with labels `01`, a wait followed by the base word. Simply prepending zeros to the child's labels before applying a length-preserving projection would miss this example. For a genuine padded parent with vertices $y_i$, the labels and shared bits give legal child edges between $2y_i+a_i$ and $2y_{i+1}+a_{i+1}$ by the one-bit table. The initial condition makes the child start at zero.

For a proposed regular language, checking this symbolic inclusion is a finite problem by [closure under rational transductions, Corollary 2.27](https://www.math.utu.fi/en/home/karhumak/pdf/automata05.pdf#page=38). During the waiting phase an automaton with $m$ states needs to track only its state and the extra bit. A repeated pair there allows deletion of the intervening waits. Thus a successful regular certificate of this form would permit at most $2m-1$ waits per lift. For a complete deterministic reader one state must be dead. The [record argument](1494-symbolic-depth.md#from-a-regular-certificate-to-a-gap-bound) bounds the gaps between first width records by $2(m-1)-1$ along suitable paths. Whether unbounded growth implies a regular certificate remains open.

[Salo and Törmä, Lemma 1](https://villesalo.com/article/OSaULSoFFoCA.pdf#page=4) give compatible preimages for cellular-automaton limit sets on unrestricted two-sided configurations. Their compactness argument alone does not retain our zero start at finite distance. The missing step is a family with an actual lift back into itself from a genuine base case.

The forward control tree has at most two children at each node. The tree of padded lifts can have infinitely many choices of waiting time. Arbitrarily deep finite lifts alone do not justify applying König’s lemma to that second tree.

## What a two-state reader can block

[Claude’s test](../claude/review/checks/rigidity/steer/steer2.py) asks whether a partition of the low words can follow every formal sequence of requested controls and high parities. Passing implies that it can copy every actual high path when all low starts are available. Failing the test may just mean a missing sequence is unrealizable.

Here is a failure on a genuine path at **every positive cut**. Retain one bit of information about the low word, whether the scanner enters the high part in B. A permitted exchange must preserve that answer. The high path $0\to1\to0\to1$ uses B three times. On the middle step only B or C can send 1 to 0, and each emits 0 at the cut. After the shift this is the top bit of the new low word. Reading 0 never enters B. Even after an exchange, the reader therefore cannot use B for the last step, the only way to send 0 to 1.

Blocking one path does not give a ceiling. At cut ten the [cost calculation](../claude/review/checks/rigidity/budget/rate.py) supplies one partition for each state count. Those selected through 14 states pass the copying test. Other partitions of the same size can behave differently. Even assuming unbounded controlled growth, these data give no general 15-state lower bound.
