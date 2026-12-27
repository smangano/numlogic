# A chain of 114 extensions on 1494

[Free-bit theorem](1494-free-bit.md) · [Replay the chain](../experiments/rigidity1494/replay_lifts.py) · [Underlying Lean certificate](../lean/SmallMachine1494FreeWitness.lean)

**The chain is finite.** One path supplies 114 compatible lifts. Its first 69 lifts consist of 23 rounds with waits of 4, 4 and 10 ticks. The timing is regular even though the integers do not reproduce themselves. The final path cannot be lifted again, whatever the number of initial waits.

This is a diagnostic using the previously checked witness. Only the underlying witness and the one-level criterion are Lean-checked here. The following short deductions are for independent review.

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
* For **all 396** comparisons inside those 414 moves, the new high part divided by eight and rounded down differs from the high part 18 ticks earlier. Matching the schedule is a weaker condition than copying the trajectory.
* The final path has 590 distinct vertices. Its labels begin `123203113233`. The `31` at positions six and seven is one of the [three forbidden factors](../lean/SmallMachine1494Lift.lean). Adding waits on the left leaves it intact. Extending the chain would require changing an earlier choice.

## Two restrictions on a possible family

**An exact time translation fails.** Label step $i$ by $d_i=2a_i+b_i$, where $a_i$ is the parity of $y_i$ and $b_i$ the chosen branch. Projecting away one more bit gives a new label at $i$ determined by $d_i,d_{i+1}$. Indeed set $e=a_i\oplus b_i$ and $v=e\oplus a_{i+1}$. The new label is $2v+e(a_i\lor v)$ by the scanner table. Write $P$ for this map on labels.

Suppose a single nonzero infinite path with a zero past reproduces itself after a delay $D\ge1$ and a shift of $k\ge1$ bits. Then $P^k(d)_i=d_{i-D}$, with zeros before the path starts. Each projected branch is unique by [opposite successor parities](../lean/SmallMachine1494Free.lean). A block of $D+k$ consecutive labels therefore determines the immediately preceding label. Two equal blocks starting after the first nonzero symbol would imply equality arbitrarily far backwards, contradicting that first nonzero symbol. A finite alphabet forces such equal blocks. The argument allows varying paths with a shared schedule.

**A language containing only genuine paths is too restrictive.** Two rows that admit the same next $m$ labels agree on their lowest $m$ bits. Each scan preserves the position of a first differing bit and the division then moves it down one place. Equal parities at each step exclude a difference in those $m$ bits.

Suppose a finite automaton accepts only genuine labeled paths from zero. If an accepting run visits a state twice, the intervening block can be repeated arbitrarily often. The two actual rows at the ends of the block then have arbitrarily long common continuations of labels. They must be equal. Consequently an automaton of this kind accepting the 589-step example needs at least 590 states, even with nondeterminism. This is a bound for validating path labels, distinct from the cost of recognizing a safe set of integers.

Even a context-free language of genuine path labels has bounded endpoints. Choose a shortest word in the language for a given endpoint. If it is at least the pumping length, [Karhumäki, Corollary 3.11, PDF pp. 51–52](https://www.math.utu.fi/en/home/karhumak/pdf/automata05.pdf#page=51) gives words $u v^i w z^i s$ for every $i\ge0$, with the chosen word at $i=1$ and at least one pumped block nonempty. If $v$ is nonempty, arbitrary repetition forces it to return its starting row by the same common-continuation argument. The row entering $z^i$ is now independent of $i$, so the same argument works for $z$. Setting $i=0$ gives a shorter word for the same endpoint, a contradiction. Only finitely many shorter words exist.

## What remains open

A finite automaton could allow additional symbolic words that do not describe genuine paths from zero. It would need to contain one genuine base word and certify a valid lifting choice for every accepted word, including the shared bits and the new zero start. Lifting a genuine parent would then always give a genuine child. This avoids the hypothesis of the pumping argument.

For a proposed regular language, checking this symbolic inclusion is a finite problem by [closure under rational transductions, Corollary 2.27](https://www.math.utu.fi/en/home/karhumak/pdf/automata05.pdf#page=38). During the waiting phase an automaton with $m$ states needs to track only its state and the extra bit. A repeated pair there allows deletion of the intervening waits. Thus a successful regular certificate of this form would permit at most $2m-1$ waits per lift. This is a stronger requirement than unbounded growth.

[Salo and Törmä, Lemma 1](https://villesalo.com/article/OSaULSoFFoCA.pdf#page=4) give compatible preimages for cellular-automaton limit sets on unrestricted two-sided configurations. Their compactness argument alone does not retain our zero start at finite distance. The missing step is a family with an actual lift back into itself from a genuine base case.
