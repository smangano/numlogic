# Machine 315 · cycles, escape speed and moving defects

21 December 2026 · [Lean classification](../lean/SmallMachine315Classification.lean) · [Reproduction](#reproduction-and-limits) · [Earlier comparison with 321](315-321-review.md)

**Update, 22 December 2026.** Every positive input reaches a two-cycle.
Lean verifies [entry](#why-every-positive-input-reaches-a-two-cycle),
the cycle classification, all return times,
[absorption at the high end](#absorption-at-the-high-end) and
[two obstructions to ranking proofs](#which-rankings-fail-on-these-converging-inputs).
The escape speed bounds and the motion before the block reaches the high
end remain written proofs with finite Python checks. [Claude’s independent review](https://github.com/smangano/numlogic/commit/6ba39e8)
covered the written classification and the necessary speed bounds.
The conditional escape bounds below describe an earlier stage of the
investigation. The new price proof rules out escape. No claim of priority.

| Question | Result of this pass |
|---|---|
| Which positive cycles are possible? | Exactly one two-cycle at every positive base-four length. |
| How slowly could a nonrepeating orbit grow? | Eventually at least one bit per three ticks on average. At most one per two. |
| How much of an escape would look periodic? | Every fixed low window eventually repeats. The settled suffix covers at least two-thirds of the bits in the limit inferior. |
| Can either proposed count force a drop within a bounded number of ticks? | No. There are arbitrarily long constant stretches even after an arbitrary fixed delay. |

## Why every positive input reaches a two-cycle

[Claude's search](https://github.com/smangano/numlogic/commit/0e23dfb)
found a five-state reader that charges 1, 2 or 3 per bit of the
canonical binary word, reading low bits first. Finishing in state 2
adds one. The [Lean proof](../lean/SmallMachine315Price.lean) verifies
the price $P$ on every input, including both discarded emissions in
a two-tick comparison.

$$\operatorname{width}(x)\le P(x),\qquad P(F^2(x))\le P(x).$$

For example, $4\to6\to9\to14\to9$ has prices $4,6,4,6,4$.
The even and odd subsequences each have a fixed upper bound on width.
Only finitely many integers fit, so the orbit repeats. Positive inputs
stay positive. Combining this with the cycle list gives
[entry into a listed pair](../lean/SmallMachineReturnCensus.lean).
That file also proves eventual repetition for 28706 by projecting away
one low bit.

The earlier obstructions require a strict decrease on single ticks for
two specific score formats. The successful price allows equality over
two ticks. The search supplied the reader and charges. The proof
checks the resulting inequalities independently of the search.

## The tick and the width

Let $F$ be the tick of [315](315-321-review.md#same-transitions-one-changed-emission)
on nonnegative integers. It reads low bits first, continues on zeros and
discards the first emission. For $u\ge0$ the [arithmetic row](small-machine-arithmetic.md#how-to-read-a-row)
is

$$
F(0)=0,\qquad F(4u)=2F(2u),\qquad
F(4u+d)=4F(u)+2(1-(u\bmod 2))+[d=2]\quad (1\le d\le3).
$$

As an integer sequence, $F$ is [OEIS A404024](https://oeis.org/A404024), submitted 22 December 2026 ([submitted text](oeis-315-draft.md)).

Here brackets are 1 for true and 0 for false. The first recursion at zero
uses the base case. The equations can also be read directly from the two
low bits. For 00 the first retained output is zero and the scan stays in
state 1, the same state reached by the low zero of $2u$. Each nonzero
digit returns the scanner to state 0 after two bits. It retains $[d=2]$
and then the full scan of $u$, whose first output is $1-(u\bmod 2)$.

Let $w$ denote binary length. At the highest input 1 of a positive
integer, there are only two possibilities.

* In state 1 or 2 that bit leads to state 0. The next padded zero emits
  1, then the padding is silent. After the initial drop the width is unchanged.
* In state 0 the highest 1 emits 0 and leads to state 2. The next two
  zeros emit 0 and 1. The width increases by one and the output begins
  with 100 in the usual high-first notation (10 for input 1).

For a word beginning with 100, reading the two zeros below the top 1
puts **any** incoming state in state 1. Thus growth cannot occur twice
in succession. The exceptional output 10 also has no immediate growth.
Consequently every positive orbit stays positive and

$$
w(x)\le w(F^t(x))\le w(x)+\lceil t/2\rceil.
$$

## A ten-bit certificate for every cycle

Track $r=x\bmod1024$. The first ten output bits use only eleven input
bits. The two possible next residues are therefore

$$
E(r)=\{F(r)\bmod1024,\ F(r+1024)\bmod1024\}.
$$

The graph allows inconsistent choices of the unseen bits across ticks.
It still contains every genuine orbit. Mark the **nonzero** multiples
of four among its vertices. The function below counts the maximum
number of marked visits in the first $i$ steps, counting the starting
vertex and excluding the endpoint.

$$
R_0(r)=0,\qquad R_{i+1}(r)=[r\ne0\ \land\ 4\mid r]
+\max_{s\in E(r)}R_i(s).
$$

The [checker](../experiments/SmallMachine315Evidence.py) constructs
$R=R_{22}$ and verifies on all 2,048 edges that

$$
0\le R(r)\le10,\qquad R(s)+[r\ne0\ \land\ 4\mid r]\le R(r).
$$

Summing shows that **at most ten visits** to marked residues are
possible over an entire orbit. Residue zero needs a separate argument.
For every positive even integer $x$, exactly one trailing binary zero
disappears at a tick. This follows from oddness of $F(4u+2)$ and the
recursion at $4u$. Therefore a positive multiple of 1024 must eventually
reach residue 512, which is marked. After the final marked visit even
residue zero is impossible. Every positive orbit eventually avoids
the low base-four digit 0 forever.

### Classifying the lifts

On a positive periodic orbit this avoidance holds from the start,
since every position recurs. Deleting the last base-four digit now
commutes with the tick by the recurrence. Thus the quotients form
another periodic orbit. Induct on the largest value in the cycle,
which strictly decreases under this projection.

* If the projected orbit is zero, the only positive cycle below four
  is $2\leftrightarrow3$. In particular 1 maps to 2.
* Otherwise the quotient alternates between the two shorter cycle
  words by induction. Its last digit alternates between 2 and an odd
  digit. When the quotient is odd, the removed digit must be 2 or
  the next full number would end in 0. That 2 becomes 1. Every even
  quotient has an odd predecessor on the projected cycle, so it must
  carry the removed digit 1. The next step restores 2.

There is exactly one periodic lift. Hence, together with the fixed
point 0, the entire cycle list is

$$
\left\lfloor\frac{3\cdot4^m}{5}\right\rfloor
\quad\longleftrightarrow\quad
\left\lfloor\frac{9\cdot4^m}{10}\right\rfloor,\quad m=1,2,\ldots.
$$

The two words of length $m$ are the prefixes of $212121\ldots$ and
$321212\ldots$ in base four. The first examples in decimal are
$2\leftrightarrow3$, $9\leftrightarrow14$, $38\leftrightarrow57$ and
$153\leftrightarrow230$. Compare [321](321-zero-runs.md), which has
$2^{m-1}$ cycles at length $m$. The argument for 315 up to this point
does not use the earlier bound on zero runs or any sample of orbits.

### What Lean checks

For every $x\ge0$ and **every** $p>0$, the theorem `return_iff` gives

$$
F^p(x)=x\quad\Longleftrightarrow\quad
x=0\ \lor\ \left(2\mid p\ \land\ \exists m\ge1,\;
x\in\left\{\left\lfloor\frac{3\cdot4^m}{5}\right\rfloor,
\left\lfloor\frac{9\cdot4^m}{10}\right\rfloor\right\}\right).
$$

For example, 9 returns after every positive even number of ticks.
The seed 1 enters the cycle $2\leftrightarrow3$ but never returns to 1.
The theorem answers the return question for the starting point.
The price bound supplies the separate proof of eventual entry.

1. [Arithmetic](../lean/SmallMachine315Arithmetic.lean) derives the
   equations from the six scanner rows and proves uniqueness.
2. [Rank](../lean/SmallMachine315Rank.lean) stores the 1,024 ranks as
   hexadecimal digits. The kernel checks the inequalities directly
   on all 2,048 eleven-bit inputs. A congruence proof extends them to
   all widths. Python supplies no assumptions.
3. [Projection](../lean/SmallMachine315Projection.lean) proves the
   ten-visit bound and handles residue zero by halving. An orbit that
   stayed even could never be 2 modulo 4. Halving every term would
   then give another entirely even orbit. Induction on the starting
   integer leaves only zero. This rules out any multiple of four
   after the last charge on a positive orbit.
4. [Digits](../lean/SmallMachine315Digits.lean) proves the floor formulas
   have the required lengths, opposite parities and digit extensions.
5. [Classification](../lean/SmallMachine315Classification.lean) proves
   that the two values swap and that no other periodic point has the
   same length. It gives the return test for the scanner and for any
   sequence satisfying the arithmetic recurrence.

## What an escape would have to do

Suppose a trajectory never repeats. It eventually leaves every finite
set. By the [zero-run bound](315-321-review.md#which-triples-can-actually-occur)
choose a starting time $t_0$ after which every word has longest zero run
at most eight. Write $x_t=F^{t_0+t}(x)$.

We track a working number $u=\lfloor x_t/4^p\rfloor$ after $p$ digit
deletions. Initially $p=t=0$. We maintain the stronger fact that for
all $s\ge0$,

$$
F^s(u)=\left\lfloor x_{t+s}/4^p\right\rfloor.
$$

Thus $u$ and all its successors also have zero runs at most eight.
They cannot repeat, since finitely many quotient values with a fixed
number of omitted digits would bound the original tail. In particular
$u\ge16$ at every stage. The checker verifies $F^8(a)=F^6(a)$ for
all $0\le a<16$.

### Two kinds of edges

Use the 12 low bits of $u$. Keep the 4,076 words with no nine consecutive
zeros. Include all tick edges obtained by choosing the next bit, provided
the resulting 13 input bits and 12 output bits have no nine zeros.
This never loses a real edge. Even a word as short as five bits has at
most eight artificial high zeros in 13 places, separated from its own
zeros by its leading 1.

Mark every vertex with a path of zero or more tick edges to a multiple
of four. There are 2,583 such vertices. The other 1,493 are safe to
project. They are closed under tick edges and exclude multiples of four.
The procedure is now deterministic on actual integers.

1. At a marked vertex take one tick, so $t$ increases by 1.
2. At a safe vertex divide the working integer by four and increase $p$
   by 1 without advancing time. Its last digit stays nonzero along the
   entire future, so the recurrence preserves the displayed identity.
   In the graph allow every legal new 12-bit word obtained by supplying
   two arbitrary high bits after this deletion.

Assign cost $+1$ to a tick and $-6$ to a deletion. The checker starts
all prices at zero and repeats 20 times the operation of raising each
price to at least the maximum of edge cost plus the previous destination
price. It then separately checks the resulting numbers on every allowed
edge, including all possible high bits on a deletion. They satisfy

$$
0\le P(r)\le11,\qquad P(r)\ge c(r,s)+P(s).
$$

Summing gives $t-6p\le11$. There cannot be infinitely many deletions
between two ticks because each shortens a finite integer. Thus at every
time $t$ the original word has at least $2p+5$ bits, so

$$
w(x_t)\ge 5+(t-11)/3,\qquad
\frac13\le\liminf_{t\to\infty}\frac{w(x_t)}{t}
\le\limsup_{t\to\infty}\frac{w(x_t)}{t}\le\frac12.
$$

These are necessary rates. No escaping input has been found.

### A growing part of the word would look periodic

Each deleted digit stays nonzero for all future ticks in its position.
Its parity alternates, since 2 produces an odd digit and an odd digit
must produce 2 to avoid 0. Two adjacent deleted digits cannot both
be odd, since the lower one would become zero. They cannot both be
even either, since then both would become odd. After one more tick,
each of the bottom $p-1$ digits is 1 or 2, because a 2 with an odd
digit above it becomes 1. These digits alternate across the word and
swap on every tick thereafter. Every fixed low window would eventually
follow a two-cycle even on an escaping orbit.

There is a quantitative version. Let $b_t$ be the number of low bits
that already follow this alternating pattern forever, counting only
complete base-four digits present at time $t$. Use the $p$ deletions
certified by time $t-1$. At time $t\ge1$,

$$
b_t\ge 2(p-1)\ge (t-12)/3-2=t/3-6,\qquad
\liminf_{t\to\infty}\frac{b_t}{w(x_t)}\ge\frac23.
$$

The ratio follows from $w(x_t)\le w(x_0)+\lceil t/2\rceil$.
The bottom $p-1$ digits agree with one of the two cycle words at
the current base-four length, since both alternating phases occur
below their leading digit. The choice of word may change as the length
grows. The alternation at any already settled position persists.

The missing step is to control the width above those settled digits.
The lower bound on their advance is still smaller than the upper bound
on total growth. Local periodicity alone cannot close this gap.

### Why separate speed estimates stalled

Claude's [scanner replay](https://github.com/smangano/numlogic/blob/6ba39e8/claude/review/checks/speeds_315.py)
gives cycles attaining each extreme in the finite graphs. In the
12-bit low graph restricted to factors of the sixth image, the following
cycle has twelve ticks and two deletions. Read each word in binary,
take a deletion at a slash and a tick elsewhere, and return from the
last word to the first.

~~~text
111101100010  100000010011  010000011010  011000100111
000100111000  000110100100  001001110110/ 100010011101
110011100000  001010010000  101111011000  111000000100
100100000110/ 101001000001
~~~

The 14- and 16-bit variants also allow twelve ticks per two deletions.
At the high end, the 10-bit graph allows 1101001110 → 1001110100 →
1101001110 with incoming scanner state 0 both times. Only the first
tick grows. All even top window widths tested from 6 through 16 attain
one bit per two ticks.

The low graph can supply fresh high bits at each step. The high graph
can choose a fresh incoming state. A single integer constrains both
choices. These examples settle the limits of the tested graphs. The
later price bound rules out sustained growth on a genuine trajectory.

## A moving block prevents strict decrease of D and H

Write $A_N,B_N$ for the two length-$N$ cycle words, shown high digit
first. Recall [the proposed scores](315-321-review.md#counting-departures-from-the-two-cycle-patterns).
For a positive word, $D$ counts adjacent pairs outside $\{21,12,32\}$
and adds one if the leading digit is outside $\{2,3\}$. The score $H$
is the smaller Hamming distance to $A_N$ and $B_N$. Set both to zero
at zero. Let $Z$ be the longest binary zero run.

**Claim.** For any delay $j\ge0$, horizon $K\ge1$ and integer $m\ge1$,
there is a $y\in F^j(\mathbb N)$ such that for every $0\le k\le K$,

$$
D(F^k(y))=H(F^k(y))=4m,\qquad
w(F^k(y))=w(y),\qquad 2=Z(y)\le Z(F^k(y))\le4.
$$

In particular even an input-dependent choice of $1\le k\le K$ cannot
force either score to drop above a fixed floor. Any score nondecreasing
in these four quantities also fails to drop here. That alone does not
rule out such a score with a floor if it stays bounded on this family.

### Four frames in base four

The spaces isolate the changing block. The surrounding digits follow
the ordinary cycle. After three ticks the block has moved one digit
toward the high end.

| Tick | High digits | Block | Low digits | $D$ | $H$ | $Z$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2121212 | 012012 | 1212 | 4 | 4 | 4 |
| 1 | 3212121 | 021021 | 2121 | 4 | 4 | 2 |
| 2 | 212121 | 123123 | 21212 | 4 | 4 | 2 |
| 3 | 321212 | 012012 | 12121 | 4 | 4 | 4 |

### Why the block moves

Choose an odd $L\ge5$ and $r\ge4$. Take $N=L+6m+r$ and
$i_t=L-\lfloor(t+1)/3\rfloor$. Start with $A_N$ on even ticks and
$B_N$ on odd ticks. After its first $i_t$ digits replace the next
$6m$ digits by $2m$ copies of 012, 021 or 123 according as $t$ is
0, 1 or 2 modulo three. Call the resulting number $X_t$.

We show $F(X_t)=X_{t+1}$ whenever $i_{t+1}\ge3$. The unchanged low
suffix returns the scanner to state 0 on each digit. Take the inserted
block together with the two digits immediately above it. By the parity
of $i_t$ and the background phase these two digits are respectively
12, 21 and 21. Write $h=2m$. The middle column gives the raw emissions
before discarding anything. The last column shifts these emissions
right one bit, provisionally filling the top bit with zero.

| Input | Raw emissions | Shifted |
|---|---|---|
| $12(012)^h$ | $02(102)^{h-1}103$ | $01(021)^h$ |
| $21(021)^h$ | $23(123)^{h-1}130$ | $1(123)^h2$ |
| $21(123)^h$ | $30(030)^h$ | $12(012)^h$ |
| $12(12)^{3m}$ | $03(03)^{3m}$ | $01(21)^{3m}$ |
| $21(21)^{3m}$ | $30(30)^{3m}$ | $12(12)^{3m}$ |

The last two rows are the unmodified backgrounds. To verify the first
row, read 012 from the right end of the word. The first triple sends
state 0 to 1 and emits 103. Every further triple keeps state 1 and
emits 102. The 12 then returns to 0 and emits 02. For 021 the first
and subsequent outputs are 130 and 123 with the same states, and 21
returns to 0 with 23. Each 123 takes 0 to 0 with output 030. From
state 0 the pairs 12 and 21 return to 0 with outputs 03 and 30.
The checker verifies these nine short rows directly.

Each modified row has the same final state and the same lowest emitted
bit as its background. Thus the higher scan, the bit supplied at the
top and the bit passed down to the suffix all agree with the background.
Reading the shifted columns gives exactly the new block. Only the second
row moves it left, as required by $i_t$.

### Why the counts are constant

Each triple has one forbidden internal pair and one forbidden pair
entering it. The first entering pair is 20, 10 or 11. Subsequent ones
are 20, 10 or 31. The exit pair is 21, 12 or 32 and costs nothing.
Thus $D=2h=4m$. Each six consecutive block digits comprising two
triples match either alternating background in exactly two positions.
The original background matches everywhere else, so $H=4m$. Writing
0, 1, 2 and 3 as 00, 01, 10 and 11 gives longest runs 4, 2 and 2 in
the three phases. Both possible leading digits have two bits.

Choose $T\ge j$ with $T\equiv1\bmod3$ and $L$ large enough that
$i_{T+K}\ge3$. Then $y=X_T=F^j(X_{T-j})$ proves the claim.
The construction uses longer words for longer horizons. It gives no
single infinite trajectory with a moving block.

## Absorption at the high end

[Claude’s scanner examples](../claude/review/checks/speeds_315.py)
suggested the [original absorption argument](https://github.com/smangano/numlogic/blob/d626826/notes/315-independent.md#absorption-at-the-high-end).
Lean now verifies it for every block count and suffix length.

Read base-four digits from left to right, most significant first. Let
$S_r$ be the first $r$ digits of $1212\ldots$ and let $Z(h,r)$ denote
the concatenation $212(012)^h S_r$. For $h\ge1$ and $r\ge0$,

$$
F^{12}(Z(h,r)) = Z(h-1,r+4).
$$

In each round, one triple disappears and four alternating digits take
its place. The width grows by one bit at tick 8 and again at tick 10.
The first periodic point occurs at tick **$12h-2$**, independently of $r$.

For example, start with $Z(2,0)=156038$. The last two rows below show
the same word because the orbit has already entered a two-cycle.

| Tick | Base four | Binary width |
|---:|---|---:|
| 0 | 212012012 | 18 |
| 12 | 2120121212 | 20 |
| 22 | 21212121212 | 22 |
| 24 | 21212121212 | 22 |

[Words](../lean/SmallMachine315Words.lean) defines the family.
[Frames](../lean/SmallMachine315Frames.lean) describes each intermediate
word by a high part, a repeated three-digit block and a low part. Each
copy returns the scanner to the same state. Consequently both the image
and the proposed next word satisfy the recurrence
$f(n+1)+64f(0)=64f(n)+f(1)$ in the number of copies. Lean checks the
loop conditions and both initial values at all twelve transitions, then
uses induction for arbitrary $n$.

[Absorption](../lean/SmallMachine315Absorption.lean) extends the frames to
all alternating suffixes and proves the width formula. In the last round,
frames 10 and 12 agree while 9 and 11 differ. Every periodic point returns
after two ticks, so frame 10 is exactly the first periodic point of that
round. Repetition at any earlier time would force frame 9 to be periodic too.

## Which rankings fail on these converging inputs?

Allow a score to stop decreasing once the orbit is within $k$ ticks of
a cycle. Outside this region require a strict decrease on each tick.
The allowance $k$ is arbitrary but fixed. The
[obstruction theorems](../lean/SmallMachine315Obstruction.lean)
exhibit a positive orbit that reaches a cycle for each of the following
tests.

- **Counts.** Starting at $Z(h,0)$ requires $12h-2-k$ drops when this
  number is positive, but the word has only $6h+6$ bits. A nonnegative
  integer score bounded by width therefore fails for large $h$.
- **Binary masks.** A fixed finite memory reads bits from the low end.
  Each mark can use that memory and the entire unconsumed word. The marks
  retain their original binary place values. For every memory and $k$,
  a single starting point defeats **every** choice of marking function.
  The tick where descent fails can depend on the function.

To see why, write $Z(h,4r)=21(201)^{h-1}2012(1212)^r$.
The [memory proof](../lean/SmallMachine315Memory.lean) finds repetitions
of the state under each of the two blocks, reading from the right.
Take a positive common multiple $j$ of their periods. After $12j$ ticks
there are $j$ fewer copies of 201 and $j$ more copies of 1212. The
[cut identities](../lean/SmallMachine315Cuts.lean) let us compare the
same high word, entered in the same state, at offsets $d$ and $d+2j$.
The offsets are fixed before choosing $h$.

If any mark on this high word is set, the mask has increased. Otherwise
the initial mask is below $2^d$. Choosing $h$ large enough forces at least
$2^d$ strict decreases before the allowance starts. Both possibilities
contradict the proposed rule.

This excludes these two score formats. It allows other comparisons,
including the successful two-tick price.

### Earlier weighted-window test

A score that dominates width and never increases at a fixed gap would
still suffice for boundedness, since it bounds the widths separately
in each time class modulo the gap. [Claude’s follow-up](https://github.com/smangano/numlogic/commit/7533c1a)
tested sums of weights on 10-, 11- and 12-bit windows at a six-tick
gap on the second image with zero runs at most eight. The all-zero
window costs zero and every other weight lies between 1 and 10,000.
The graph covers all eligible inputs. The solver reported infeasibility
in floating point. No exact certificate of infeasibility was supplied.

## Reproduction and limits

Run `python3 -B experiments/SmallMachine40554Audit.py` for the price,
entry theorem and transfer to 28706.

For the classification, absorption and ranking proofs, use Lean 4.29.0 with its bundled standard
library and Python 3. Run the [audit](../experiments/SmallMachine315Audit.py)
from the repository root.

~~~sh
python3 -B experiments/SmallMachine315Audit.py
~~~

It rebuilds all thirteen source modules in a temporary directory, replays
each with `leanchecker` and checks the public theorems against the
standard axiom list of `propext`, `Classical.choice` and `Quot.sound`.

Run the following from the repository root with Python 3.9 or later.

~~~sh
python3 -B experiments/SmallMachine315Evidence.py
python3 -B claude/review/checks/zero_run_315.py
~~~

The first command compares the arithmetic recurrence with the repository
scanner on all 8,192 inputs of at most 13 bits, including zero. It checks
the two finite certificates, the nine raw rows and three example
trajectories. The second replays the earlier zero-run calculation used
only in the escape argument. See the [prior-art index](../PRIOR_ART.md)
for the finite graph methods and the comparison with cellular automata.

For the independent checks use revision [6ba39e8](https://github.com/smangano/numlogic/commit/6ba39e8)
on main. The speed script requires NumPy.

~~~sh
python3 -B claude/review/checks/cycles_315.py
python3 -B claude/review/checks/speeds_315.py 16
~~~
