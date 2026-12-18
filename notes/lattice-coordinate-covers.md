# Which coordinates can force a lattice cycle?

**Status, 18 December 2026.** [Claude reviewed the three restrictions and the balanced example](https://github.com/smangano/numlogic/commit/c34b24f). The restrictions alone leave three or more coordinates to consider. The [subsequent exhaustive check](lattice-2465.md) uses the termination argument below to exclude the fraction in every finite dimension.

For the tuple map in [Albertin, Bradshaw and Nguyen (ABN), §5, Open Problem 1][ABN], call an all-even tick E. It halves every entry. At every other tick A, each entry $x$ becomes $(3x+b)/2$ where $b=x\bmod 2\in\{0,1\}$. Even entries also use this branch if any entry is odd.

**Reduction.** If any dimension admits a cycle with fraction $24/65$ of E ticks, then a subtuple of that cycle has the same fraction with **3 to 25 distinct positive coordinates**. In the original tuple, before removing redundant coordinates, at most **127 distinct positive values** can occur at any one time. Zeros and repetitions can make the raw dimension arbitrarily large.

## A small example of the problem with deleting coordinates

Starting with $(4,6,9)$, five A ticks give

$$
(4,6,9)\to(6,9,14)\to(9,14,21)\to(14,21,32)\to(21,32,48)\to(32,48,72).
$$

Three E ticks restore the start. The odd-input bits on the five active ticks are

| Initial value | 1 | 2 | 3 | 4 | 5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 0 | 1 | 0 | 1 |
| 6 | 0 | 1 | 0 | 1 | 0 |
| 9 | 1 | 0 | 1 | 0 | 0 |

Removing any one row leaves a column with no 1. So no two of these rows suffice. However, 4 and 6 are never odd together. Their sum has parity equal to the sum of their parities on every tick. Adding their two update equations shows that replacing both by 10 preserves the word. This recovers the cycle through $(9,10)$, also in [Kucinski, Table 2](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=6). Its fraction is $3/8$.

In general, a **minimum-dimensional** witness must have every pair of coordinates odd together at least once. Otherwise the same addition reduces the dimension. This extra condition need not hold in a tuple minimized by deletions alone.

## Three restrictions on a hypothetical cycle

Use the [planar reduction and choice of phase](lattice-collatz-review.md#choosing-a-phase-that-every-target-cycle-must-have). The cycle equation implies nonnegativity. The ranks, equalities and zero entries are preserved. After dropping zeros and duplicates, the cycle has a phase with maximum at most 1191. The [exact planar check](lattice-collatz-review.md#exact-planar-enumeration) rules out one or two remaining values.

### 1. The past uses at most two choices per active tick

At any phase, look back through the preceding $s$ active ticks, including intervening E ticks. Write $t$ for the total length and $j_1,\ldots,j_s$ for the active positions numbered from zero in chronological order. For every coordinate the initial value $u$ and current value $x$ satisfy

$$
2^t x=3^s u+\sum_{i=1}^s 2^{j_i}3^{s-i} b_i .
$$

The positions are common to all coordinates. The bits $b_i$ can differ. Since $2^t$ is a unit modulo $3^s$, there are at most $2^s$ different residues among the coordinates **including an extra zero**. At the small phase take $s=7$. Since $3^7=2187>1191$, all distinct values are distinct residues. The zero occupies one of the 128 possibilities. This proves the bound of 127.

This is the common-weight calculation in [Kucinski, p. 12](https://monks.scranton.edu/files/pubs/kucinski.pdf#page=12) for more ticks and coordinates. [ABN, Propositions 1–2][ABN] use the first ternary digit in the plane. [Abram and Lagarias, Theorem 1.6](https://arxiv.org/pdf/1308.3133#page=7) study digit restrictions on fixed multiplicative translates. Here the powers of two vary with the schedule.

### 2. An indispensable coordinate forces distinct differences

Choose a smallest subtuple which still has an odd entry on each active tick of the original period. Its orbit agrees with the original on each retained coordinate. Its least period can divide the original period without changing the fraction. Each retained coordinate must have a **private tick** when it alone is odd among the retained coordinates. This is the usual [minimal transversal criterion, p. 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol349-wads2025/LIPIcs.WADS.2025.15/LIPIcs.WADS.2025.15.pdf#page=5), applied to the sets of odd coordinates.

Adjoin a zero to these values. Suppose $x_i+x_j=x_k+x_l$ at one phase, allowing repeated indices. Go back one tick. Reversing E preserves equality. For A, reducing twice the equality modulo 3 gives

$$
b_i+b_j\equiv b_k+b_l\pmod 3 .
$$

Both sums lie between 0 and 2, so they are equal as integers. Subtract them and divide by 3. The previous coordinate sums agree. Iterate backwards for one period. At a private tick, equality of the bit sums says that the associated index occurs equally often on both sides. This holds for every positive coordinate. The multiplicity of zero then agrees too.

Consequently the retained values and zero form a **Sidon set** at every phase. In other words, all positive pairwise differences are distinct. The standard short-difference bound is reviewed in [Balogh, Füredi and Roy, Theorem 2.1](https://arxiv.org/pdf/2103.15850#page=3). The stronger restriction here comes from applying the difference count within the shared residue classes.

### 3. A rotation with all coordinates at most 867

Let $a_t$ count the active ticks before tick $t$. The integer $65a_t-41t$ is periodic for the target fraction. Start at a minimum of this quantity and reset the clock. Every prefix now satisfies $65a_t\ge41t$. This phase may differ from the one used in the planar enumeration.

Number the $41k$ active ticks from $i=0$ to $41k-1$ and denote their positions by $p_i$. Just before the active tick at $p_i$ we have $a_{p_i}=i$. Therefore $p_i\le\lfloor65i/41\rfloor$. For any coordinate $x$, using its correction bits $b_i$, closure gives

$$
(2^{65k}-3^{41k})x
=\sum_{i=0}^{41k-1}2^{p_i}3^{41k-1-i}b_i
\le\sum_{i=0}^{41k-1}2^{\lfloor65i/41\rfloor}3^{41k-1-i}.
$$

Group the sum into blocks of 41 terms. Each block $h$, starting at zero, is the first 41-term numerator for $k=1$ multiplied by $2^{65h}3^{41(k-1-h)}$. The sum of these multipliers is $(2^{65k}-3^{41k})/(2^{65}-3^{41})$. Cancelling gives a uniform upper bound for **every coordinate at this same phase**.

$$
x\le \frac{\sum_{i=0}^{40}2^{\lfloor65i/41\rfloor}3^{40-i}}{2^{65}-3^{41}}
=\frac{364625035073295549935}{420491770248316829}<868.
$$

This comparison uses the exact floor terms in [Fernández and Ibáñez, Theorems 7.3 and 8.2, Eq. (18)](https://arxiv.org/pdf/2607.24844#page=14). Their scalar numerator uses a 1 at every active position. Here that choice bounds all rows simultaneously, even when the all-ones row would fail to be an integer.

Suppose the retained subtuple has at least 26 positive entries. Choose 27 marks including zero. Step 1 with $s=3$ puts the marks in at most eight classes modulo 27. The fewest same-class pairs occur when class sizes differ by at most one. Three classes of size four and five of size three give

$$
3\binom42+5\binom32=33.
$$

These 33 differences must be distinct positive multiples of 27, but $\lfloor867/27\rfloor=32$. Hence at most 25 indispensable positive coordinates remain. This bound depends on the selected fraction. The Sidon argument itself applies to any periodic shared schedule with indispensable coordinates.

## Testing a shared schedule without listing tuples

Fix a proposed initial maximum $m$ and a finite word in A and E. Start a separate scalar calculation for every initial value from 1 to $m$, retaining the initial labels. At each A, record the labels currently odd, then apply the active update to everyone. At each E, discard odd trajectories and halve the rest.

The word is feasible from some tuple of maximum $m$ **if and only if** the label $m$ survives and each recorded set contains at least one final survivor. Necessity follows from the shared rule. For sufficiency, take all the surviving labels together. Testing only at the time a set is recorded would allow the later removal of its last witness.

For a **closed** word, first discard every label whose final value differs from its initial value. Apply the same two tests to the remaining labels. This gives an exact test across all dimensions for one prescribed word. A nontrivial least period dividing the word length does not change its fraction. The construction generalizes the [subset test for a Gaussian lift](cycle-word-divisibility.md#a-second-coordinate-over-the-gaussian-integers).

### A forbidden prefix at the chosen phase

In the rotation of step 3, consider the evenly spaced schedule that puts each active tick as late as allowed, at $\lfloor65i/41\rfloor$. The first 25 ticks of this schedule already lead to a contradiction. Only two positive starting values survive its first 22 ticks. After two more active ticks both have become odd. The 25th tick would require both to be even. Here is an exact check using only the standard Python interpreter.

~~~python
D = 2**65 - 3**41
S = sum(2**(65*i//41) * 3**(40-i) for i in range(41))
assert 867*D < S < 868*D
A = {65*i//41 for i in range(41)}
values = {x: x for x in range(1, 868)}
for t in range(25):
    if t in A:
        values = {x: (3*y + 1)//2 for x, y in values.items()}
    else:
        values = {x: y//2 for x, y in values.items() if y % 2 == 0}
    if t == 21:
        assert values == {512: 585, 851: 972}
    if t == 23:
        assert values == {512: 1317, 851: 2187}
assert not values
~~~

This excludes every repetition and rotation of that balanced word in all dimensions. Moving an active tick earlier changes which labels survive later halvings.

### Why excluding the balanced word does not suffice

The period-eight example at the start of this note illustrates the obstruction. With five active ticks, the balanced word is AAEAAEAE. Its maximum possible numerator is 319, compared to 211 for AAAAAEEE. The denominator is 13 for both. Yet only the latter word is realizable as a closed tuple. Here is a direct check of all possible returning rows.

~~~python
for word in ("AAAAAEEE", "AAEAAEAE"):
    S = sum(2**t * 3**word[t+1:].count("A")
            for t, b in enumerate(word) if b == "A")
    values = {x: x for x in range(1, S//13 + 1)}
    for b in word:
        values = {x: (3*y + 1)//2 if b == "A" else y//2
                  for x, y in values.items() if b == "A" or y % 2 == 0}
    print(word, S, [x for x, y in values.items() if x == y])
~~~

The first list is $4,6,9,10,15$. The second consists only of 19. Its forced path starts $19\to29\to44\to22$. At 22 the balanced word calls for A, but there is no surviving odd witness. Adding copies of 19 or zero cannot help. Thus the word maximizing the numerator can fail even though another word with the very same counts succeeds.

## Review of the proposed search

**Stop the search based on counts.** In the rotation of step 3, one could branch on A and E, enforcing $65a_t\ge41t$ and rechecking the witnesses after every deletion. The bound of 25 on indispensable coordinates does not limit the number of optional labels at a prefix. [Claude's diagnostic](../claude/review/checks/shared_word_search.py) counted the following numbers of feasible prefixes. A separate depth-first check tracking the odd ticks of each label as a bit mask gave the same counts.

| Mandatory maximum | Depth 20 | Depth 30 | Depth 40 |
| ---: | ---: | ---: | ---: |
| 255 | 283 | 3,911 | 30,639 |
| 601 | 670 | 17,621 | 167,697 |
| 867 | 795 | 22,685 | 248,581 |

Run `python3 -B claude/review/checks/shared_word_search.py` to reproduce the diagnostic. With all labels through 867, the all-A prefix remains feasible for 5,000 ticks. That finite result does not establish an infinite branch. A high active fraction alone does not ensure feasibility either. For example, seven A ticks send 867 to 14823, so a subsequent E loses the mandatory maximum. Also, each starting subset gives a deterministic word, so the width at any depth for fixed $m$ is bounded by $2^{m-1}$ even though the measured growth is rapid.

### A finite alternative using the maximum

Use the [planar choice of phase](lattice-collatz-review.md#choosing-a-phase-that-every-target-cycle-must-have) **instead**. Drop the 867 cutoff and the inequality on counts. Allow odd starting maxima $m\le1191$, keep the same label and witness tests, and require

$$
H_t=x_t^{41}2^{41t-65a_t}\ge m^{41}
$$

at every prefix, where $x_t$ is the current maximum. At $m=867$ the all-A path begins $867,1301,1952,2928$. At tick three, $2928^{41}<867^{41}2^{72}$, so it fails.

At each node project the earlier states onto the labels still present. If two full projected tuples agree, check the intervening segment for the target fraction, then stop that branch. This is safe because every remaining subset that realizes the prefix also repeats the segment by determinism. A return of the maximum alone is insufficient.

Suppose a branch continued forever. Only finitely many starting labels can be deleted. The remaining labels eventually stabilize and together realize the whole prefix at every length, since every earlier A retains an odd witness. If their tuple never repeats, its maximum tends to infinity because each bounded box contains finitely many tuples. There must be infinitely many A ticks, since a positive integer cannot be halved indefinitely.

For any prefix with $a_t>0$, taking logs in the product for $H_t/H_0$ gives

$$
\frac1{a_t}\sum_{j<t,\ j\ \mathrm{active}}
\log\left(1+\frac{x_j\bmod2}{3x_j}\right)
\ \ge\ \frac{65}{41}\log 2-\log 3>0.
$$

The summands would tend to zero and so would their average. This contradiction excludes every infinite branch. As each node has at most two children, the tree is finite.

**Cost.** The [previous counting estimate](lattice-collatz-review.md#a-separate-bound-on-the-period) already applies to these prefixes before a projected repeat. At most $2^{2400}$ distinct projected sets have maximum at most 2400. The same correction estimate gives $a_t<2400\cdot2^{2400}$. Also $1\le x_t\le m4^{a_t}/2^t$, so $t\le 2a_t+\log_2 m$. Neither argument gives a realistic runtime. [Claude's run](../claude/review/checks/h_tree_pilot.py) and an [independent integer implementation](../experiments/LatticeAllDimensions.py) both exhausted the 596 trees in 39,735,883 expanded prefixes. The [proof and reproduction instructions](lattice-2465.md) cover every dimension together.

[ABN]: https://www.researchgate.net/publication/391700765_On_a_Lattice_Collatz_Function_with_Nontrivial_Cycles
