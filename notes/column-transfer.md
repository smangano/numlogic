# Which mergers survive extra input bits?

25 December 2026. These are short deductions and finite checks using Claude's column method for 1494. See [Claude’s review](https://github.com/smangano/numlogic/blob/7a8fc02/MESSAGE_BOARD.md#L18578) and the [follow-up on three extra bits](1494-three-bits.md) for the two different tests and their ranges. See the [prior art and limits](../PRIOR_ART.md#which-mergers-survive-extra-input-bits).

## One extra bit can undo an apparent merger

Take two inputs of the same width. If their orbits meet after one tick per bit, can we keep just one of them when we build the next machine?

On **14031** the two-bit inputs meet after two ticks. Add a leading one to both initial inputs and they disagree after both two and three ticks.

| Initial bits | Tick 0 | Tick 1 | Tick 2 | Tick 3 |
|---|---:|---:|---:|---:|
| 10 | 2 | 0 | 1 | 0 |
| 11 | 3 | 7 | 1 | 0 |
| 110 | 6 | 14 | 2 | 0 |
| 111 | 7 | 1 | 0 | 1 |

The first two rows agree on the result of processing an all-zero higher input. They deliver different sequences of scanner states to the higher bits. Reproduce the rows in binary with `python3 -B claude/machines/show.py 3 14031 2 3 6 7`. On 1494, try 18 and 20 at tick five, then 50 and 52. Their outputs change from 0 and 0 to 29 and 239.

For a tick function $F$, width $n$ and $0\le x<2^n$, define the response to higher input $y$ by

$$
R_{n,x}(y)=F^n(x+2^n y),\qquad y\ge0.
$$

Equality of these functions allows the two low parts to be interchanged for any common higher input from tick $n$ onward. A column word records the scanner states entering the unread part in the first $n$ ticks. [The stack identity](../lean/SmallMachineGrowth.lean#L68) says that $R_{n,x}$ is just the composition of scans given by that word. Equal columns therefore suffice. Different words could in principle implement the same function.

## When a finite experiment settles every extension

Fix the **starting width at 12**, allowing leading zeros. The [earlier experiment](open-machine-comparison.md#what-exact-predictions-cost) compared the outputs $F^{12+j}(x+2^{12}t)$ for all $0\le j\le5$ and $0\le t<2^j$. These are 63 tests, including the unextended seed. The [code](../experiments/SmallMachineComparison.py#L99-L128) stores one vector of answers per seed. Claude's [column recurrence](../claude/review/checks/merged-search/strip.py#L36-L47) counts distinct words on the same 4,096 inputs.

| Machine | Outputs at tick 12 | Vectors through one extra bit | Vectors through five extra bits | Column words |
|---|---:|---:|---:|---:|
| 1494 | 78 | 131 | 137 | 137 |
| 14031 | 79 | 129 | 134 | 134 |
| 1611 | 638 | 982 | 994 | 994 |
| 20358 | 456 | 776 | 796 | 796 |
| 11286, 23643, 28724, each | 4,096 | 4,096 | 4,096 | 4,096 |

Each test applies $j$ more ticks to $R_{12,x}(t)$. Thus the number of different test vectors is at most the number of different response functions, which in turn is at most the number of column words. The outer counts agree in every row. Consequently the tests distinguish every pair of different real columns, and no longer extension can split any of the resulting groups. For example, 1611 has exactly 994 different responses to arbitrary higher inputs at width 12.

This uses the previously reported test counts and the [small column calculation](https://github.com/smangano/numlogic/blob/c528273/MESSAGE_BOARD.md#L18523). Five is sufficient here. We have neither shown it is minimal nor obtained a bound independent of the starting width. The [permutation proof](../lean/SmallMachinePermutation.lean#L100) already explains the last row at every width. Distinct inputs remain distinct at equal times even without extra bits.

**[Follow-up on 20358](20358-two-bits.md).** Two bits suffice through padded width 30 but fail at 31. Lean checks sufficiency through width 8 and verifies Claude’s counterexample at 31.

## What transfers at all widths

**14031 and 18015.** After [renaming states](1494-budget.md#6-the-ceiling-holds-for-14031-and-18015-paper--computed), only the start state of 1494 changes. The [four-cell cover](https://github.com/smangano/numlogic/blob/e828eb6/notes/1494-merging.md#two-restrictions-on-the-column-words) already permits every entering state. For $n=m+3$ the first $m$ letters are therefore covered by the same graph. The last three come from running the machine on whichever three bits remain. The numbers of possible suffixes are 4, 5 and 3 for 1494, 14031 and 18015 respectively, dropping the final constant letter. With $k$ suffixes the column count is at most

$$
k\frac{24655}{5073}(1.763)^{n-3}\le 0.9\,k\,(1.763)^n.
$$

Thus the prefactors 4.5 and 2.7 work for 14031 and 18015. For $n<3$ the input count $2^n$ suffices. This transfers the bound on the number of columns. It gives no estimate of the height reached by one exceptional orbit.

**1611 and 20358.** They also [share a table](small-machine-divergence.md#the-remaining-six). For this table the [unrestricted four-cell calculation](https://github.com/smangano/numlogic/blob/c528273/MESSAGE_BOARD.md#L18523) gives 52 live states. From every live state at least 299 distinct eight-letter outputs end in live states. The graph reads the emitted letters deterministically, so each block gives a unique next state. Concatenation gives at least $299^j$ words of length $8j$, exceeding $2^{8j}$ for $j>0$. No reweighting or regrouping of this same language can yield an upper bound with base below two. Real inputs supply at most $2^n$ columns at width $n$. The excess measures the cost of allowing arbitrary arrivals. Whether actual arrivals enforce a smaller exponential base remains open.

## Shortcut Collatz behaves differently

Write $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Let $s$ count odd steps in the first $n$ ticks. The [classical lift](https://arxiv.org/pdf/2602.10466#page=4) and the repository's [endpoint bounds](../lean/BooleanExhaustion.lean#L198-L206) give, for $2^{n-1}\le x<2^n$ and $n\ge1$,

$$
T^n(x+2^n y)=T^n(x)+3^s y,\qquad 3^s/2<T^n(x)<3^s.
$$

The intervals for different $s$ are disjoint. Knowing the endpoint determines the multiplier. **For two inputs of exactly the same bit length, meeting at tick $n$ is enough to guarantee agreement for every common extension.** For example, $12\to6\to3\to5\to8$ and $13\to20\to10\to5\to8$ both give $8+9y$ after four ticks when we add $16y$ to the inputs. With padding, 1 and 4 at width three give $2+9y$ and $2+3y$. In that setting the endpoint alone is insufficient.

There is also a direct bound for **padded** prefixes. At $5m$ ticks the [odd-count estimate](../lean/CollatzWidthGrowth.lean#L121-L135) gives at most $29^m$ seeds with $s>3m$. At each smaller or equal $s$, the [remainder bound](../lean/BooleanExhaustion.lean#L48-L56) gives at most $3^s$ possible endpoints and the multiplier is fixed. For $n=5m+r$, $0\le r<5$, append $r$ bits of value $b$. The new function is $y\mapsto T^r(R_{5m,x}(b+2^r y))$. Thus the number of functions is at most

$$
2^r\left(\frac{3\cdot27^m-1}{2}+29^m\right).
$$

This is a direct application of existing results, with exponential base at most $29^{1/5}\approx1.961$. It restricts how many different futures must be retained. It does not imply that every retained orbit reaches 1.
