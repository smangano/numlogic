# What a width tells us about the next width for 14247

At width 16 there are **65 outputs**. A sample of **69 seeds** preserves
all 65 and produces all 76 outputs at width 17 under the two extensions.
No smaller sample can do both. Choosing those seeds used information about
their extensions. This is a way to compress an observed transition, not a
rule for discovering the next one for free.

Let $F$ be [one tick](run-readings.md#14247-as-a-list-of-gaps). Use all
padded inputs $0\le x<2^n$, including zero, and run exactly $n$ ticks.
Write $O_n=\{F^n(x):0\le x<2^n\}$. The [deadline](14247-deadline.md)
depends on how long the members of this set take to reach either known
cycle. The question here is what predicts the next set.

## A compact, exact dictionary

There are 242 output occurrences across the five sets, 79 different values
and 25 values common to all five. Each row below gives a five-bit membership
mask in order **12, 13, 14, 15, 16**. Take the union of the rows whose bit
is 1 in the desired column.

Read the binary output low bit first, with no high zero padding. The digits
in each code give lengths of runs of ones **separated by one zero**.
A zero length is allowed, and `e` denotes the empty word for 0. Thus `13`
means `10111`, the integer 29. The code `003` means `00111`, the integer 28.
Its mask `10011` says it disappears for two widths and returns. The sets
are not nested. These run lengths encode the same words as the
[zero gaps](run-readings.md#14247-as-a-list-of-gaps) with the two symbols'
roles exchanged and the initial run included.

<!-- runs -->
```text
11111 e 1 2 11 3 011 21 03 4 13 04 5 013 23 004 14 113 43 241 17 01113 1313 0404 01313 11313
00001 00011 2011 20011 00013 133 11013 0043 0433 1311011 24013
00111 1013 213 114 16 011011 143 244 443
00010 014 141 1004 07 0304 11411 47
01111 0011 33 043 011013 1144 0443
00011 111 0111 01103 313 44 131103
10011 003 10011 104 01343
00100 1011 1103 011141
10111 0013 24
01001 211
01101 0003
01100 103
00110 06
01000 11011
01010 0133
01011 144
00101 1411
```

## Why the repeat counts matter

[Claude's proposed cutoff](https://github.com/smangano/numlogic/blob/03e5158/MESSAGE_BOARD.md#L12906)
was about ten cases with at most three repeat counts. For example, the
form $1^i 0^j 10 1^k$ covers 30 of the 79 words. Ten forms in
`loose_cover` cover the union. Assign each word to its first match and
use greedy captures. Independently recombining even just the counts actually
used at each site admits **250** canonical words. That particular fit
admits 171 spurious outputs.

There is also a lower bound independent of the choice of blocks. Consider
an **exact** union of cases of the form

$$u_0 v_1^{i} u_1 v_2^{j} u_2 v_3^{k} u_3.$$

Each $u$ and $v$ is a fixed binary string. Each count ranges independently
over any finite set of nonnegative integers. Every combination must itself
be a canonical word in the target set. Blocks and ranges may depend on the
width. The following 14 integers in $O_{16}$ are pairwise incompatible
within any such case.

```text
42 163 232 379 509 701 1950 7541 7646 7663 7925 10589 14685 30650
```

To check this, suppose two words share one case. Take the larger of their
two counts at each site. The resulting word must also be present. At each
differing site, the excess copies form a single contiguous interval.
Deleting **any subset** of these at most three disjoint intervals must
again produce members. The script tries every top word and all such
intervals. No valid group contains two of the 14. During enumeration,
a missing word already obtained by a deletion rules out further sites
because leaving all those sites intact is allowed.

The same greedy selection gives lower bounds of 7, 10, 11, 12, 14 cases
respectively. They need not be optimal. **Stop here for independent counts.**
This test leaves room for correlated counts, reused variables, filtering,
or a superset whose members can all meet the deadline. It gives no general
lower bound on the size of a grammar.

## Predicting a set of outputs

For a fixed low input $x$ write $R_{n,x}(t)=F^n(x+2^nt)$. The
[existing stack identity](../lean/SmallMachineGrowth.lean#L67-L69)
computes this by feeding $t$ through the $n$ scanner states at the cut,
without another low-bit deletion between them. The present output is
$y=R_{n,x}(0)$. Appending a zero high bit gives $F(y)$. Appending a one
gives $z=F(R_{n,x}(1))$.

If the goal is only the whole next set, the pairing between $y$ and $z$
can be discarded. Let $A_n(t)=\{R_{n,x}(t):0\le x<2^n\}$. With $F$
acting pointwise on sets, splitting off the next input bit gives

$$A_{n+1}(t)=F\big(A_n(2t)\cup A_n(2t+1)\big).$$

So $A_n(0)=O_n$ and **one additional set** $A_n(1)$ suffice for the
next width. After applying $F$, the only extra values to keep are
$D_n=F(A_n(1))\setminus F(O_n)$. These are the “new” values below,
relative to the zero extension. To update $A_{n+1}(1)$ by this method
we need $A_n(2)$ and $A_n(3)$ as well.

| $n$ | Current outputs | From high 0 | New from high 1 | Next outputs | Minimum seeds | Extra seeds |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 31 | 26 | 11 | 37 | 32 | 1 |
| 13 | 37 | 32 | 16 | 48 | 39 | 2 |
| 14 | 48 | 41 | 20 | 61 | 50 | 2 |
| 15 | 61 | 52 | 13 | 65 | 61 | 0 |
| 16 | 65 | 52 | 24 | 76 | 69 | 4 |

### How to certify the minimum

Require at least one real seed per current output and use only the two
children of the selected seeds. Connect each new value $z\in D_n$ to
each current output $y$ from which some seed produces it with high bit 1.
One seed can supply only one such $z$. If $k$ new values have just $r$
possible parents between them, at least $k-r$ extra seeds are required
beyond one per current output.

At width 16 the following eight new values have just four parents in
total. The table lists **all** possible parents for those values.

| New values | Possible current outputs |
|---|---|
| 41, 14685 | 1950 |
| 451, 1821 | 58 |
| 954, 7646 | 29 |
| 229 | 11 |
| 165 | 11, 29 |

That forces four extra seeds. Assign 165 to 11. The script verifies a
complete selection using two seeds for each of these four parents and
one for each of the other 61. It checks analogous lower bounds and
matching samples at the other widths. The samples are selected **separately**
at each width. No claim is made that the children of one sample contain
a sufficient sample for the next step.

## Predicting a particular seed

The exact set of possible high-one results given $n,y$ is the corresponding
row of the relation $(y,z)$, available in the CSV. To follow an individual
seed without rereading it, store the index of its $z$ in that sorted row.
If there are $d$ distinct choices, fewer than $d$ labels merge two seeds
that must give different answers. Thus the worst fixed-length tag costs
$\lceil\log_2\max_y d\rceil$ bits given $n$, $y$ and the shared table.
This excludes the cost of computing the label and storing the table.

| $n$ | State lists | Pairs $(y,z)$ | Outputs with $d>1$ | Max $d$ | Bits | Classes through 17 |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 141 | 92 | 24 | 7 | 3 | 140 |
| 13 | 195 | 111 | 21 | 9 | 4 | 194 |
| 14 | 270 | 146 | 28 | 10 | 4 | 258 |
| 15 | 375 | 190 | 37 | 12 | 4 | 314 |
| 16 | 524 | 254 | 41 | 17 | 5 | 254 |

At width 16 the seeds 32769 and 33937 both give 29. Their zero extensions
both give 58. The one extensions give 117 and 15 respectively. Across
all seeds giving 29, the 17 choices are

```text
0 1 10 14 15 30 42 56 58 60 117 165 478 954 1866 3770 7646
```

### What survives another update?

Even storing the raw probe $R(1)$ with $R(0)$ can fail. At width 12 both
2048 and 2136 give the pair $(30,7)$. The four outputs after two more
ticks, for added tails $t=0,1,2,3$ in that order, are $(15,0,15,58)$
and $(15,0,15,10)$. The last continuation appends two ones.

The full response updates by $R_{n+1,x+2^n b}(t)=F(R_{n,x}(b+2t))$.
For the finite horizon in the last column, start with the output at
width 17. Going backwards, assign the same label exactly when the
current outputs and the two ordered child labels agree. By induction this
identifies precisely the seeds giving identical outputs for every
continuation of every length through width 17, including length zero.
At width 12 this keeps 140 distinctions among 141 lists. It says nothing
about how much memory is necessary for the set-valued problem at larger
widths.

## Reproduction

```sh
python3 -B experiments/SmallMachine14247Outputs.py
python3 -B experiments/SmallMachine14247Outputs.py --csv > /tmp/14247-pairs.csv
```

The [script](../experiments/SmallMachine14247Outputs.py) decodes the
dictionary above and checks the scanner stacks against direct iteration
on every padded input. The CSV contains one witness per $(n,y,z)$ and
marks a minimum sample with `keep=1`. The numerical results are finite
Python checks. The [method and prior art](../PRIOR_ART.md#outputs-of-14247)
explain why the counting arguments work. The all-width time bound remains open.
