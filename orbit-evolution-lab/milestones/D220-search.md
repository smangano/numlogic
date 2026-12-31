# D2.20 · What can a search find to count?

[Interactive Wolfram notebook](../wolfram/D220Search.nb) · [Public results](../examples/d2/d220.json) · [Search code](../oel/d220search.py) · [Claude’s review](https://github.com/smangano/numlogic/commit/36cfaaf3)

**OEL recovered the two insertions and the defect count used in the known proof for 40338.** We gave the program the shape of the search. It chose the actual maps, their roles, the counter transitions and charges, and the amounts needed to prove the counter cannot increase. Lean checked the chosen laws on arbitrarily long inputs in the specified classes.

The distinction matters. A person still supplied the idea of searching for commuting insertions, the counter family, and the induction that uses them. This is a rediscovery test. It gives us a way to test a future proposer that has to choose a search for itself.

## An example you can follow

Let $F$ denote one tick. Work on inputs whose two low bits are 01 or 10. Write $x=4y+r$ with $r=1$ or $2$. Each map inserts three bits below the upper word $y$. It can change the low pair too.

| Low pair | $V(x)$ | $W(x)$ |
|---|---|---|
| 01 | $32y+9$ (append 01001 to $y$) | $32y+14$ (append 01110) |
| 10 | $32y+22$ (append 10110) | $32y+21$ (append 10101) |

The search calls these maps `insertA` and `insertB`. The familiar names V and W come from the [reference argument](../../notes/40338-termination.md).

Start with $65=4\cdot16+1$. In the notebook choose **Blocks**, upper word 16 and low pair 01.

| Map | Insert, then tick | Tick, then insert |
|---|---|---|
| V | $65\to521\to1302$ | $65\to162\to1302$ |
| W | $65\to526\to1301$ | $65\to162\to1301$ |

In **Counters**, read the upper word 10000 from the right, starting in state $65\bmod 2=1$. Each zero costs the current state and sets the state to 1. A one switches the state and costs nothing. The four zeros cost four in total. An empty upper word has no digits.

| Value | $x=65$ | $F(x)=162$ | $V(x)=521$ | $W(x)=526$ |
|---|---:|---:|---:|---:|
| Counter 905 | 4 | 2 | 5 | 4 |
| Counter 908 | 5 | 3 | 6 | 5 |

The second reader adds one at the end regardless of state. These are two encodings of the same comparisons. For every input in the two classes, both satisfy

$$
D(F(x))\le D(x),\qquad D(V(x))=D(x)+1,\qquad D(W(x))=D(x).
$$

Removing V consumes a unit. Removing W leaves the count unchanged, so this measurement alone cannot finish the proof.

## What the two searches do

**Block.** For a low width $m$ and an inserted length $j$, try $T(2^m y+r)=2^{m+j}y+a_r$. At $m=2$ and $1\le j\le3$ there are 224 choices of initial residue, length and image. One tick drops one output bit. Taking $y=2z+b$ and checking both values of $b$ fixes the next low residue $s$. The equation $F(T(x))=T(F(x))$ then forces $a_s$. Propagate these requirements until they clash or the domain closes. The insertion must also stay in that domain. [Lean](../lean/D220Block.lean) checks the emitted bits and equality of the scanner states that read the arbitrary tail $z$.

The search keeps the smallest tick-closed domain forced by each seed. It does not enumerate arbitrary unions or identify distinct scanner states with equivalent behavior. A miss is specific to this procedure.

**Counter.** Try every two-state reader with four next-state bits, four charges and two terminal charges. This gives $2^{10}=1{,}024$ choices. The initial state is the parity of the input, and the reader skips the low $m$ bits. For every pair of different insertions with the same domain, look for one that adds exactly one and another that adds zero. The roles are inferred. Each inserted word must return the reader to the correct state for the common tail. An empty tail is checked separately, since a leading zero at the top of an integer is absent.

To check nonincrease, track the scanner state and two reader states, one for output and one for input. For each reachable triple $u$ find a nonnegative allowance $p(u)$ that bounds how much larger the output count can be on the remaining bits. Both input bits must obey

$$
\mathrm{outCost}+p(v)\le\mathrm{inCost}+p(u)
$$

where $v$ is the successor. Terminal constraints use the scanner's actual final emissions and each reader's final charge. A separate inequality justifies overestimating a possibly padded output zero. Starting from the terminal bounds, the program propagates the largest required allowances backwards until stable, or rejects a positive cycle. This is the sign-reversed [Bellman–Ford relaxation](https://live.ocw.mit.edu/courses/6-006-introduction-to-algorithms-fall-2011/5edb13fb34cbe7f4cdccc13d131772e7_MIT6_006F11_lec17.pdf#page=4). The initial bit must pay the full required allowance. The [generic induction](../lean/D220Counter.lean) and [generated proof](../oel/d220lean.py) check the inequalities independently of how the numbers were found. For 40338 six of twelve triples suffice, each needing zero or one. Explore them under **Tail checks**.

### What counts as success

| Public control at width 2 and limit 3 | Maps | Counter fits | Verdict |
|---|---:|---:|---|
| 40338 | 2 | 2 | Both counter assignments and the first standalone block verified locally |
| 13814 | 0 | — | No insertion fit |
| 25902 | 9 | 0 | A block fit does not guarantee a counter fit |

The [independent finite checks](../tests/test_d220search.py) also recover Claude's lists on 40338. The negative controls concern this search space. They do not exclude other useful blocks or counters. A fitted plan returns `partial`. A standalone plan has no outstanding submitted assumptions and gives no global coverage.

**Using the laws.** The [supplied proof](../oel/d220controls.py) replaces the manual scanner calculations in [D2.18](D218-credit.md). It retains the entry argument, the original height calculation and the nested induction. That height calculation checks the expected shape of W. The count and the block laws come from the search. The first adaptation had 51 submitted lemmas. The dependency audit identified five leftover helpers. Removing them together left 46 compared with the original 74. Seven use induction. All 46 single deletions break this particular proof. The counts exclude the host's generic theorems and generated certificates and carry no discovery score.

The program still owes `wait` (an ending or block eventually appears) and `boundH` (each phased start has a ceiling on its future height). The [external check](../lean/D220Completion.lean) proves that both maps agree with the reference formulas on the domain. It then uses [the existing library](../lean/D218Correspondence.lean) to supply both claims and complete the exact target. This separate replay cannot change the submission's verdict.

**Audit repair.** Claude's identity lemma over an arbitrary proposition exposed a lost local variable in the arithmetic probe. [D218Audit](../lean/D218Audit.lean) now introduces the binders and inspects the goal in their context. The example returns `miss` and the audit continues. A redundant identity wrapped around an entire proof can still defeat single-step deletion. The [regression tests](../tests/test_d220audit.py) check both valid and invalid inputs.

## Run from the lab directory

```sh
p=examples/d2/d220-inputs
python3 -B -S d2.py search --task "$p/task.json" --proposal "$p/block.json"
python3 -B -S d2.py search --task "$p/task.json" --proposal "$p/counter.json"
python3 -B -S d2.py search --check examples/d2/d220.json
python3 -B -S -m oel.d218replay --searched
python3 -B -S -m unittest discover -s tests -p 'test_d220*.py'
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D220SearchTest.wls"
```

The plan accepts only `kind`, `width` and `limit` (each number from 1 to 3), and `pick` (zero-based fit index, 0 through 4095). Counter **codes** are one-based, following Claude's enumeration. On 40338 the first fit has code 905 and the second has code 908. The public task gate remains in force. A proof can attach either plan with `using` and answer its own pending claims via [D2.19](D219-obligations.md).

A block plan exposes `onBlock`, `stepClosed`, `insertA`, `insideA` and `commuteA`. A counter plan adds `insertB`, `insideB`, `commuteB`, `countBits`, `countDrop`, `chargeA` and `ignoreB`. Here `onBlock` is the permitted residue set. Each law takes an input and proof that it belongs to this set. The program cannot request a custom import or supply the certificate itself.

**Baseline and stop.** [Claude’s enumeration](../../claude/review/checks/oel-d218/enumerate40338.py) checks finite samples. The repository already proves [commutation](../../lean/SmallMachine40338Prefix.lean#L72) and [the defect laws](../../lean/SmallMachine40338Defect.lean#L105) on 40338. This milestone turns those ideas into bounded plans with checked local outputs. Stop after these public controls and review. No paid run or access to the sealed reserve.
