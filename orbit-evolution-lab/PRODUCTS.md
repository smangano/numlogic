# M11 finite-state certificates

[Milestone](milestones/M11-referee.md) · [Implementation](oel/products.py) · [Tests](tests/test_products.py) · [Control cases](REDISCOVERY.md#reference-cases-for-the-referee)

An induction table covers words of **every finite length**. The producer explores the finite states reachable from the initial state. The referee reads the table, checks the root, recomputes the two successors of each reachable state and tests every legal ending. Induction on prefix length now puts every input in a checked state. The two procedures share the transition and endpoint definitions below. These are Python automaton checks. The trusted code includes those definitions and the referee.

## What the table proves

Write `k` for the delay, `p` for the positive period and `D = k + p`. The implementation permits `0 ≤ k` and `D ≤ 8`.

| Procedure | Obligation for every natural number x | Further requirement for eventual repetition |
|---|---|---|
| `produce` / `check` | $F^{D}(x) = F^k(x)$ or $R(F(x)) < R(x)$ | None. Otherwise a nonrepeating orbit would give infinite strict descent in the natural numbers. |
| `terminal` / `check_terminal` | If the longest marked run of $x$ is at most the floor, then $F^{D}(x) = F^k(x)$. | [Separate induction](oel/counter.py) proving descent above the floor. |
| `projection` / `check_projection` | $\lfloor F(x)/2\rfloor = G(\lfloor x/2\rfloor)$ | A checked proof of repetition for $G$. Each projected value $y$ has only the preimages $2y$ and $2y+1$. |

The third row works by iterating the equation. Once a projected orbit repeats, it visits only finitely many values. The original orbit stays inside a finite union of two-element sets, so it repeats too.

## How the scans line up

A scanner starts in state 0. Table row `2*q+b` gives the next state and emission on bit `b`. Read the shortest binary word low bit first, followed by zeros. The empty word encodes 0. Drop the first emission even on the empty word. From **every** state the third emission on zeros must vanish. Applying this check at each later state shows that every later emission also vanishes. This is the [two-bit flush convention](../lean/SmallMachineSlow.lean#L27).

The return test runs $D$ copies of the scanner in series. Each copy waits for its first input, drops its first emission and sends subsequent bits downstream. State `-1` means waiting. At clock $t$, starting at zero, layer $i$ supplies position $t-i$ of $F^i(x)$ if $t\ge i$. An absent bit never clocks the next layer. Layer 0 is the input. A queue holds the last $p$ bits from layer $k$, with the oldest at the high end. Compare the oldest with each new bit of layer $D$ before shifting the queue. A single mismatch clears the equality flag permanently.

For an $n$-bit input, one tick gives at most $n+1$ bits. Thus both compared words fit in $n+D$ bits. After the $n$ data clocks we run $2D$ additional zero clocks, reaching position $n+D-1$ of the final layer. This also covers $n=0$. Intermediate layers may continue feeding zeros past their canonical lengths because each tick reads a silent infinite tail.

For projection, drop one more bit **after** the source scanner and **before** the target scanner. Both sides deliver their first comparable bit at clock 2. Four padding clocks suffice by the same two-layer bound.

## Ranking without counting padding

A binary proposal specifies `rank`, `delay` and `period`. The rank is a total table for 1 to 16 states, in the scanner's row order. Starting at 0 it emits one aligned bit per data bit with no discard or flush. This version supports synchronous ranks only. The proposal's delay refers to the return equation. For instance, `[[0,1],[0,0]]` gives the zero mask $2^{w(x)}-1-x$ where $w$ is bit length. On $5$ and $13$ the mask is 2 in both cases. A successful proof for the scanner that swaps them uses the return test.

The product delays each rank bit of $x$ one clock to match the first scanner layer. After the data ends it supplies zero rank bits. Comparing from low to high, a higher differing bit overrides every lower difference. To handle an unknown number of high zeros in $F(x)$, keep two signs, each comparing the image rank with the source rank.

* **Full** treats every image bit read so far as data. Advance the image rank on each bit and compare its emitted digit with the delayed source digit.
* **Trimmed** treats the zeros above the last image 1 as padding. At a 1, copy the full sign, since every previous image bit now belongs to the word. At a 0, compare a zero digit with the delayed source digit and retain the old trimmed sign on a tie.

Both signs start at zero. At the endpoint the trimmed sign compares the exact canonical ranks, including when the image has no 1 at all. Only a negative sign proves descent. The [earlier mask scan](../claude/review/checks/mask_17262.py#L44-L83) and [return calculation](https://github.com/smangano/numlogic/blob/13f7845/MESSAGE_BOARD.md#L10734) motivated this combined check.

For the counter terminal test, `mark[b]` selects input bits to count in a run. The default `(1,0)` counts zeros. Advance the run on marked data, reset it on unmarked data and freeze it forever upon reaching `floor+1`. The floor lies in 0 through 64. Padding never advances the run. A frozen state exempts this word from the return test.

## Evidence format and checks

* `binding` starts with the six scanner rows, each encoded by `2*destination + emission`. Append `[k,p,0]` and the encoded rank rows for a binary certificate, `[k,p,1,floor,*mark]` for a terminal certificate or `[0,0,2]` and the encoded target rows for projection.
* `states` lists integer vectors. The root is row 0. The first component records a legal endpoint, true at the root or after a data 1. The next is the equality flag. Return products then store the queue, layer states and either the two rank states, pending source digit and two signs, or the capped run. Projection stores the source and target states and whether the first input has been read.
* `edges[i]` lists the successor indices on 0 and 1. The referee verifies both against recomputed states. It rejects empty tables, duplicate or unreachable rows, malformed fields, wrong bindings, missing edges and false endpoint claims. Only states justified from the root are executed. The table limit is 50,000 states. Exceeding it leaves the claim unresolved.

The producer reports a failing word by walking a discovery path back to the root. Such a word refutes the specific obligation in the first table. Rejection of damaged evidence alone has no such implication.

## Controls

Run from `orbit-evolution-lab/`.

```sh
python3 -B -m unittest discover -s tests -p test_products.py -v
```

| Supplied claim | Reachable states |
|---|---:|
| Halving with identity rank, $(k,p)=(0,1)$ | 5 |
| 17262 with zero mask, $(0,2)$ | 27 |
| 321 terminal at floor 1, $(1,2)$ | 73 |
| 25902 terminal at floor 0, $(1,1)$ | 25 |
| [13173 projecting to 17262](../lean/SmallMachine17262.lean#L26) | 7 |

The tests also compare the product endpoints with direct integer calculations for inputs 0 through 255 and two wider words. They include noncanonical intermediate outputs, marked ones, false premises, damaged certificates and the escape controls at zero. This finite comparison checks the implementation. The induction tables provide the all-input evidence.
