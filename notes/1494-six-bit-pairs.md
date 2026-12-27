# Which six-bit distinctions does 1494 force?

[Every-cut pilot](1494-all-cuts.md) · [All 2,016 pairs and their witnesses](../results/rigidity1494/six-bit-pairs.csv) · [Python search](../experiments/rigidity1494/pairs.py) · [Independent C++ check](../experiments/rigidity1494/check_pairs.cpp)

For all 16,384 starts below $2^{14}$, we asked whether a safety proof reading low bits first could give two particular six-bit prefixes the same state. A prefix is a number from 0 through 63, including any zeros needed to fill the six positions. At a **19-bit** ceiling, the sharp maximum for these starts, **1,237 pairs must be distinguished**. With **29 bits** allowed, only **5 with 44** and **5 with 47** must be distinguished.

The [saved proof](../results/rigidity1494/coarsened/n14.json) used 13 states at this cut. It put 205 pairs together and separated 1,811. The groups coincide with the scanner columns at this cut. Here is how much of that choice is compulsory.

| Classification | 19 bits | 29 bits |
|---|---:|---:|
| Already together in the saved proof | 205 | 205 |
| Separated there, but can be merged individually | 574 | 1,809 |
| Must be separated | 1,237 | 2 |
| Total | 2,016 | 2,016 |

**“Can be merged” is an existence statement for one pair at a time.** Other prefixes can all be distinguished. Memory at other cuts is unrestricted. A particular distinction could still be useful or even necessary to keep the overall peak at 25 states. These tests settle whether the safety requirement alone forces it.

![Pair classification at the two ceilings](../results/rigidity1494/six-bit-pairs.png)

Use the smaller prefix as the row and the larger as the column for 19 bits. Reverse them for 29 bits. The CSV lists each unordered pair once.

**Follow-up.** The [controlled low-bit proof](1494-free-bit.md) gives a bound at every positive cut. At cut six a reader forgetting all 64 prefixes at once would need at least 121 bits of ceiling.

## Why two exchanges can matter

The 29-bit conflict graph from [the earlier check](1494-all-cuts.md#after-independent-review) was empty at cut six. That test allowed just one substitution. If the reader cannot tell 5 from 44, the same substitution remains available every time either prefix returns.

Start at 8,220. The table shows the consequence of assuming those prefixes can share a state. Each line runs the real machine. Between lines we replace the last six bits, keeping the high part unchanged.

| Input | Ticks | Result | Exchange before next line |
|---:|---:|---:|---:|
| 8,220 | 18 | 93,893 | 93,893 → 93,932 |
| 93,932 | 35 | 29,904,837 | 29,904,837 → 29,904,876 |
| 29,904,876 | 77 | 978,782,433 | Exceeds $2^{29}-1$ |

Both exchanges replace 5 by 44. Any proof identifying these prefixes must accept the replacement each time, and closure forces it to accept every tick that follows. The final value needs 30 bits. **The exchanges are obligations of the proposed proof. The actual orbit of 8,220 never makes those jumps.**

The same argument works for 47. The two substituted inputs on lines two and three become 93,935 and 29,904,879. For any common high part, replacing 44 (101100) by 47 (101111) leaves the next integer unchanged. Reading the bottom two bits 00 or 11 from state A ends in A and emits the same second bit, zero. The only output that differs is discarded.

| Minimum exchanges needed to force failure | 19 bits | 29 bits |
|---:|---:|---:|
| 1 | 1,156 | 0 |
| 2 | 77 | 2 |
| 3 | 3 | 0 |
| 4 | 1 | 0 |

The sole four-exchange case is 42 with 60. At 19 bits the earlier one-exchange test missed 81 forced distinctions.

## What a successful merge means

Prefixes 1 and 2 belong to different groups in the saved proof. Allowing them to share a state adds just seven rows to the 19,790 actually reachable rows. The resulting 19,797-row set is closed and still fits in 19 bits.

At 29 bits, merging 0 with 5 is safe. Merging 0 with 44 separately is also safe. Making both choices together would identify 5 with 44, which the worked example rules out. So one cannot simply erase all optional distinctions at once.

## Why the test decides the question

Fix a pair $a,b$ and a ceiling $c$. Include every start below $2^{14}$. Whenever a row is included, include its successor. Also, for every high word $H$, include $64H+a$ and $64H+b$ together whenever either is present. Continue until a row exceeds $c$ bits or no new row is added. There are at most $2^c$ in-range rows.

* **Necessity.** A deterministic reader in the same state after $a$ and $b$ must answer identically on each common high continuation. Every safe proof merging them must therefore contain this entire closure. A single overflow rules it out.
* **Sufficiency.** If the closure stays in range it is a valid safety proof. A reader can remember the first six bits, identify just this pair and then use the remaining bits to look up membership. The exchange rule makes both answers identical.

The Python check starts with the reachable set, walks all ordinary successors after each exchange, and processes one exchange count at a time. A row visited earlier already had its possible continuations explored at equal or lower cost. This gives the minimum exchange count, irrespective of tick count. A separate C++ work list using the raw base-six transition table agreed on all 4,032 decisions. The Python program also replays every forced path with that table. These are finite computational checks, without Lean verification.

## Replay

From the repository root with Python 3.10 or later and a C++17 compiler:

~~~sh
c++ -std=c++17 -O3 experiments/rigidity1494/check_pairs.cpp -o /tmp/check_pairs
python3 -B experiments/rigidity1494/pairs.py --compare /tmp/check_pairs --explain 5 44
python3 -B experiments/rigidity1494/pairs.py --explain 1 2
~~~

The default compares regenerated data with the committed CSV. Use `--write` to regenerate it and `plot_pairs.py` with Matplotlib to redraw the chart. Each `forced` column is 1 for a compulsory distinction. A `path` starts with a seed followed by tick counts, with one exchange between consecutive runs. For example, `8220 18 35 77` encodes the table above. The final two columns give the size and maximum bit length of a completed closure. They are blank when the path already exceeds 29 bits.

## Prior work

[Garg, Neider, Madhusudan and Roth, §5, PDF p. 8](https://madhu.cs.illinois.edu/popl16.pdf#page=8) augment an invariant-learning sample with implications in both directions between points their predicates cannot distinguish, then propagate those implications. Here the starts are required, overflow is forbidden, and implications come from ticks and equality at the selected cut. [Higuchi and Matsunaga, Theorem 1](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/1996/dac96/pdffiles/30_3.pdf#page=1) study successor compatibility in incompletely specified machines. The contribution here is the complete finite classification for 1494 and the exchange witnesses.
