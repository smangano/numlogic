# Direct refinement for GSSGGG

This control receives the six moves in advance. Its inputs are machine 1494, the move reader and this one word. It reads no evolved reader or stored list of exclusions. The comparison concerns the size of a certificate when the desired conclusion is already known.

## Construction

Write $w_1\ldots w_6=\mathrm{GSSGGG}$, where G increases binary width by one and S decreases it by two. Let $m(x)$ denote the change in width on applying the scanner $F$ once. Following [Claude’s five-fact control](../../../claude/review/checks/oel-groupings/word_reader.py), define

$$
E_6=\{x:m(x)=w_6\},\qquad
E_i=\{x:m(x)=w_i\}\cap F^{-1}(E_{i+1}).
$$

The label consists of $m(x)$ and four membership bits for $E_5,E_4,E_3,E_2$. The [generic product](../../oel/grouping_product.py) reads the current and next class simultaneously. Each backward refinement adds one bit, then minimizes the resulting reader. Root zero reads the empty word. A nonempty word whose last bit is zero is invalid, and can still be extended. The state count includes the move reader and accounts for these invalid endpoints.

In the graph of this partition a vertex starts a path spelling $w_i\ldots w_6$ exactly when its inputs belong to $E_i$, for $2\leq i\leq 6$. For one move this follows from the vertex label. Inductively, a path at step $i$ uses an edge witnessed by some integer in the source class. Its successor belongs to $E_{i+1}$, so that integer belongs to $E_i$. Membership in $E_i$ is part of the label, so every integer in that source class belongs to $E_i$. Conversely any such integer gives a genuine path. At step 1 the same edge argument gives a genuine starting integer whenever a full abstract path exists. This is a direct application of [regular preimages and path refinement](../../../PRIOR_ART.md#evolving-groupings-on-1494).

## Reducing the cost

The separate beam begins with the move partition. For a surviving target path at each step, take a possible source vertex. Split it by whether its actual successor starts the remaining suffix in the graph, or by whether its successor is a particular live destination. Skip trivial splits and keep distinct proposals per parent. Recompute the normalized reader and exact graph after each edit. Count paths as sequences of edges including the destination of the last move.

Retain 16 candidates per round, preferring the longest exact proper suffix, then fewer target paths, fewer reader states and lexicographic table order. Exactness compares each suffix's abstract start set with the reference predicate on every canonical input via the reachable product of the two readers. Stop at the first successful round, exhaustion, 16 rounds or 15,000 attempts including the reference construction.

Try coarsening the reference and up to eight smallest successful beam readers, in that order. For each, test all pairs of labels with the same move, renormalizing and recomputing the product for each merge. Among successful merges prefer fewer states, fewer groups and then lexicographic table order. Repeat until no successful merge remains or 20,000 total attempts have been spent. Each construction is subject to 1,024 minimized states, 4,096 cuts and 16,384 intermediate states. These are upper limits. Neither procedure proves the smallest possible cost.

Run the unrelated arithmetic controls with `python3 -B -S -m unittest test_direct` from this directory. The target computation is deterministic. In a clean copy without a saved output, `python3 -B -S direct.py` writes `direct/result.json` and refuses to overwrite an existing file.

## Result

The [reference construction](direct/result.json) took **66 states** for seven labels, twelve edges and 288 coverage rows. The [earlier residual count](../../../claude/review/checks/oel-groupings/results.txt) supplies the matching lower bound. Two prefixes with different signatures give different labels after the same continuation, so they must end in different reader states. That calculation used the same invalid endpoint convention. Together the computations give exactly 66 states **for this five-fact label**.

| Information added to the label | States | Groups | Abstract target paths | Reference attempt | Beam attempt |
|---|---:|---:|---:|---:|---:|
| Current move | 5 | 3 | 2 | 1 | 1 |
| Starts GG | 10 | 4 | 3 | 2 | 6 |
| Starts GGG | 19 | 5 | 1 | 3 | 10 |
| Starts SGGG | 36 | 6 | 2 | 4 | 23 |
| Starts SSGGG | 66 | 7 | 0 | 5 | 82 |

The beam recovered the same normalized tables at each stage of its successful lineage. Its scoring used the reference, so this is a check on the targeted refinement procedure. A refinement can increase the number of paths by separating different ways to spell a single prefix. The final zero proves the exclusion.

The [run](direct/timing.json) used 0.141 CPU seconds for 170 proposals, counting the base, four reference refinements, 153 beam splits including 47 duplicates and twelve attempted merges. Since the two successful lineages had identical readers, each of the six same-move label merges was tested twice. None preserved the exclusion. The run stopped at the first successful beam round followed by exhaustion of the merge options, well below the attempt limit.

The [earlier 29-state certificate](../groupings-expanded/verified/Proof013.lean) settles the same path question while retaining different information about inputs. The 66-state lower bound applies only to reporting all five facts simultaneously. Whether a different targeted procedure can reach 29 states or fewer remains open in this comparison.
