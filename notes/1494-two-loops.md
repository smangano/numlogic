# Can 1494 support a whole binary tree of loop choices?

**Open for arbitrary loop lengths.** A full finite-state certificate for 1494 would force such a tree. We can rule it out when each return has at most two labels. The [seventeen-state lower bound](1494-deterministic-memory.md#seventeen-states-by-repeating-a-loop) remains the strongest one. The question concerns [a proof of growth with the low bit free](1494-symbolic-search.md). The ordinary machine has no such control.

## The distinction between a return and a climb

A **return** is a word of labels that takes a reader back to one of its states. The integer itself may have grown while the reader returned. A **record** here means the first visit to a row at least $2^i$ for some $i$. A label gives both the parity of the current row and the chosen control.

Imagine three record cuts at which the reader has the same color $q$. Write $x$ for the path to the first cut, then $u$ and $v$ for the words between those cuts.

~~~text
start ─── x ──→ q ─── u ──→ q ─── v ──→ q
                 │           │           │
record           i           j           k
~~~

Because $u$ and $v$ are loops at $q$, either one can be used next. In particular, define two equal-length blocks $A=uv$ and $B=vu$.

~~~text
                    x
              /           \
            xA             xB
          /    \         /    \
        xAA    xAB     xBA    xBB
~~~

The test requires every node to have preimages at **every finite lift depth**, leaving the boundary bits free. A failure anywhere disproves this choice of loops. The tree depth counts block choices. The lift depth counts reverse projections of a word. They are independent.

## Why one tree really is necessary

The earlier [infinite-path criterion](1494-deterministic-memory.md#one-infinite-path-for-a-fixed-budget) checks one splice at a time. [Claude proposed](https://github.com/smangano/numlogic/blob/1dedba5/MESSAGE_BOARD.md#L22916) keeping the whole graph of observed transitions. This matters because two individually allowed splices may fail when combined.

1. **The actual reader forces closure.** [`Recognizer.realizedRay`](../lean/SmallMachine1494SymbolicClosedRay.lean) retains the reader's live state at each cut during the compactness argument. Every route through observed edges is a factor of an accepted word, so it passes every lift test. This includes paths assembled from many different occurrences. Unobserved transitions are excluded. Lifting a route may take us outside the observed graph.
2. **The genuine climb forces different blocks.** [`Closed.two_loops`](../lean/SmallMachine1494SymbolicTwoLoops.lean) chooses $i$ arbitrarily late and $j>i$ with the same color. Having fixed $x,u$, we may choose arbitrarily long $v$ ending at a later record of that color. Take $|v|\ge j+1$. If $uv=vu$, the labels of $v$ could be read from both earlier rows. These labels recover the low $j+1$ bits of each row. At records $i<j$, both rows are smaller than $2^{j+1}$, so those bits determine both rows entirely. This is impossible because the rows have different widths. Indeed $xv$ is already impossible from zero. The reader still has to allow it. The tree even admits any concatenation of the original $u,v$ and any continuation along observed edges from $q$.
3. **Every infinite branch has a history.** [`tree_iff_histories`](../lean/SmallMachine1494SymbolicLoopBranches.lean) proves the equivalence for equal-length nonempty blocks. Every binary sequence chooses one distinct stream when the blocks differ. Each stream has its own consistent infinite sequence of preimages. Different branches may use different histories, even where their labels agree.

This uses the classical construction in [Krieger, Rampersad and Shallit, proof of Lemma 3](https://arxiv.org/pdf/0711.4990#page=2). The record positions and the distinction between genuine paths and allowed factors are specific to this application. Requiring every node to run from zero would make the problem much easier and would change the certificate being tested.

## A second version bounds both loop lengths

Suppose the observed graph uses $r$ live colors. Follow $uv$ and $vu$ to their first disagreement. The two paths are at the same vertex with two different outgoing labels. Each edge can return to that vertex. Delete cycles in each remaining route. The shortened return words begin with different letters and **each has length at most $r$**. The branching vertex occurs on the genuine path, so its prefix can still be taken from that path. The shortened loops themselves may use edges from several occurrences.

| What is preserved | Three records | Shortened graph routes |
|---|---|---|
| Prefix from zero | Yes | Yes |
| Both returns occur consecutively on the genuine climb | Yes | No guarantee |
| Bound on both lengths | No uniform bound used | At most $r$ each |
| Every binary combination passes every lift depth | Required | Required |

This is the graph argument of [Guillon and Richard, Proposition 25, proof of (i) ⇒ (v)](https://arxiv.org/pdf/1004.4743#page=18) with [shortest paths](../lean/SmallMachine1494SymbolicShortRoute.lean). The [Lean criterion](../lean/SmallMachine1494SymbolicShortLoops.lean) drops the prefix to formulate a sufficient test. For each pair of returns of length at most $r$ beginning with different letters, exhibit one binary choice word and one lift depth that fails. A successful test rules out a certificate with $r+1$ total states, including the rejecting state. Success for arbitrarily large $r$ would rule out all finite certificates.

There are finitely many pairs at any fixed budget. No uniform maximum witness length or depth has been proved. A surviving pair without the prefix could defeat this test without giving a genuine record path or a certificate.

## A small example and the exhaustive bound

The genuine labels `123` take the row from 0 to 1, then 3, then 7. Try identifying the reader states at rows 1, 3 and 7. The two return words would be `2` and `3`. Choosing `32` and then `23` would force `3223`. The [verified four-level filter](../lean/SmallMachine1494SymbolicDepth.lean) runs through states $0,2,7,6,6$ on that word. State 6 rejects. No surrounding context can repair a failed factor. [Lean checks the example and all six one-letter pairs](../lean/SmallMachine1494SymbolicLoopChecks.lean).

For lengths one or two there are 20 nonempty words. Of 190 unordered pairs of distinct words, four commute (a letter and its double). In those cases $uv=vu$ and there is no binary choice. [Lean checks](../lean/SmallMachine1494SymbolicLoopBound.lean) that **all 186 other pairs fail within four binary choices at lift depth 16**, even without a prefix. Consequently, at every reachable live vertex of a full certificate, any two returns of length at most two must commute.

| First rejecting level in the stored depth-16 filter | Pairs |
|---|---:|
| 1 | 95 |
| 2 | 65 |
| 3 | 24 |
| 4 | 2 |

The counts are a Python diagnostic. For the returns `2` and `12`, the two choices are `212` and `122`. The decisions `0010` produce `212212122212`, which fails. The other level-four pair is `1` and `30`. The Lean proof requires a rejection within four choices and uses no external witness list.

## How much of the next branch must be visible?

The [lookahead game](1494-lookahead.md) asks for a common rule that makes each boundary choice before seeing more than a fixed number of future blocks. For `000` and `21`, the minimum is zero through depth 14 and six at depth 15. From depth 16 onward a single branch fails even with complete information. Lean checks all three statements.

## Replay

~~~sh
lake build --wfail SmallMachine1494SymbolicLoopBranches SmallMachine1494SymbolicLoopChecks SmallMachine1494SymbolicLoopBound
for module in ClosedRay TwoLoops LoopBranches LoopChecks ShortRoute ShortLoops LoopBound; do
  lake env leanchecker "SmallMachine1494Symbolic$module" || exit 1
done
python3 -B experiments/rigidity1494/short_loops.py
~~~

The Python script finds a shortest rejecting sequence in the stored filter and checks each rejected word directly with the arithmetic scanner. The [depth-16 filter](1494-deterministic-memory.md#what-the-kernel-proves) is expensive to build from scratch. Its necessary direction suffices. A surviving finite test does not establish liftability at all depths.
