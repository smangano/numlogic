# Which nodes of the 1494 record tree can keep going?

**Open.** We can guarantee one more step at every depth divisible by three. The same information cannot select a class that survives indefinitely. Even with the exact test for the next step, the choice between children remains unresolved.

Call a nonempty class of nodes **productive** if each of its members has at least one child in the class. The seed representing a node can change at every step. A productive class would disprove every [fixed peak window](1494-record-tree.md#what-a-late-record-excludes) for machine 1494. It would leave open whether every individual orbit eventually cycles. The previous [505-tick example](1494-record-tree.md#the-505-tick-witness-and-checks) remains our verified lower bound.

[Follow-up on substitutions](1494-substitutions.md). We can reconstruct the whole branch from the appended bits if a recursive test passes. Several direct substitutions are impossible.

## A smaller proof obligation

Use the alphabet A, B, C for the scanner states in time order. Let $T(v)$ be the new state list after feeding a zero bit through the scanners of $v$. At each letter the bit flips if the letter is B or C. If the outgoing bit is zero, write A. Otherwise write the cyclic successor of the letter. A child $v$ of a [node](1494-record-tree.md#the-finite-test) $w$ satisfies $T(v)=Aw$.

[Lean proves](../lean/SmallMachine1494Productive.lean) that these three statements are equivalent.

1. A productive class of nodes exists.
2. Some language $L$ of **arbitrary** scanner strings contains the one-letter word B and satisfies
   $$\forall w\in L\quad\exists v\in L\quad T(v)=Aw.$$
3. Machine 1494 sets strict width records arbitrarily late, allowing different inputs for different delays.

The useful direction is 2 to 1. A proposed language may include strings that fail the height conditions. It needs no separate reachability proof.

* **Reachability follows from closure.** Follow the extension rule for $d$ steps. Project the return path onto its last $|w|$ scanners. The preceding scanners supply a bit at each step, giving a history of length $d$ ending in $w$. At $d=3^{|w|}$ some list repeats. By the [loop lemma](1494-record-tree.md#removing-the-shift-exactly), that list is reachable from all As. Following the rest of the history prepares $w$.
* **Height follows from the parent.** Write $Y(v)$ for the integer produced by scanning zero with the successive states of $v$, and $H(v)$ for its width. Then $Y(v)=2Y(w)+e(v)$, where $e(v)$ is the bit leaving the last scanner. For the prefix of length $i+1$ the same formula uses the parent prefix of length $i$. So the final height increases by one, and proper prefix heights increase by at most one. Starting at B and retaining just the nodes of $L$ works.

Conversely, every node above the first level has a unique parent. A productive class therefore supplies nodes at all positive depths. If all levels exist, take the words admitting chains of arbitrary finite length under the bare equation above. There are finitely many immediate choices, so at least one must again admit arbitrarily long chains. Lean calls this greatest class `Live`. Proving that **B** belongs to it remains the hard part. The all-A words satisfy the equation by themselves and give no records.

The general principle of a recurrence set is standard. See [Endrullis and Zantema, Definition 1 and Theorem 2](https://arxiv.org/pdf/1505.00478#page=3) and [their earlier Theorem 4](https://arxiv.org/pdf/1405.5662#page=2). The scanner projection and the inheritance of the record conditions are specific to this application.

## A complete one-step test

A **preparation** of $w$ starts with $|w|$ As and feeds bits through them until the resulting list is $w$. Bits are listed **low first**, including any zeros used above the original input. Read a preparation as the outputs of an extra scanner placed before this list. Every output string can be produced. Each zero resets that scanner to A, and each one advances its phase through A, B, C, A.

For each preparation $tb$ record the phase after $t$ together with the final bit $b$. The set of all such pairs is the **signature**. A node has a child exactly when its signature includes $(A,0)$ or $(C,1)$. Those are precisely the two ways the extra scanner can read zero, emit $b$ and finish in A. [Lean verifies both directions](../lean/SmallMachine1494Phase.lean) in `child_iff`.

There is an extra constraint. If a preparation ends in one and $H(w)>0$, the raw width clock gives

$$H(w)+|w|\equiv 0\pmod 3.$$

Indeed the last one fixes the input width at the cut, and the raw output extends $H(w)$ bits above that cut. At a node of length $n$ the left side is $2n+1$. Removing a final zero from the preparation increases the height by one while keeping $n$ fixed. Applying the clock a second time gives the following exact tests.

| Depth mod 3 | What must be true for a child to exist | Lean theorem |
|---|---|---|
| 0 | Automatic. Every preparation ends in 00, giving the pair $(A,0)$. | `two_zeros`, `third` |
| 1 | Some preparation finishes in phase A, equivalently the list $Aw$ is reachable. | `prepend_iff`, `first_iff` |
| 2 | The last bit is forced to zero. Some preparation must already be in phase A immediately before it. | `second_iff` |

### Why the signature fails

Consider the following actual preparation and extension.

```text
bits low to high      11111001101100
depth 15              AACBBBAAAACBACB
depth 16              AAABAAABAAABACBA
depth 17              no child
```

Reading the child with input zero gives A followed by the depth-15 word. Reversing columns from the depth-15 word, the [gap rule](1494-columns.md#2-the-gap-rule) leaves four candidate children and just two candidate grandchildren. Neither grandchild has even three columns of possible input history. Shorter preparations can always be padded at the low end by zeros. Lean checks the original node, existence of a child, and impossibility of **any** grandchild. Independent enumeration also finds that the displayed child is unique.

Every productive class must reach a multiple of three within two steps from any member. All nodes at such depths have exactly the same signature, the singleton $(A,0)$. A rule using just the signature and depth modulo three would therefore have to accept the example above. This contradiction is [`separation`](../lean/SmallMachine1494Phase.lean). The existence of an infinite branch remains undecided.

## How much of the word matters?

The following tests have different hypotheses.

* **Filter on actual nodes.** [Exact Python enumeration](../experiments/SmallMachine1494NodeFilters.py) finds 502,391 reachable lists of length 25 and 2,115 nodes across depths 1–25. Of the 20 nodes at depth 15, four lack grandchildren. Suppose membership from length $s$ onward depends only on the final $s$ letters and the depth modulo $m$. Each suffix itself is reachable by feeding it the outputs of the preceding scanners. Eliminate a tag if **one** node bearing it has no children with a still available tag. Depth 25 is left open. All 149 possible tags for $(s,m)=(7,1)$ disappear in rounds of 74, 52, 18 and 5. All 81 for $(4,3)$ disappear in rounds of 43, 31 and 7. The argument allows arbitrary membership below $s$. It does not cover an arbitrary later starting threshold.
* **A complete deterministic finite automaton accepting only nodes.** [Lean](../lean/SmallMachine1494RegularNode.lean) bounds the deficit $|u|-H(u)$ of every proper prefix by $q-2$ for a reader with $q$ states. A prefix can be completed in fewer than $q$ letters and each scan gains at most two bits. [A kernel computation](../lean/SmallMachine1494RecordBand.lean) rules out deficit at most three throughout any node of length 21 or more. Thus any such reader accepting even one long node needs at least six states.
* **If the reader's language is also productive**, [a separate Python computation](../experiments/SmallMachine1494NodePump.py) raises the minimum to **25 states**. Nodes form a prefix-free language. A shortest accepting path leaves a separate dead state, so its length is at most $q-2$. Productivity then gives a length-23 word if $q\le24$. Its 23 proper prefixes visit at most $q-2$ live, nonaccepting states. A repeated state lets us delete or repeat a nonempty loop. Lean proves such a loop has length divisible by three. Among the 318 nodes of length 23, 24,486 splits have the right loop length. Requiring the height conditions at powers 0, 2 and 3 leaves 906, 22 and finally zero splits. This uses the [standard pumping argument](https://www.cs.cornell.edu/courses/cs2800/2016sp/lectures/lec36-pumping.html). The 25-state bound does not apply to a filter given a separate node test or to a language allowed to contain extraneous strings.

## Why fixed templates fail

The identity $Y(v)=2Y(w)+e(v)$ means each step appends a binary digit. [Lean proves](../lean/SmallMachine1494Branch.lean) that on any infinite branch those digits cannot even **eventually** repeat periodically. In particular, no finite labels on a tail of the branch can determine both the preceding label and the appended digit. This allows the labels to be chosen with full knowledge of that branch.

The [written template argument](1494-bounded-templates.md) shows that a branch described by finitely many fixed lists of blocks with variable repetition counts would admit just such labels. It excludes polynomial-growth regular and context-free languages as witnesses. A prospective witness could still use a more complicated description, including a nonregular language having just one word at each length. We stopped at these obstructions. A bounded search cannot decide whether B belongs to `Live`.

## Reproduce

From the repository root, run

```sh
python3 -B experiments/SmallMachine1494NodeFilters.py
python3 -B experiments/SmallMachine1494NodePump.py
lake build --wfail
lake env leanchecker SmallMachine1494Gap SmallMachine1494Loop SmallMachine1494Replay \
  SmallMachine1494RecordTree SmallMachine1494Productive SmallMachine1494Phase \
  SmallMachine1494RegularNode SmallMachine1494RecordBand SmallMachine1494Branch
```
