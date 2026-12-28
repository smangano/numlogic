# How far ahead must a lift of 1494 see?

**One pair goes from zero to six visible choices, then loses a branch.** The [kernel-checked theorem](../lean/SmallMachine1494LookaheadControl.lean) covers every depth and every finite lookahead for this pair. Whether any fixed branching pair needs *unbounded finite* lookahead as depth increases remains open.

This is the [two-loop test](1494-two-loops.md) for the version of 1494 with the lowest bit free. We allow both left and right boundaries to vary. The calculation uses a tree of freely concatenated label blocks. A path from a specified seed is subject to additional restrictions.

## The example

Let choice `0` mean the three labels `000` and choice `1` mean the two labels `21`. In [Claude's depth-15 test](https://github.com/smangano/numlogic/blob/8951ca5/MESSAGE_BOARD.md#L22991) this is the [only surviving pair](../experiments/rigidity1494/review_two_blocks.py) with different first labels and both block lengths at most three, up to exchanging the two choices. The test allows every concatenation of the two blocks.

| Lift depth | Least visible choices before each cut | What happens |
|---|---:|---|
| 0 through 14 | 0 | Commit to a boundary before learning which block comes next. |
| 15 | 6 | Seeing five choices can leave no legal commitment. Six suffice for an arbitrarily long play. |
| 16 and higher | None suffice | A specific 30-label word has no lift, even if the whole word is known. |

For example, suppose the first five choices are `11011`. The first five blocks are

~~~text
choices       1    1    0     1    1    ?
labels       21   21   000   21   21    ?
              ^
        choose the initial boundary here
~~~

At depth 15 a boundary consists of 15 bits, one for each lift. For this window, **all 32,768 possible initial boundaries lose** within 20 rounds if only five choices are visible at each cut. An adversary may adapt to the boundary selected. This does not give a single word that fails to lift at depth 15. The six-choice strategy covers all words, including both continuations of this initial window.

At depth 16 there is a single losing word. Read `1101110001111` as

~~~text
21 21 000 21 21 21 000 000 000 21 21 21 21
~~~

The [verified depth-16 filter rejects it](../lean/SmallMachine1494LookaheadDepth.lean). Taking the first 16 levels of any deeper lift would contradict this rejection. Counting the failure as infinite delay would misdescribe what happened.

## Rules of the game

Fix the two words $u,v$ and a lift depth $d$. At cut $i$, the lifting player knows the first $i$ choices and the next $k$ choices. The player commits to the $d$ boundary bits at that cut. One further choice is revealed. The next commitment must be compatible with the previous one across the intervening block. At $k=0$ the new choice specifies that block itself. At $k>0$ the block was already visible. The player can remember the entire past.

Write $A(d,k)$ for existence of such a rule. [`Cross` and `Legal`](../lean/SmallMachine1494Lookahead.lean) encode the shared initial and terminal bits at every lift. Choosing interior labels separately on each block is safe because [the crossings concatenate and split](../lean/SmallMachine1494LookaheadBlocks.lean) at precisely these boundaries.

Start with all boundaries allowed for each $k$-choice window. For a window $w$ and an adversarial new bit $b$, write $wb=at$ with first bit $a$ and remaining window $t$. For this $b$, keep the starting boundaries that can reach an allowed boundary for $t$ across block $a$. Intersect the results for $b=0,1$. The two replies may differ. Repeat until an initial window is empty or the sets stabilize. The [safety-game proof](../lean/SmallMachine1494LookaheadGame.lean) proves both directions and shows that every failure for fixed $d,k$ has a finite witness.

This is a standard delay game. See [Zimmermann, §3.1 and Lemma 1, pp. 156–157](https://arxiv.org/pdf/1709.03539#page=6). Here the first output is the initial boundary, so $k$ counts **all** choices visible before that output. Zero is a separate precommitment case. [Klein and Zimmermann, Example 2.2(1) and Theorem 4.8](https://arxiv.org/pdf/1412.3701#page=6) explain two important distinctions. Each individual input may have a solution without any winning finite-delay strategy. When a delay strategy exists for a fixed deterministic parity game, a constant amount of advance information suffices. The automaton in this application changes with $d$.

## What would count as unbounded growth?

Keep $u,v$ fixed with $uv\ne vu$. Two facts together would prove the claim for that pair.

1. For every depth $d$ some finite $k$ works.
2. For every fixed $k$ there is a depth at which it fails.

Once a window fails, it fails at every greater depth. Therefore the minimum finite lookahead would eventually exceed every bound. [`growing_iff`](../lean/SmallMachine1494LookaheadDepth.lean) proves this equivalence. The example above violates condition 1. The mere existence of some lift for each individual branch is weaker than condition 1. We have no proof that a full reader has to supply a uniform lookahead.

The [compactness theorem](../lean/SmallMachine1494LookaheadLimit.lean) also shows that if one $k$ works at every depth, the rules can be chosen consistently. Number every possible triple of past choices, visible choices and bit position. Take a diagonal limit of the rules for increasing depths. Any particular crossing only depends on finitely many entries, so it remains valid. This one rule may still need unbounded memory of the past.

## A global reduction to zero or one visible choice

Suppose one fixed $k$ works at every depth. Restrict the old tree to two new blocks

$$
U=u^k uv, \qquad V=u^k vu.
$$

They have equal length and are distinct. At each new cut the next $k$ old choices are known because both new blocks start with $u^k$. Thus the old rule can commit before it knows the new choice. This produces an online strategy on the smaller tree. A search requiring different **first** labels would miss this construction when $k>0$.

Conversely, start with distinct equal-length online blocks. Remove their longest common prefix from the front and put it at the end of each block. The new first labels differ. One visible choice suffices to determine the boundary at the shifted cut. The [formal block argument](../lean/SmallMachine1494LookaheadBlocks.lean) proves the following existence questions equivalent, with words and lengths allowed to change.

- Does any noncommuting pair work at all depths with some fixed lookahead?
- Does any distinct equal-length pair work at all depths with **zero** lookahead?
- Does any pair with different first labels work at all depths with **one** visible choice?

The simulation uses the standard grouping of moves in delay games. Its application here restricts the input tree, so these equivalences give no bound for a specified pair. A negative answer would establish condition 2 universally. Condition 1 would still need a witness to demonstrate actual growth.

## Replay

~~~sh
lake build --wfail SmallMachine1494LookaheadControl SmallMachine1494LookaheadLimit
for file in lean/SmallMachine1494Lookahead*.lean; do
  lake env leanchecker "$(basename "$file" .lean)" || exit 1
done
python3 -B experiments/rigidity1494/lookahead.py
python3 -B experiments/rigidity1494/lookahead_replay.py
~~~

The kernel checks the [local projection on packed sets](../lean/SmallMachine1494LookaheadRows.lean), the [predecessor operation](../lean/SmallMachine1494LookaheadPre.lean), the [iteration](../lean/SmallMachine1494LookaheadRounds.lean) and the [exact threshold](../lean/SmallMachine1494LookaheadControl.lean) with `decide +kernel`. The two Python replays are independent of the proof. One uses integer scans, the other builds projections recursively and packs the **windows** for each boundary. Both report the five-choice failure in round 20 and six-choice stabilization in round 16. The second replay reports window indices in ordinary binary order, so `11011` is index 27.
