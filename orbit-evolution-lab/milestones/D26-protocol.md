# D2.6 · Frozen calibration protocol

**Question.** Can a rule learned from some transition tables supply measurements that make proofs possible on other tables? Can it outperform taking the difference between the two register updates directly?

[Claude's review](https://github.com/smangano/numlogic/commit/4703cd1) suggested moving the learning problem to what we measure. The [previous comparison](D25c-houdini.md) exhausted an adequate vocabulary, and a single hand-written threshold removed the need for a helper on three machines. This pilot tests transfer within a planted family. The stronger controls below are deliberate, particularly because the first four rules selected on A resemble a familiar operation.

## Split and releases

1. Use the [generator](../oel/d26gen.py) with seeds 260100 and 260101. Take the first 20 qualifying tables per direction, in order. Require both states reachable, distinct [table families](../oel/d25bgen.py) within each panel, an even final hex digit of that family digest on A and an odd one on B. The family key ignores constants, permutes the two rows of a state, and identifies state relabelling and coordinate reflection. This is a check on reuse, not a complete test of semantic equivalence.
2. Plant a single supporting halfspace `P = aL+bR ≥ d` alongside `G = R−L ≥ 0`. Before reflection, A uses (1,1), (1,3), (3,1), (3,4), (4,3). B uses (2,1), (1,4), (4,1), (2,3), (3,2). Reflection sends (L,R) to (−R,−L) and (a,b) to (−b,−a). The first direction on each side has an old slope with a new bound. Generate rows of the form

   ```text
   L′ = tL + jG + c
   G′ = w(P−d) + zG + e
   P′−d = (t+bw)(P−d) + ((a+b)j−bt+bz)G + (t−1)d+(a+b)c+be
   ```

   Choose nonnegative coefficients for the last two expressions in the basis (P−d, G, 1). Check each supplied proof in Lean on **all finite words**, which includes lengths through 16. Some rows expose P directly in G′. The direct control measures how much this helps.
3. Admit a table only if the old grammar provably fails by the [finite check](../oel/d26base.py) below. Expansion performance has no role in selecting either panel. Abort on an unfilled quota or failed reference check.
4. Learn from A's tables only. Freeze the [training report](../examples/d2/d26-train.json) and comparison code in Git before generating B. Canonical JSON SHA-256 of the report is `e3f97624151a8cad1c970c0b7ac37ddac6b33b903dec3284b2ad73ea1c384fbf`. Reconstruct A before comparing. Search sees the table and frozen rules only. Reference solutions and witnesses are held back from proposal and proof search.

## What the witnesses rule out

For each of the 16 updates of H, take the 31 states reached on words through length four, including the empty word. Every atom of any inductive conjunction must hold there. Find a point satisfying the goal and **all** such atoms, together with a one- or two-bit continuation that breaks the goal. A valid invariant must accept the point and preserve the goal along its continuation, a contradiction. This covers every number of clauses, as well as the 528 visible atoms alone. It suffices to find one point per helper. It need not be reachable. An independent Python pass retraces the prefixes and checks all 1,650 atoms per helper without the search's mask reductions.

The exclusion applies to the D2.4 **search grammar**, with one shared H and a conjunction implying the goal by including it. It does not extend to arbitrary disjunctions, a different helper update or the wider input format of the Lean checker.

## Learning and comparison

The [learner](../oel/d26rules.py) sees ten pairs of coefficients, the two coordinate projections and both register updates for each of four rows. Ignore constants. Enumerate 325 recipes `v_i + k v_j` for `−2 ≤ k ≤ 2` after removing repeated syntax. Divide by the positive gcd. Skip zero, coefficients outside ±4 and inadmissible bounds. Propose the minimum observed over the 31 prefixes capped at 8. Skip bounds below −8 and old atoms. For training only, count a hit when the halfspace with the goal passes a sufficient inductiveness test over the reals. Decompose each successor inequality into nonnegative multiples of the two premises and a nonnegative constant. Decline parallel directions. Greedily maximize new training hits within the four slots per table. Break ties by total hits, then multiplier magnitude and indices. Stop at no gain or 16 rules. No training answer keys or solver calls enter this selection.

Start all expansions with the 528 visible atoms. Add **four distinct global inequalities** with primitive coefficients of magnitude at most four and bounds −8 through 8. Reject old atoms and those failing on any of the 31 prefixes. A tight proposal uses the capped observed minimum. Use a deterministic random stream per table and method. Each random method gets one draw of four without replacement.

| Policy | Proposal order |
|---|---|
| learned | Frozen recipes, skipping unusable and duplicate offers |
| random | Uniform permutation of all eligible new atoms |
| ordered | Increasing `abs(a)+abs(b)+abs(d)`, then lexicographic |
| tight_random | Uniform permutation of eligible tight atoms |
| tight_ordered | Same size order restricted to tight atoms |
| threshold | Only old directions with wider constants. Prefer tight offers, then strongest eligible per direction, then size order |
| preimage | Tight offers from the four directions of `R′−L′` in row order. Use slopes only, so the fitted bound can differ from the literal preimage bound |

Fill any remaining slots in tight size order then full size order. Threshold must stay within its own vocabulary. Keep the provenance of each offer. Report the unexpanded base separately at zero by construction.

Use the [same Houdini loop](../oel/d25c.py) for all expansions. Prune atoms falsified by mandatory prefixes. Check the common finite obstruction again on the visible bank. If needed, ask Z3 to eliminate atoms violated on genuine integer transitions, then search for an inductive subset of size one, two or three beyond the goal. Each policy gets the same cap of **32 preservation questions per table**, including reduction. One question takes one Z3 invocation for UNSAT, two for SAT including model extraction. Record actual counts and stop early when decided. Credit only Lean-replayed proofs. Report closed banks without a short proof and budget exhaustion as inconclusive. An invalid solver answer or failed Lean check aborts the run.

**Stop after 100 held-out machines.** Compare paired wins and losses. Report Claude's original threshold of ten net extra proofs over each of random and ordered. Require **ten net extra proofs over every control** for a recommendation to advance. No changes to the library, controls or quotas after inspecting B. No scanner trial in D2.6. This is an engineering calibration with a shared construction and single random draws. A positive result alone would not establish open-ended discovery.
