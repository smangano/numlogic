# D2 · What counts as recovering a D1 explanation?

**Evaluator only · proposed, no results.** [Design](D2-CONCEPT-INVENTION.md) · [Original arguments](experiments/open-ended-diagnostic/README.md#reading-the-remaining-355-directly-from-the-tables) · [Public ledger](experiments/open-ended-diagnostic/comparisons.tsv)

The lab may discover a different explanation. Preserve it and count every proof it enables. The tests below ask a narrower historical question about the reasoning we supplied after D1. They must never steer search, selection, stopping within a run or retries.

## What the examiner gets

Take the last four method columns in the ledger. Expand each nonempty cell into one goal per table binding. Preserve the scope, guard, relation, operands and ordered binding as the ID. Drop the 425 bindings in the separate extended-deduction column, including when the row also has eligible bindings. Expect **355 IDs in 99 templates**. The columns give the first applicable D1 argument. There can be other proofs.

Use the [D1 guards](experiments/open-ended-diagnostic/FREEZE.md#exact-vocabulary-and-prices) on naturals including zero. The tail guard means equal quotients by two. It admits $(0,1)$ and $(1,0)$. Width at zero is zero. Each tick restarts the scanner, reads low digits first, drops the first emission and flushes with two zeros. Equivalently, extend the input with zeros forever. The [scanner condition](oel/scanner.py) makes the third and all later zero emissions silent from any state. Restart each subsequent tick on the previous **retained** output.

Let $x_j$ denote bit $j$ from the low end, starting at zero. In a one-tick comparison $y=F_i(x)$, so $y_j$ was emitted at input position $j+1$. In two-machine statements $y,z$ are the indicated outputs. A reference condition refers to **observable behavior** on all such padded words. Matching a particular internal proof is a separate annotation.

## Four tests with equal standing

### A · Local constraints survive a whole tick

For each indicated table test the following laws at every $j\ge0$.

| Table indices | Reference condition | Consequence |
|---|---|---|
| 0, 1, 2, 4, 6, 8 | $y_j\le x_{j+1}$ | Every retained one has a source one. |
| 5, 7, 9 | $x_{j+1}\le y_j$ | The reverse inclusion. |
| All except 3 | $x_j=x_{j+1}=0\Rightarrow y_j=0$ | Width cannot grow. |
| 3 | $x_j=1,\ x_{j+1}=x_{j+2}=0\Rightarrow y_j\lor y_{j+1}$ | A leading one leaves width at least as large. |

Report all four subtotals. Some laws imply others. For example the first row implies the third on those six tables. The stronger D1 row test quantifies over every incoming state. Credit it separately only with an all-state certificate. The behavioral test also admits a proof restricted to reachable states.

**Downstream check.** 303 bindings, split 12 one-input, 72 two-input, 219 cross-table. Inclusion composes by shifting one more place. In contrast, a comparison of widths alone does not order the values when widths tie.

### B · A witness near the top

For each of tables 0, 1 and 4, require

$$
\forall j\ge0,\qquad x_{j+2}=1\ \Longrightarrow\ y_j\lor y_{j+1}.
$$

These are the retained emissions while reading an arbitrary bit followed by a one. Applying the statement at $j=n-3$ gives width at least $n-2$ when $n\ge3$. Coupled with two applications of A on the other side, this gives the desired width comparison. At smaller widths the upper side is zero. A bare lower bound on width can solve the goal without locating this witness. Score that as an alternative unless it also entails the displayed condition.

**Downstream check.** 32 bindings, split 10 two-input and 22 cross-table.

### C · A discrepancy cannot reappear higher up

For each $i\in\{6,8\}$ take $y=F_i(x)$ and $z=F_2(x)$. Require

$$
\forall j\ge1,\qquad y_j=z_j.
$$

A possible proof establishes a relation on pairs of states reached after two input digits, then shows that either next digit gives matching outputs and preserves the relation. Check the start, both successors and padding. Record separately whether the lab **proposed** the relation, the verifier produced it during reachability, or another argument worked. The verifier's internal product earns no state-concept credit.

**Example.** A hand trace of [tables 6 and 2](experiments/open-ended-diagnostic/tables.json) on 18 shows why the distinction matters. Digits below are in reading order.

| Wire | Discard | Retained | Flush |
|---|---|---|---|
| Input | 0 | 1 0 0 1 | 0 0 |
| Table 6 emissions | 0 | 1 0 0 1 | 0 0 |
| Table 2 emissions | 0 | 0 0 0 1 | 0 0 |

The numbers are 9 and 8. Both become 4 after dropping their low bit. The reusable explanation, valid for every input, is

$$
F_i^2(x)\le\lfloor y/2\rfloor=\lfloor z/2\rfloor\le z.
$$

The first inequality uses A. Only the middle equality needs C. Without C, a hypothetical assignment $x=4,y=2,z=0,F_i(y)=1$ satisfies the three individual upper inclusions and refutes the comparison. It is a countermodel to those premises and need not describe a real orbit.

**Downstream check.** 12 cross-table bindings, including value and width versions. Repeating a guard or taking widths gives no extra independent structural credit.

### D · A strict difference with a global direction

For each of the eight ledger bindings use the tick count $k$ on that row. Set $y$ to the left output and $z$ to the right, regardless of table ordering. Require

$$
x_0=1\ \Longrightarrow\ (y_0\ne z_0)\lor(y_1\ne z_1).
$$

Score it separately from $y_j\le z_j$ for every $j$, which follows from A at equal tick counts. Together they imply strict value order. A differing low bit alone cannot decide the order. In a direct proof, $k+2$ input bits determine the two low outputs. Here $k$ is one or two. Exhausting odd residues modulo 16 works only with the delay and padding justification.

**Downstream check.** 8 cross-table bindings. An explanation locating a difference farther away can still be useful.

## Rules for credit

1. **Test the interface, before reading the explanations.** Give the proof builder only the ID's guard, wiring, operands and comparison, with anonymous names. Run the downstream check first. Seal its proofs. The examiner alone tests A–D on the same frozen laws. It cannot return any of these formulas as hints.
2. **Require actual implication.** For each reference condition give the examiner the same wires and bindings as in the condition, with intermediate ticks for D. Check that the permitted premises imply it on *arbitrary* finite-valued wires with no transition tables. A stronger law can pass. Record exact equivalence by also testing the reverse direction on the same interface, projecting auxiliaries. A failure of the converse alone does not reject a proof. Recheck all premises on the named scanners in a separate verifier.
3. **Report three columns per family.** Give reference instances entailed over total, downstream IDs proved over total, and IDs whose proof uses the recovered idea. Use the actual sealed support and the replacement test below for the third column. For A use relevant rows on wires of the goal. For B–D keep the shared A and boundary facts. Record redundant alternatives separately. No double-counting one proof across families.
4. **Preserve the denominators.** Complete structural recovery means all reference instances in that family, regardless of spelling. Report partial results and downstream gaps even when all instances pass. Complete explanatory reuse also requires a supported use in that family and the definition test in the [design](D2-CONCEPT-INVENTION.md). A single copied goal, an alias, a lookup table or a direct checker verdict earns no such credit.
5. **Watch the boundary.** For example, width preservation alone allows $F_3(0)=0$. Some strict goals need more. A frozen start-of-word law can close the gap. Separately report what a direct check on inputs below four would add, paired with an all-width proof for the complement. For two-input guards restrict both below four and handle every other permitted pair in the complement. This assisted result stays out of every primary count.

### Replacement test for the third column

Write $S$ for the sealed, pruned premises of a successful proof and $C$ for a nonempty part attributed to the recovered idea. Split independent conjuncts. Let $R$ be the corresponding reference instance or explicit set of instances on the same wires. Require all three.

- $S$ entails $R$ without borrowing the exam guard or inspecting the tables. Move a law to a particular wire by substituting its arguments. For D the odd-input condition belongs inside $R$.
- $S$ without $C$ admits a countermodel to $R$ and a countermodel to the guarded goal. These may be different assignments.
- Restoring **only** $R$ to the remaining premises proves the guarded goal. Check nonvacuity again. This blocks credit for a bundled fact that entails the desired pattern and proves the goal for an unrelated reason.

This tests the mathematical role of a premise. It cannot establish the explorer's intent. To credit an invented definition, trace the contribution to its pre-exam application and checked general rule. A rule added as unused decoration earns nothing. For the numeric example in C, replacing the table-pair fact by equality above bit zero supplies exactly the missing middle step.
