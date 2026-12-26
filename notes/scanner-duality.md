# What a scanner's column words reveal about its cycles

26 December 2026 · [General theorem](../lean/ScannerDuality.lean) · [Converse](../lean/ScannerDualityPairs.lean) · [Exchange and count](../lean/ScannerDualityExchange.lean)

**Reading a computation down columns preserves every cycle and its least period.** It also converts escape of a nonnegative integer into unbounded growth of the length of a word. For machines 315 and 321 this gives a common explanation of the two cycle counts. The only difference between the tables is one emitted bit.

## Two ways to read the same computation

Read an integer in binary from the low end with zeros forever after its last bit. A scanner in state $q$ reads a bit, emits a bit and changes state. Write $S_q$ for its action on the whole stream. Assume a finite set of states and assume **each of the states used sends every eventually zero stream to an eventually zero stream**. Restrict the table to reachable states if necessary. In Lean, `Scanner.law` requires the one-bit recursion for a natural-valued scan even at input zero. This allows a start state $A$ with $S_A(0)\ne 0$.

* **Rows.** One tick scans from $A$ and deletes the low emitted bit, so $F(x)=\lfloor S_A(x)/2\rfloor$.
* **Decoding.** Given a word $w$ of scanner states, apply their scans in order to zero to get $V(w)$. Its row is $r(w)=\lfloor V(w)/2\rfloor$.
* **Columns.** Start with bit zero and visit the letters of $w$ in order. At each letter write the next state in its place and pass the emitted bit to the next letter. Append a fresh $A$. Remove leading letters $q$ for as long as $S_q(0)=0$. This gives $\Psi(w)$.

The local exchange of letters and states is the usual Mealy dual. The fresh letter and the deletion and trimming rules specify the boundary of this computation. The inverse of an invertible scanner is a separate construction. Nothing here requires inversion.

## Why the correspondence is exact

After one column each old prefix has half its old value, rounded down. The new $A$ sees $r(w)$. Removing a leading letter that sends zero to zero changes no later input. Consequently

$$
r(\Psi(w))=F(r(w)).
$$

This identity alone allows two different word cycles to decode to the same integer cycle. What rules that out is **eventual merging**. Each old prefix has finite value, so after enough halvings they all have value zero. Every surviving letter then comes from the fresh scanners driven by the bits of the old row. Two words decoding to the same row eventually agree. Two periodic words that eventually agree must already agree, since we can advance by a common multiple of their periods.

For existence, start with the word $[A]$ and feed $t$ bits of $x$ from the low end, appending a fresh $A$ at every step. For $x<2^t$, the resulting word decodes to **$F^{t+1}(x)$**. The last fresh scanner accounts for the extra tick. If $x$ has period $p$, choose $t+1$ a sufficiently large multiple of $p$. The column and its $p$-step successor have equal rows and eventually merge. Advance by a multiple of $p$ past that merger to obtain a periodic word over $x$. Every return time agrees in both descriptions by uniqueness.

For escape we use the strong definition that **eventually every later value exceeds any prescribed bound**. A deterministic integer orbit escapes exactly when it never repeats. Indeed, visiting a finite interval infinitely often forces a repeated value. A repeated row forces a repeated word by merging. Conversely a word orbit of bounded length has only finitely many possible words. Thus

$$
F^j(r(w))\longrightarrow+\infty
\quad\Longleftrightarrow\quad
\sup_j |\Psi^j(w)|=\infty.
$$

`escape_column_iff` covers an arbitrary seed by consuming its input bits first. There is no requirement that the seed itself be a decoded row. There is also no requirement of monotone growth.

## The missing converse for 315 and 321

The [two scanner tables](315-321-review.md#same-transitions-one-changed-emission) have states $A,B,C$ numbered $0,1,2$. Each entry is the next state and the emitted bit.

| Current state | Input 0 | Input 1 |
|---|---|---|
| A | B, 1 | C, **0 on 315, 1 on 321** |
| B | B, 0 | A, 1 |
| C | A, 0 | A, 0 |

The word $[A]$ is fixed and decodes to zero. Every **positive** periodic word has the form

$$
W(u)=A\,u_1\,A\,u_2\,A\cdots u_m\,A,\qquad u_i\in\{B,C\},\quad m\ge 1.
$$

Here is why there are no other shapes.

1. A positive periodic integer cannot be divisible by four. For 315 we use the [ten-bit rank and low-digit argument](../lean/SmallMachine315Projection.lean). For 321 we use [contraction of runs of zeros](../lean/SmallMachine321Runs.lean). These inputs to the proof contain no cycle counts.
2. Go back three steps on the word cycle. The first step appends a fresh $A$. In the next two steps that letter reads the two low bits of the earlier row. At least one is a one by step 1. Each of the three possible bit pairs sends $A$ back to $A$. The next two fresh letters supply a $B$ or $C$, then an $A$. The resulting suffix $ABA$ or $ACA$ survives trimming because $S_A(0)\ne0$.
3. Delete the last two letters. On this orbit deletion commutes with a column step. The shorter step has the same prefix, followed by a fresh $A$. In the full step the third letter from the end had to be $A$ by step 2, so trimming leaves exactly the same prefix in both cases. This works at every phase, hence the shortened word is periodic.
4. Repeat on strictly shorter periodic words until reaching $[A]$. Restoring the deleted pairs gives exactly the claimed shape.

This proves `Pairs.shape`. The argument uses a restriction on the low two bits of periodic **integers**. The word argument is independent of the existing full integer classifications, but it still needs that restriction.

## Where the single changed emission matters

Reading the leading $A$ on zero emits one and writes a silent $B$ which is stripped. The next $B$ must receive one to write $A$. A $C$ writes $A$ on either input. In 321 each separating $A$ restores the carry to one, so every choice string is exchanged with its complement. On 315 a $B$ followed by its separating $A$ leaves carry zero. A second consecutive $B$ in the **choice string** would then write $B$ in a required $A$ position. Thus $BB$ is forbidden in one direction. On the return trip the complementary choices forbid $CC$ as well. Alternation is necessary and sufficient.

For example, on 321 the word $ABABA$ becomes $ACACA$. On 315 the same word becomes $ACBBA$, so it cannot be periodic. Both machines exchange $ABACA$ and $ACABA$. The row values differ because decoding uses the machine's own emissions.

| Machine | Periodic pair of words | Decoded pair in decimal |
|---|---|---|
| 315 | ABACA ↔ ACABA | 9 ↔ 14 |
| 321 | ABACA ↔ ACABA | 11 ↔ 14 |
| 321 | ABABA ↔ ACACA | 10 ↔ 15 |

After two steps a periodic word has returned to itself. Exactly two fresh letters occupy the end, and the older part has had its stack value divided by four. Thus deleting the final pair divides the row by four, rounded down (`row_chop`). Induction gives $4^{m-1}\le r(W(u))<4^m$ for $m$ choices.

Select the member starting with choice $B$ in each complementary pair. There is **one** cycle per positive base-four length on 315 and **$2^{m-1}$** on 321. In Lean, `rows_count` counts distinct representatives, `switch` proves the two lists are disjoint and exchanged with least period two, and `coverage` proves they cover exactly the periodic integers in the stated interval. The argument recovers the [315](315-independent.md) and [321](321-zero-runs.md) counts. Their earlier proofs of entry from arbitrary seeds are separate.

## Scope and sources

The [1494 word argument](1494-word-stays.md) was the special case. [Claude's review](https://github.com/smangano/numlogic/commit/888c57dd0ed274cd479eb603ad8ceb26690b450d) supplied the general merging argument and identified the missing converse. The result here is a formalization and a common derivation of the counts. We make no priority claim.

[Akhavi et al., §2.1 and Proposition 2.7](https://arxiv.org/pdf/1105.4725#page=3) describe dualization and the relation between finiteness of the generated semigroups. [D’Angeli et al., Theorem 3.12](https://arxiv.org/pdf/1903.00222#page=13) relate powers of an element to a dual orbit on an infinite periodic word. Here the objects are finite changing-length words, with a new scanner and a trim at every step. The claim concerns exact return times and escape for the shifted integer map.

## Replay

From the repository root with its pinned Lean toolchain, run

```sh
lake build --wfail ScannerDuality ScannerDualityPairs ScannerDualityExchange
for mod in ScannerDuality ScannerDualityPairs ScannerDualityExchange; do
  lake env leanchecker "$mod" || exit 1
done
lake env lean --stdin <<'LEAN'
import ScannerDualityExchange
open ScannerDuality
#print axioms Scanner.merge_iff
#print axioms Scanner.cycles
#print axioms Scanner.least_iff
#print axioms Scanner.escape_iff
#print axioms Scanner.escape_column_iff
#print axioms escape_code
#print axioms Pairs.shape
#print axioms Pairs.classification
#print axioms Pairs.positive_iff
#print axioms Pairs.row_chop
#print axioms Pairs.rows_count
#print axioms Pairs.switch
#print axioms Pairs.coverage
#print axioms Pairs.examples
LEAN
```

All fourteen checks use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The new modules contain no admitted proofs or native decision axioms.
