# Can substitutions grow a branch of the 1494 record tree?

**Open.** We did not construct an infinite branch. We can now specify a candidate by **one infinite binary word**. If it works, it determines every scanner at every depth. The first two natural ways of directly substituting scanner words run into proofs of impossibility. Generating just the binary word leaves more freedom.

The [follow-up on variable lengths and neighboring letters](1494-context-rules.md) tests two broader families and proves that, under uniform recurrence, two different decoded rows cannot share arbitrarily long blocks even at different offsets.

The target is the [local extension equation](1494-productive.md#a-smaller-proof-obligation). Feed a zero bit through a word of scanners A, B, C in order. Call the new word $T(v)$ and the outgoing bit $e(v)$. We want a language containing B where, for each member $w$, some member $v$ satisfies

$$T(v)=Aw.$$

Starting at $w_1=B$ and choosing a child each time gives a branch. Conversely, the set of words of any such branch is a solution. A solution implies arbitrarily late width records, with the starting integer allowed to change. The existence of an infinite branch and the behavior of individual orbits remain unresolved.

## Generate the bits, recover the words

Write $E=e(w_1)e(w_2)\cdots$. The integer produced by scanning zero using $w_n$ has binary expansion consisting of the leading one followed by the first $n$ bits of $E$. Each extension appends a bit.

Here is the exact test on $E$. Start with row $R_0=E$. Positions in each row start at zero. For each row $R_j$ do the following.

1. Require zeros arbitrarily far to the right. For each position $i$, count consecutive ones starting at **$i+1$**, stopping at the next zero. Reduce modulo three and name the result $Q_j(i)$, with A, B, C standing for 0, 1, 2.
2. Form the input bit $I_j(i)$ by flipping $R_j(i)$ if $Q_j(i)$ is B or C and copying it otherwise.
3. Require $I_j(0)=0$. Require $Q_0(0)=B$, and $Q_j(0)\ne B$ for every $j>0$.
4. Delete the first bit of $I_j$ to obtain $R_{j+1}$.

If every row passes, construct the word at depth $n$ by reading a diagonal

$$w_n=Q_{n-1}(0)\ Q_{n-2}(1)\ \cdots\ Q_0(n-1).$$

[Lean](../lean/SmallMachine1494Stream.lean) checks necessity and sufficiency in `admissible_iff`, the resulting language in `Stream.language` and uniqueness in `Chain.rigid`. The test on **all** rows is an infinite condition. A finite prefix can refute a candidate. Passing a finite test is insufficient to accept one.

### Worked example

Take the first nine digits `110100101` of a candidate. The last known zero is at position 7, so we can determine the states at positions 0 through 6. The first state is B because position 1 begins a run of exactly one 1. Position 1 itself has state A because position 2 is zero.

```text
position       012345678
R0             110100101
Q0             BABAABA??
I0             0111011??
R1             111011??
Q1             CBA?????
I1             001?????
R2             01??????
```

The first two diagonals give B and CA. More digits are needed to determine the first state of row 2 by this decoding method. For example, the longer prefix `1101001010000001100010001` gives A there and the next diagonal is ABB. The question marks are essential. Assuming zero continuation would reject some possible completions.

### Why decoding works

The scanner emits the entering bit in A and flips it in B or C. An emitted zero resets the next state to A. An emitted one advances the state cyclically. The extension equation therefore determines the state at an earlier depth by counting subsequent ones to the next reset. At the left edge there is no preceding scanner, so its input must be zero. Except at the root, it must output the leading scanner A in $Aw$. Those are exactly the two checks in step 3.

There is a subtle issue with a putative row ending in all ones. The [branch theorem](1494-bounded-templates.md#4-the-terminal-digits-cannot-do-this) forbids finite labels on any tail of a branch that determine the preceding label and the appended digit. A row ending in a constant would admit a single such label. Carrying one more scanner state per deleted row would transport those labels back to $E$, a contradiction. This proves step 1 is necessary.

In fact, **no two rows can agree from any common cutoff onward**. Suppose rows $j$ and $j+d$ did, with $d>0$. Store a column of the $d$ intervening state and output pairs. It determines all $d$ previous states by the phase rule. Undoing the emissions gives the previous bits in rows $j+1$ through $j+d$. The assumed equality supplies the missing bit in row $j$. These finite labels are impossible by the same argument. See `Stream.no_labels`, `Stream.reset` and `Stream.distinct`. A recursive construction cannot close by simply revisiting a previous row.

## Two obstructions for direct substitutions

### One round per extension

Let $h$ replace each auxiliary letter by a fixed finite word in parallel and let $c$ replace each auxiliary letter by a fixed scanner word. Either substitution may erase letters. There is no seed $s$ for which $c(h^i(s))$ gives consecutive words on a branch, even on an arbitrarily late tail.

Each scanner word either copies or flips its entering bit. Record this one bit of information for the expanded image of each of the $q$ auxiliary letters. The next vector is a deterministic function of the current one, so its preperiod plus period is at most $2^q$. This would make the appended digits eventually periodic. [Lean proof](../lean/SmallMachine1494Substitution.lean), `periodic_digit` and `no_chain`. This specializes [Sprunger, Tune, Endrullis and Moss, Definition 21 and Lemma 22, p. 8](https://joerg.endrullis.de/assets/papers/streams-eigenvalues-2014.pdf#page=8).

The argument concerns observing the **last bit of each successive expanded word**. A single infinite fixed point read **letter by letter** can be aperiodic. That is why the stream search below is a different test.

### Scaling up several levels at once

Take any $d\ge2$ and a substitution $h$ on the visible scanner letters with $h(A)=A^d$. Even the three conditions $w_{id}=h(w_i)$ for $i=1,2,3$ are impossible along a branch. This holds already on a finite chain through depth $3d$, using just the root and the extension equation.

The first three words of a chain reaching depth four must be B, CA, ABB. Thus the words at the scaled depths would be $h(B)$, $h(C)A^d$, $A^d h(B)h(B)$. The first two force the lengths of $h(B),h(C)$ to be $d$. Projecting the first $2d$ letters of the third word back by $d$ levels leaves $h(C)$. Its height must be the height of $h(B)$ minus $d$, namely one. Hence $h(C)$ produces the integer 1.

The middle word would now have to produce width $2d+1$ by applying the raw scanner A to 1 exactly $d$ times. It starts $1,7,29,11$. The third step loses a bit and no subsequent step can gain more than two. For $d=2$, the last word is forced to be AACACA, with height four instead of seven. [Lean proof](../lean/SmallMachine1494Inflation.lean), `no_inflation`. This leaves open changes to the blank A, hidden letters and rules that depend on neighboring letters.

## Unordered substitution languages

**Written corollary.** Reordering generations or taking a finite union of fixed substitution orbits still cannot supply a solution. More precisely, no branch can be contained in a finite union of sets

$$\{c(h^i(s)): i\ge0\},$$

with a fixed finite alphabet, seed and two morphisms per set. This even allows erasure, omission of generations and extraneous words.

Here is the extra argument needed for the change of quantifiers. Background on growth before the output morphism is in [Cassaigne, Mauduit and Nicolas, Theorems 1–2, p. 2](https://arxiv.org/pdf/0804.1327#page=2). For powers and letter incidence see [Durand, Proposition 3.3 and Corollary 3.4](https://www.numdam.org/item/10.1051/ita/2013035.pdf#page=5). We need a statement about gaps **after** the coding, so we give the elementary argument.

1. Draw an edge from $a$ to each letter of $h(a)$. Choose $p$ divisible by every simple cycle length, or 1 if there are none. Split the seeds into $h^r(s)$ for $0\le r<p$ and iterate $g=h^p$. Every cyclic letter now occurs in its own image. The other letters form an acyclic graph among themselves.
2. Write $W_i(a)=c(g^i(a))$ and $F_i(a)=|W_i(a)|$. On a cyclic letter, $g(a)=uav$, so $F_i(a)$ is nondecreasing. By induction on the acyclic part, every other length is eventually nondecreasing. On a cyclic letter the successive difference is $F_i(u)+F_i(v)$, eventually constant or tending to infinity. The same dichotomy follows by addition on the acyclic part and on the seed.
3. For every letter of bounded coded length, its $g$-image contains only letters of bounded coded length. Otherwise that letter's lengths would also be unbounded. The tuple of their coded words therefore evolves deterministically on a finite set and is eventually periodic. If a cyclic letter has bounded differences, both $u$ and $v$ above consist of bounded-length letters. Its word grows by wrapping eventually periodic left and right words around it. Grouping a full period at a time gives a fixed list of blocks with variable repeat counts, up to finitely many end pieces. Concatenation gives the same conclusion for the other bounded-difference letters and seeds. These are [bounded languages](1494-bounded-templates.md).
4. Suppose $M$ residue families have differences tending to infinity. Each covers at most one length in every sufficiently late interval of $M+1$ consecutive lengths. Thus a branch covered by the union has, within $M$ steps ahead of each late word, a member from the bounded families. Recover the missing words by at most $M$ parent steps. Each pass at most doubles each stretch's period, because two identical blocks restore the entering bit. Deleting the first letter leaves periodic stretches, allowing finitely many residual pieces. The whole late branch then lies in a bounded language, contradicting the [template obstruction](1494-bounded-templates.md).

This last result uses the written part of the template argument. It does not rule out choosing different substitutions at successive stages, or interleaving arbitrarily many intermediate words between the generated words.

## Testing fixed points for the appended bits

[Python search](../experiments/SmallMachine1494StreamSearch.py). A uniform substitution replaces every hidden letter by $k$ letters. Start at letter 0, require its image to begin in 0, and give each hidden letter a visible bit. The expansions nest, defining an infinite word. We tested both $E$ and $1E$ because changing the origin can change the number of hidden letters. For background see [Charlier, Kärki and Rigo, p. 23](https://www.numdam.org/item/10.5802/acirm.5.pdf#page=2).

At depth 25, closure under both input bits gives 502,391 reachable scanner strings, 587 nodes and 96 different terminal prefixes. Every infinite solution passes through this list. Name the hidden letters in order of first appearance. In position $kn+r$ the hidden letter must be the $r$-th letter in the image of the letter at position $n$. This forces the order in which table entries are first used. At a new entry, try all previous letters and one new letter of either color. Reject partial tables as soon as they disagree with all 96 prefixes. Complete all remaining reachable entries. Counts are for colored tables up to renaming, so several tables may give the same stream.

| Length $k$ | Maximum letters | Output | Tables passing prefix | Input bit fails | Phase fails | Repeated block fails | Unresolved |
|---:|---:|:---:|---:|---:|---:|---:|---:|
| 2 | 8 | $E$ | 259,537 | 123,611 | 135,897 | 29 | 0 |
| 2 | 8 | $1E$ | 70,073 | 57,069 | 13,003 | 1 | 0 |
| 3 | 5 | $E$ | 2,631 | 760 | 1,871 | 0 | 0 |
| 3 | 5 | $1E$ | 9,612 | 4,594 | 5,018 | 0 | 0 |

We checked the stream through at most 640 digits of $E$. Only the 30 remaining tables went to the repeated-block test. All rejections have finite witnesses. Thus in these conventions **at least nine hidden letters for length two, or six for length three**, would be necessary. These are computational lower bounds. The enumeration is outside Lean.

### The candidate rejected at digit 559

The following length-two substitution makes it through the finite decoding screen.

```text
hidden letter   0   1   2   3   4   5   6   7
image          01  23  42  56  72  42  27  72
visible bit     1   1   0   1   0   1   0   1
```

Ten rounds from 0 give 1,024 letters. Read the first 559 visible bits and put a one in front. The resulting string consists of

```text
11101001010000001100010001000001   (32 high bits)
010001000100                        (44 consecutive copies)
```

The [repeated-block bound](1494-record-tree.md#why-a-fixed-repeated-ending-fails) requires strictly fewer than $32+12=44$ copies. [Lean checks this example directly](../lean/SmallMachine1494StreamExample.lean), including the substitution expansion and the violation. This is an exclusion of a proposed stream. It does not exhibit a new record or prove the existence of a branch through depth 558.

## Testing square substitutions

The [second diagnostic](../experiments/SmallMachine1494Tiles.py) considers a hidden array indexed by $(n,j)$ with $n$ the depth and $j$ the distance from the right end. At $j\ge n$ the visible symbol is A, or (A,0) when showing the outgoing bit too. Those positions include row zero. Each hidden letter expands into a $k$ by $k$ square, with a fixed letter-to-letter visible coding.

If two hidden letters agree, their visible descendants must agree at every common position of all their expanded squares. For each of the 587 possible depth-25 histories, collect the visible observations in order of scale, row and column, including partial squares. The observed domains are nested prefixes in this order. Distinct signatures maximal under prefix inclusion conflict at some known position. Count them, then minimize over histories.

| Square | Scanner states alone | States and outgoing bits |
|:---:|---:|---:|
| 2 by 2 | ≥32 letters | ≥40 letters |
| 3 by 3 | ≥26 letters | ≥29 letters |

These computational bounds use the stated coordinates and exterior. Changing either requires a fresh check. No lower bound here is a claim about general proof complexity.

## Verification and stopping point

We stopped after exhausting the specified stream budgets and testing the two square scales. Larger substitutions, nonuniform fixed points and variable schedules remain possible. No claim of originality is made for the general substitution machinery.

```sh
python3 -B experiments/SmallMachine1494StreamSearch.py
python3 -B experiments/SmallMachine1494Tiles.py
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine1494Substitution SmallMachine1494Inflation \
  SmallMachine1494Stream SmallMachine1494StreamExample
```
