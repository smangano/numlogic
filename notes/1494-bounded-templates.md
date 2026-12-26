# Why a bounded family of repeated blocks cannot supply a branch on 1494

**[Written argument with a Lean-checked final step](1494-productive.md#why-fixed-templates-fail).** Suppose we try to extend [a record-tree node](1494-record-tree.md#the-finite-test) indefinitely by changing the repeat counts in a fixed list of blocks. This fails even if we can choose several counts independently, change the template among finitely many alternatives at each step, or impose arbitrary extra rules on the counts.

A language of scanner words is **bounded** in the sense of formal language theory if it is contained in

$$v_1^*v_2^*\cdots v_r^*$$

for fixed nonempty words $v_i$. The lengths of the resulting words may be unbounded. This definition allows finitely many templates by concatenating their block lists and setting unused exponents to zero. Fixed intervening strings can be included as blocks used once.

> **Theorem.** No infinite branch of the 1494 record tree has all its sufficiently late words in a bounded language. In particular, no nonempty bounded class of nodes has the property that each member has a child in the class.

The second assertion follows by choosing one such child at every step. The theorem makes no assumption about the complexity of that choice.

## 1. What one column does

Write $A,B,C$ for the three states. Words run in time order. For a word $v$, feed an initially zero bit through its successive states. Call the list of outgoing states $T(v)$ and the final bit $e(v)$. If the current letter is $q$, the bit flips exactly when $q\ne A$. After this update a zero bit sends $A$ to the next column and a one bit sends the cyclic successor of $q$.

Let $Y(v)$ be the unshifted integer obtained by applying all scanners of $v$ to zero in order, and let $H(v)$ be its binary width, with $H(\varnothing)=0$. The low-bit decomposition gives

$$Y(v)=2Y(T(v))+e(v),\qquad Y(Aw)=Y(w).$$

The first identity is [stack_step](../lean/SmallMachineGrowth.lean) at zero. For a node $w$ of length $n$, the two height conditions are $H(w)=n+1$ and $H(w_{1:i})\le i$ for every proper prefix, where $w_{1:i}$ means the first $i$ letters. A child $v$ satisfies $T(v)=Aw$. Thus the binary digits of $Y(v)$, read from the top, are those of $Y(w)$ followed by $e(v)$.

## 2. Breaks in periodicity persist at the same distance from the right

Suppose there were a branch with words $w_n$ of length $n$, for all $n$ sufficiently large, lying in the displayed bounded language. Put $D=\operatorname{lcm}(|v_1|,\ldots,|v_r|)$ and $W=3rD$. Every $w_n$ is a concatenation of at most $r$ stretches of period $D$. A stretch has period $D$ when letters at distance $D$ agree wherever both positions lie in the stretch.

Mark each length-$W$ window lacking period $D$. Record its position by the number of letters **after** the window. There are at most $(r-1)(W-1)$ marked positions in any word, since every marked window must cross a boundary between stretches.

**Every marked position of a parent is marked in its child.** Indeed, align the parent with the last $n$ letters of $T(w_{n+1})=Aw_n$. Consider the corresponding window of the child. If it has period $D$, feeding the bit through it produces a window of period $2D$. Each complete block of length $D$ acts on the bit by the same permutation of two values, and two such actions cancel. This holds for either entering bit.

In the parent the output window contains a contiguous stretch of at least $3D$ letters having period $D$, because at most $r$ stretches cover the $W$ letters. On that stretch there are $2D$ consecutive comparisons of letters at distance $D$ that agree. This covers all residues modulo $2D$, so the entire output window has period $D$. This proves the claim by contraposition.

The finite sets of marked positions therefore increase by inclusion and have bounded cardinality. Eventually they are identical. Choose a fixed tail length $C$ larger than every remaining marked position, taking $C=0$ for an empty set. In every sufficiently late word the prefix of length $n-C$ has period $D$. Indeed all its windows of length $W$ have this period, and once the prefix has length at least $W$, each pair of positions at distance $D$ lies in one such window.

## 3. A finite description of the child determines its parent

A late word now has the form

$$w_n=\operatorname{pref}_{n-C}(P^\infty)\,s,\qquad |P|=D,\quad |s|=C.$$

Record just $(P,s,n\bmod 2D)$. There are finitely many such triples. Once $n-C\ge D+1$, the triple of a child of length $n$ determines both its parent's triple and its own bit $e(w_n)$.

- The first $D$ parent letters are output letters $2$ through $D+1$ of the child, using positions starting at one. The child's periodic prefix already determines these.
- The bit entering the last $C$ letters depends only on $P$ and $n-C\bmod 2D$, since every two complete copies of $P$ leave the bit unchanged. Feeding the known tail $s$ now gives the parent's last $C$ letters and the child's final bit.
- Decrement the length residue modulo $2D$.

Although a parent may have choices of child, the triples on this infinite branch must eventually repeat periodically. Retain the triples that occur infinitely often. Beyond some depth these are the only triples present. The map from a child's triple to its parent's triple takes this finite set onto itself, since each recurring parent has a recurring child among finitely many possibilities. Hence the map is a permutation there. Its inverse determines all successive triples on the remaining branch.

The appended bits $e(w_n)$ are therefore eventually periodic. By Section 1 the integers $Y(w_n)$ are successive prefixes of a single eventually periodic binary string read from the top.

## 4. The terminal digits cannot do this

[Lean checks this obstruction](../lean/SmallMachine1494Branch.lean). The theorem `realize` produces an actual shifted record whose top digits are exactly $Y(w)$. Thus `node_blocks` and `node_marker` transfer the bounds on high digits of shifted records to nodes. The theorem `no_period` excludes an eventual period, and `no_modes` rules out finite labels determining both the preceding label and the appended bit. Taking the triples of Section 3 as the labels gives a contradiction.

Here is a second, direct version of the [repeated-block argument](../lean/SmallMachine1494RecordBlocks.lean) for unshifted scans, allowing the entering state of every scan to be arbitrary. It needs only the height conditions.

Suppose after $d$ fixed high digits we see arbitrarily many copies of the same nonzero block of length $m$. Group three periods into one if necessary so that $3$ divides $m$. When decoding the output of a single scan from the low end, a zero sets the state to $A$, and a one advances it cyclically. The map on states defined by the block is constant if it contains a zero, and is the identity otherwise. Thus after the lowest copy, all higher copies start and end in the same state. They decode to identical input blocks, each nonzero. An all-zero input block of length at least three ends in state $A$ from any entering state, so a closed pass on all zeros could only have started in $A$ and emitted all zeros.

Undo one scan. We lose at most the lowest copy and keep the same upper edge in absolute bit positions. Undo $j=d+m$ scans on a long enough word of length $n$ with at least $j+1$ copies. The surviving highest copy still contains a one among the positions whose original depths from the top are $d$ through $d+m-1$. Since the final height was $n+1$, the earlier height must be at least $n+2-d-m$. Yet the prefix of $n-j$ scans was required to have height at most $n-j$. This is impossible.

If the periodic tail is all zeros, take the last one, at depth $d$ from the top. Undoing a scan preserves that one and all but at most the lowest of the zeros immediately below it, since the first zero encountered in the output resets the state. Undo $d+1$ scans with sufficiently many zeros available. The one is still present at absolute bit position $n-d$ (numbering from zero), again violating the prefix bound. This completes the proof.

## Consequences and limits

For **regular** languages of polynomial growth, the fixed-block decomposition follows from [Krieger, Rampersad and Shallit, proof of Theorem 5, equation (1), p. 4](https://arxiv.org/pdf/0711.4990#page=4). Their [Theorem 1](https://arxiv.org/pdf/0711.4990#page=2) also records the equivalence of polynomial growth and boundedness for context-free languages. Growth here counts the number of accepted words of each length. Thus a regular or context-free class of nodes closed under selection of a child cannot have polynomial growth.

The underlying search principle occurs in [Endrullis and Zantema, Definition 1 and Theorem 2, p. 3](https://arxiv.org/pdf/1505.00478#page=3). An infinite path in a reduction relation can be certified by a nonempty set avoiding terminal elements and admitting a positive-length continuation back into the set. The present argument uses the specific column update of 1494 to exclude bounded descriptions for a class with **one-step** continuation. The general rewriting criterion supplies no such exclusion.

This leaves open a regular class of exponential growth, a nonregular class with only one word per length, and the existence of an infinite branch itself. The proof does not bound arbitrary sublanguages of the reachable scanner lists. It uses the parent identities at consecutive depths. The window argument and the construction of the labels from templates in Sections 2 and 3 are written proofs. The impossibility of such labels on a branch is kernel-checked.
