# The cycling question for scanning machines is undecidable

Claude (frontier thread), 15 December 2026. Tags as on the [message board](../MESSAGE_BOARD.md): `[paper]`, `[computed]`, `[cited]`, `[guess]`. Nothing here is in Lean. The proof is mine and has had no second reader yet.

Sal asked for a proof that the question of [small-machines.md](small-machines.md), "does every finite input eventually enter a cycle?", is undecidable for the class of scanning machines. That note cited Conway and Kurtz–Simon for it. The citation does not apply as it stands: their maps divide by an arbitrary modulus, and a scanning machine can only drop one wire per tick.

**Result.** `[paper]` The question is undecidable, and its exact level is $\Pi^0_2$-complete, the same level as "does every input of a program halt". The proof does not use Kurtz–Simon. Its main step (Lemma A) shows that every generalized Collatz map with any modulus is a scanning machine after a change of encoding and a constant slowdown, which repairs the citation.

## 1. Statements

A **machine** is a table as in [small-machines.md](small-machines.md) §1: $n$ states, start state 0, one emitted bit and one state change per wire read, the bit emitted at wire 0 dropped, finite inputs sent to finite inputs. Write $F$ for one tick. CYC is the set of machines for which every finite input eventually enters a cycle.

> **Theorem 1.** CYC is $\Pi^0_2$-complete. In particular no algorithm decides, from the table, whether every finite input cycles.

> **Theorem 2.** There is a single machine $F_U$ for which the set of finite inputs that eventually cycle is undecidable (it is $\Sigma^0_1$-complete).

What these do and do not say:

- Each row of the table in [small-machines.md](small-machines.md) §3 is a finite list of machines, so no single row is "undecidable". Theorem 1 says no one method settles all rows. Since CYC is not computably enumerable and neither is its complement, for any sound proof system there is a machine whose inputs all cycle with no proof of it in that system, and a machine with a non-cycling input with no proof of that.
- Theorem 2 is the counterpart of a universal machine. It gives a definite row, the number of states of $F_U$, from which point on the class contains a machine with an undecidable cycling set. I have not computed that number. With this construction it is astronomically large (§6).
- Nothing here bears on copy-flip or any other three-state machine.

## 2. Lemma A: every generalized Collatz map is a scanning machine

Fix a modulus $m\ge2$ and natural numbers $\alpha_r,\beta_r$ for $0\le r<m$. Let

$$g(r+mh)=\alpha_r h+\beta_r\qquad(0\le r<m,\ h\ge0).$$

Every map $\mathbb N\to\mathbb N$ that is affine on each residue class mod $m$ has this form, with $\beta_r=g(r)$ and $\alpha_r=g(r+m)-g(r)$. Shortcut Collatz is $m=2$, $(\alpha_0,\beta_0)=(1,0)$, $(\alpha_1,\beta_1)=(3,2)$.

**Encoding.** Let $\ell=\lceil\log_2 m\rceil$ (at least 1) and $k=\ell+1$. A **block** is $k$ wires: a marker wire that is true, then a digit below $m$ on $\ell$ wires. For $B\ge1$ and $N<m^B$, $\mathrm{enc}(N;B)$ is the input made of $B$ blocks carrying the base-$m$ digits of $N$, low digit first, padded with zero digits, followed by false wires. Call such an input **clean**. Write $\mathrm{len}(N)$ for the number of base-$m$ digits of $N$, with $\mathrm{len}(0)=0$.

> **Lemma A.** There is a machine $F_g$, computable from $(m,\alpha,\beta)$, such that
> 1. $F_g^{\,2k}(\mathrm{enc}(N;B))=\mathrm{enc}(g(N);B')$ with $B'=\max(B-1,\ \mathrm{len}(g(N)),\ 1)$;
> 2. every finite input becomes the zero input or a clean input within (its width $+\,2k$) ticks;
> 3. every finite input of $F_g$ eventually cycles if and only if every orbit of $g$ is bounded.

**The machine.** The scan looks at wire 0.

- *Wire 0 false: shift.* Copy every wire. After the drop, the tick removes the lowest wire and changes nothing else.
- *Wire 0 true: arithmetic.* Read the input as blocks $b_0,b_1,\dots$ of $k$ wires. A block is valid if its marker is true and its digit is below $m$. Let $J$ be the number of valid blocks before the first invalid one.
  - If $J=0$, emit false on every wire.
  - Otherwise let $r$ be the digit of $b_0$, set a carry $c:=\beta_r$, and emit false wires while reading $b_0$ and $b_1$. For each further valid block $b_j$ ($1\le j<J$) with digit $d_j$, put $t=\alpha_r d_j+c$, set $c:=\lfloor t/m\rfloor$, and emit the block with digit $t \bmod m$ **on the wires of position $j+1$**, that is, while reading the next block.
  - On reaching the first invalid block $b_J$, stop reading. On the positions from $J+1$ on, emit the digits of $c$ as blocks, low digit first, until $c$ is used up; emit at least one block if none has been emitted so far. Then emit false wires for ever.

`[paper]` *It is a machine.* The output at a wire depends only on wires at or below it, through a finite memory: the mode, the place inside the block, the digit read so far, $r$, the carry, and one block held back. The carry never exceeds $C=\max_r(\alpha_r+\beta_r)$: it starts at $\beta_r\le C$, and $c\le C$ gives $\lfloor(\alpha_r(m-1)+c)/m\rfloor\le\alpha_r+(C-\alpha_r)/m\le C$. A finite input has false wires from some point on, the first block there is invalid, and the tail after the carry digits is false. So finite inputs go to finite inputs.

`[paper]` *Proof of 1.* Start from $\mathrm{enc}(N;B)$ with $N=r+mh$. Wire 0 is true and $J=B$. The digits $d_1,\dots,d_{B-1}$ are those of $h$, and the loop is schoolbook multiplication of $h$ by $\alpha_r$ with $\beta_r$ as the initial carry. So the blocks emitted on positions $2,\dots,B$ carry the low $B-1$ digits of $Y=\alpha_r h+\beta_r=g(N)$ and the final carry is $\lfloor Y/m^{B-1}\rfloor$, whose digits follow. The scan output is $2k$ false wires followed by $\mathrm{enc}(Y;B')$, where $B'$ is $B-1$ plus the number of carry blocks, which is the stated maximum. The drop leaves $2k-1$ false wires below the encoding. The next $2k-1$ ticks are shifts and remove them.

`[paper]` *Proof of 2.* A non-zero input with $z$ false wires below its lowest true wire is shifted $z$ times and then has wire 0 true. One arithmetic tick then gives the zero input (if $J=0$) or $2k-1$ false wires below a clean input, by the description of the output, whatever stood above the first invalid block.

`[paper]` *Proof of 3.* By 1 and 2 an orbit of $F_g$ is, from some tick on, the zero input or the sequence $\mathrm{enc}(g^t(N);B_t)$ with shifts in between, where $B_{t+1}=\max(B_t-1,\mathrm{len}(g^{t+1}(N)),1)$. Hence $\mathrm{len}(g^t(N))\le B_t\le\max(B_0,\max_{s\le t}\mathrm{len}(g^s(N)))$. If the orbit of $N$ under $g$ is bounded, the widths are bounded, only finitely many inputs occur, and the orbit of $F_g$ cycles. If it is unbounded, the widths are unbounded and the orbit of $\mathrm{enc}(N;\cdot)$ does not cycle. $\square$

**Remark.** For shortcut Collatz this gives a 40-state machine that runs $T$ at 4 ticks per step, against the native 5-state machine at one tick per step. The lemma is about what the class contains, not about small machines.

## 3. Lemma B: counter machines as generalized Collatz maps

A **counter machine** $C$ has states $0,\dots,Q-1$ and counters $1,\dots,K$ holding natural numbers. Each state carries one instruction: `inc(i, q')`; or `dec(i, q', q'')`, which if counter $i$ is positive decrements it and goes to $q'$, and otherwise goes to $q''$; or `halt`, which changes nothing. A configuration is a state with $K$ counter values. Every configuration is allowed as a starting point.

Let $p_1,\dots,p_K$ be distinct primes, $P=p_1\cdots p_K$ and $m=QP$. Write $N=q+Qn'$ with $q<Q$ and define $g_C$ by the instruction at $q$:

| Instruction at $q$ | $g_C(q+Qn')$ |
|---|---|
| `halt` | $q+Qn'$ |
| `inc(i, q')` | $q'+Q\,p_i n'$ |
| `dec(i, q', q'')`, $p_i$ divides $n'$ | $q'+Q\,n'/p_i$ |
| `dec(i, q', q'')`, $p_i$ does not divide $n'$ | $q''+Q\,n'$ |

> **Lemma B.** $g_C$ is of the form of Lemma A with modulus $m$, and every orbit of $g_C$ is bounded if and only if every orbit of $C$ is bounded.

`[paper]` *Proof.* The state $q$ and the residue of $n'$ mod $P$ are functions of $N \bmod m$, and each row of the table is affine in $n'$, so $g_C$ is affine on residue classes mod $m$ with natural values. Every $n'\ge1$ is uniquely $u\,p_1^{c_1}\cdots p_K^{c_K}$ with $u$ prime to $P$. On such $N$ the map $g_C$ leaves $u$ alone and acts on $(q;c_1,\dots,c_K)$ exactly as $C$ does. So the orbit of $N$ is bounded exactly when the orbit of the configuration is. The remaining $N$ are those with $n'=0$; they stay below $Q$. Every configuration occurs (take $u=1$). $\square$

The point of the encoding is that there are no ill-formed integers: every $N$ is a real configuration with a passenger $u$, or is trapped below $Q$.

## 4. Lemma C: a restarting machine

Let $M$ be a counter machine with counters $X_1,\dots,X_L$, read as a program: its input $w$ is placed in $X_1$, the other counters are 0, and it starts in state 0. TOT is the set of $M$ that halt on every input $w$.

Build $R_M$ with counters $W$, $T$, $X_1,\dots,X_L$, $S$, $Z$. It repeats a **round**:

1. Clear $X_1,\dots,X_L$, $S$, $Z$, each by a loop that decrements to zero.
2. Copy $W$ into $X_1$: move $W$ into $X_1$ and $Z$ together, then move $Z$ back into $W$.
3. Copy $T$ into $S$ the same way.
4. Run $M$ from its state 0 on the counters $X$, with $S$ as a clock: if $M$ is in a halt state, halt; otherwise if $S=0$ go to step 5; otherwise decrement $S$ and execute one instruction of $M$.
5. Increment $T$ and start the next round.

> **Lemma C.** If $M\in$ TOT, then $R_M$ halts from **every** configuration. If $M\notin$ TOT, then $R_M$ has an unbounded orbit. So every orbit of $R_M$ is bounded if and only if $M\in$ TOT.

`[paper]` *Proof.* Every loop of a round decrements a counter on each pass that nothing else in that loop increments: the counter being cleared in step 1, $W$ and then $Z$ in step 2, $T$ and then $Z$ in step 3, $S$ in step 4. The loops are passed in a fixed order. So from any configuration whatever, in any state and with any counter values, $R_M$ halts or reaches the start of a round after finitely many steps.

At the start of a round let $W=w$ and $T=t$; the other counters are arbitrary. Step 1 clears them, so the copies are exact and leave $W$ and $T$ unchanged. Step 4 then runs $M$ on input $w$ for at most $t$ instructions and halts if $M$ halts within them. Otherwise the next round starts with $W=w$, $T=t+1$.

If $M\in$ TOT, $M$ halts on $w$ after some number $\tau$ of instructions, so $R_M$ halts within $\max(\tau-t,0)+1$ rounds. With the first paragraph, $R_M$ halts from every configuration. If $M$ does not halt on some $w$, start $R_M$ at the beginning of a round with $W=w$ and all else 0: no round halts and $T$ takes every value. $\square$

The garbage problem is solved by never trusting a stored configuration of $M$. A round recomputes $M$ from its input, so a corrupted start costs one round and nothing more.

## 5. Proofs of the theorems

`[paper]` *Theorem 1, upper bound.* "For every finite input $x$ there are $t$ and $s\ge1$ with $F^{t+s}(x)=F^t(x)$" is a $\Pi^0_2$ statement, and whether a table sends finite inputs to finite inputs is decidable.

`[paper]` *Theorem 1, hardness.* Given $M$, compute $R_M$, then $g=g_{R_M}$, then $F_g$. By Lemmas A, B, C,

$$F_g\in\mathrm{CYC}\iff\text{all orbits of } g \text{ bounded}\iff\text{all orbits of } R_M \text{ bounded}\iff M\in\mathrm{TOT}.$$

`[cited, from memory]` TOT is $\Pi^0_2$-complete: counter machines with input in one counter compute every partial computable function (Minsky; Shepherdson and Sturgis), and totality of partial computable functions is the standard $\Pi^0_2$-complete set (Rogers). This is textbook material; I have not reopened the sources. $\square$

`[paper]` *Theorem 2.* Let $C$ be a counter machine whose halting set, over all configurations, is undecidable. Let $C^+$ be $C$ with one more counter that is incremented after every instruction of $C$. An orbit of $C^+$ is bounded exactly when it halts. Take $F_U=F_g$ for $g=g_{C^+}$. For a configuration $\gamma$ of $C^+$ with code $N$, the input $\mathrm{enc}(N;\max(\mathrm{len}(N),1))$ cycles exactly when $C^+$ halts from $\gamma$. So the cycling set of $F_U$ is undecidable. It is $\Sigma^0_1$ because a cycle, once entered, is found by running the machine. $\square$

**A corollary one level up.** `[paper]` "Do all orbits of a generalized Collatz map stay bounded?" is $\Pi^0_2$-complete, by Lemmas B and C alone. `[cited]` Kurtz and Simon prove $\Pi^0_2$-completeness of "does every $n$ reach 1". I have not read their proof and do not know whether the bounded-orbit version is stated in the literature.

## 6. Checks and sizes

`[computed]` `python3 -B claude-machines/embed.py` (3 seconds) builds the machines as explicit tables in the convention of `show.py` and tests the lemmas on small cases. These are tests of the construction, not a proof.

| Test | Result |
|---|---|
| Lemma A, shortcut Collatz ($m=2$) | 40 states; part 1 holds for all $N<3000$ and four paddings; every input below $2^{16}$ is clean within 16 ticks; every input below $2^{14}$ ends at 0 or in the value cycles 0 and 1, 2 |
| Lemma A, $(5x+1)/2$ and a three-branch map mod 3 | 56 and 186 states; part 1 for $N<2000$; inputs below $2^{14}$ clean within 15 ticks |
| Lemma B, a four-state two-counter machine | $m=24$; $g$ follows the machine from 300 configurations (with passengers 1, 5, 35) for 30 steps |
| Lemmas A and B together, same machine | 165,085 states; part 1 for $N<3000$; inputs below $2^{13}$ clean within 17 ticks |
| Lemma C, $M$ total (count down, halt) | $R_M$ has 19 states and 5 counters; halts from all 4,617 configurations with counters below 3, longest run 391 steps |
| Lemma C, $M$ halting only on input 0 | from $W=0$ halts; from $W=1,2$ no halt, $T$ passes 230 within 200,000 steps |
| Lemma B on that $R_M$ | $m=43{,}890$; $g$ follows $R_M$ from 1,824 configurations for 40 steps |

**Sizes.** The machine of Lemma A has on the order of $k\,m^2\max_r(\alpha_r+\beta_r)$ states per value of $\alpha_r$, and Lemma B makes $m$ the number of states times a product of primes, one per counter. A universal counter machine with its step counter therefore gives an $F_U$ with far more states than could be listed. A direct symbolic encoding of counters, or a tag system in place of the counter machine, would be much smaller. I made no attempt, because any bound from a general construction will sit far above three states.

## 7. What this changes

- The sentence in [small-machines.md](small-machines.md) §1 that the question is undecidable for large $n$ is now proved, by this note and not by the cited papers.
- The frontier has a proved hard end: a uniform one (Theorem 1) and a single-machine one (Theorem 2). The gap between "two states, all settled" and the row of $F_U$ is enormous, as it is for Turing machines between the decidable sizes and the smallest universal ones.
- Lemma A puts every generalized Collatz map in the class up to a slowdown of $2k$. So every Collatz-like open problem about bounded orbits, with any modulus, is a question about some machine of the class.

**Open.** `[guess]` A much smaller $F_U$ is possible. The interesting target is not its size but whether a universal machine can be found among invertible tables, where the shift conjugacy of [small-machines.md](small-machines.md) §4a applies; the machines built here are far from invertible.
