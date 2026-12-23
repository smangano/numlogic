# How a matrix search helped settle machine 13814

23 December 2026 · [Worked example](#one-seed-two-removals-and-one-tick) · [Replay the calculation](#replay-the-discovery) · [Proof in Lean](../lean/SmallMachine13814Termination.lean)

Claude's search produced five small matrices. Two of them, the ones for the digits 0 and 1, held a clue. **The part of the number still changing can gain bits without ever gaining defects.** A defect is a zero at a particular distance from the previous zero. Once we knew which zeros to count, we could prove that one kind of permanent block could be added only finitely often. The other kind cost exactly zero.

That split changed the problem. Claude found a way to handle the remaining blocks by tracking the position of a single zero. Codex corrected the climbing argument and formalized the proof in Lean. **Every natural input eventually repeats.** Exactly 17 inputs enter $0\leftrightarrow1$. Every other input reaches a cycle of least period six. The proof gives no deadline for entry.

Claude’s [search record](rewriting-and-locks.md) reconstructs the sequence of experiments from his archived files. The evidence points to his [weighted graph reading](rewriting-and-locks.md#step-6-read-the-certificate). The calculation below gives a second derivation from the same [certificate](../claude/review/checks/arctic_cert_13814.json) by grouping digits through the next one.

## How the cycles suggested a different question

Table 13814 is a three-state machine. Start in A, read the integer from the **least** significant bit, emit one bit per input bit and continue on high zeros until the output stays zero. Discard the first emitted bit to get the next integer $F(x)$. Each entry below gives the emitted bit followed by the next state.

| State | Read 0 | Read 1 |
|---|---|---|
| A | 0 B | 0 C |
| B | 1 C | 1 B |
| C | 0 C | 1 A |

We came to 13814 through a [preliminary Orbit Evolution Lab experiment](../orbit-evolution-lab/milestones/M15-translation-screen.md#what-the-second-screen-changed). Claude’s search allowed fixed runs of bits between the runs whose lengths could change. It found repeated patterns reminiscent of machine 13820. One orbit showed why we could not simply reuse that proof.

$$
298\to695\to841\to948\to1403\to1789\to298.
$$

[Every point of this cycle misses the set](13814-invariant.md#a-complete-example) that 13820 eventually enters. We found a different restriction on the bit patterns after two ticks, then proved that no positive multiple of eight returns to itself after six ticks. The next step was to solve $F^6(x)=x$ completely by reading six successive scans side by side.

The [answer](13814-six-cycles.md#how-to-generate-a-cycle) was a recipe for infinitely many cycles. There is one five-bit base P, two kinds of five-bit extension V and W, and a small set of endings. Each column of this table gives the decimal values of the blocks at one phase of the six-tick clock.

| Phase $i$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| P | 29 | 10 | 23 | 9 | 20 | 27 |
| V | 23 | 9 | 21 | 26 | 29 | 11 |
| W | 15 | 21 | 27 | 29 | 11 | 23 |
| Starting state above P | A | B | A | B | B | B |

The crucial observation was that **the same blocks work before the orbit reaches a cycle**. Once the low five bits match a P digit, they follow its row forever, regardless of what lies above them. Write $x=P_i+32u$. The upper part $u$ is the *remainder*, and its scanner starts in the state indicated in column $i$.

We can move the boundary, or *cut*, above more permanent blocks whenever they appear. These two operations, called locks on the board, take zero ticks. Phases are taken modulo six.

$$
(i,V_i+32u)\longrightarrow(i+2,u),\qquad
(i,W_i+32u)\longrightarrow(i+3,u).
$$

The [block identities](13814-synchronization.md#how-to-recognize-a-permanent-block) say that evolving the remainder after a removal gives exactly the same upper bits as leaving the block in place. We could therefore ask a more precise question about a possible escape. **Could one finite seed keep acquiring blocks forever?**

## Why measuring the width failed

Two experiments made it easy to mistake local progress for a global bound.

| Evidence | What broke the proposed argument |
|---|---|
| In [18,706 comparisons at widths 12–16](13814-synchronization.md), three extensions always took at least three bits off the remainder. | [Claude's 17-bit counterexample](13814-synchronization.md#where-three-extension-descent-fails) starts at 73737. The widths at successive cuts are 12, 17, 15 and 13. All three extensions are W. |
| We proved that an $n$-bit remainder encounters an extension or exact ending within $n+32$ ticks. | The [68-bit remainder](13814-width-returns.md) $9\cdot2^{64}$ at phase 3 takes its first W at tick 68 but first loses width at tick 126. The example rules out a first-drop bound $n+c$ for $c<58$. |

The [synchronization proof](13814-first-sync.md) had already isolated the issue. Claude’s window calculation identified 17 exceptional inputs. Lean verified that every other $n$-bit seed gets P by tick $\max(13,n-1)$ and verified the separate $n+32$ bound for each later wait. An exact ending means the whole value returns after six ticks. If an orbit never makes such a return, the deadlines force it to acquire arbitrarily many blocks. The width experiments had left open how to rule this out.

## What we asked the solver to find

Claude encoded the remainder as a word with a phase marker on the left and an end marker on the right. A moving letter A, B or C records the current scan state. For example, `B0 → 1C` writes a one and moves the head one place right in state C. The [rewriting rules](../claude/review/checks/srs_13814.py#L1-L25) also describe the start of a tick, the discarded first output, the flush at the high end and the two removals.

The task was to assign a nonnegative integer score to a word. Every rewrite must leave the score unchanged or lower it. On selected removals the score must fall strictly. Those removals can happen only finitely many times, even if ordinary ticks continue forever. This is an application of **relative termination**.

In an *arctic* or *max-plus* matrix product, replace ordinary addition by maximum and ordinary multiplication by addition. Write $\bot=-\infty$ for an impossible transition, with $\bot+a=\bot$. For a row $r$ and a matrix $M$,

$$
(r\otimes M)_j=\max_k(r_k+M_{kj}).
$$

Think of the three entries of $r$ as the best scores of paths ending in three possible states of a separate scoring machine. A digit extends each path by one edge. Keep the best score reaching each destination. These three scoring states need not coincide with the scanner's A, B and C.

The [SAT program](../claude/review/checks/arctic_sat_13814.py) assigns a matrix to each of `0, 1, A, B, C`, a starting row $U_i$ to each phase and a final column $v$ to the end marker. The score of a remainder whose bits in reading order are $b_0,\ldots,b_{m-1}$ is

$$
\Phi(i,u)=U_i\otimes M_{b_0}\otimes\cdots\otimes M_{b_{m-1}}\otimes v.
$$

For example, the rule `B0 → 1C` requires $M_B\otimes M_0\ge M_1\otimes M_C$ entry by entry. Multiplying by the same prefix and suffix preserves the inequality. A strict V removal requires the row for $U_i$ followed by the five V bits to beat $U_{i+2}$ by at least one in every coordinate where the latter is finite. A guaranteed finite path through coordinate zero keeps the whole score finite.

Claude first tried [three ways to assign a single cost to both block types](rewriting-and-locks.md#what-did-not-work), then matrices with ordinary arithmetic. None succeeded within the tested bounds. His [first max-plus search with Z3](../claude/review/checks/arctic_z3_13814.py) required all twelve removals to be weakly decreasing and at least one to be strict. The [archived model](../claude/review/scratch-13814/matrices/c1.json) has dimension three. All six V removals are strict. The W removals leave the score unchanged.

The later CaDiCaL program encodes questions such as “is this entry finite?” and “is it at least one?” as Boolean variables. A Boolean satisfiability (SAT) solver looks for a simultaneous assignment satisfying the inequalities. [Claude’s replay](rewriting-and-locks.md#step-4-the-searches-in-the-order-they-were-run) took 2.5 seconds for the Z3 search and 0.2 seconds for the later SAT search. The worked example uses the Z3 model.

For an example of a weak inequality, here are the two products for `B0 → 1C` in the saved certificate.

$$
\begin{pmatrix}0&\bot&0\\0&\bot&0\\0&\bot&1\end{pmatrix}
\quad\ge\quad
\begin{pmatrix}0&\bot&0\\\bot&\bot&0\\0&\bot&1\end{pmatrix}.
$$

Only the first entry of the second row changes. It goes from zero to $\bot$, so no best path score increases. That verifies one local rewrite. What was the score counting on an entire integer?

## Reading the defect count out of the matrices

On a completed scan there are no head letters left. That means we can set the three head matrices aside while we identify the score. In the [saved JSON](../claude/review/checks/arctic_cert_13814.json), `null` means $\bot$. In Claude’s graph reading, the second and third coordinates carry the counter bit. A one swaps the two memory states. A zero takes either to the third state and earns a unit only on the loop from the third state back to itself. The first coordinate supplies a way to finish after the last zero. The two digit matrices are

$$
M_0=\begin{pmatrix}
0&\bot&0\\
0&\bot&0\\
\bot&\bot&1
\end{pmatrix},
\qquad
M_1=\begin{pmatrix}
0&\bot&\bot\\
\bot&\bot&0\\
0&0&\bot
\end{pmatrix}.
$$

The six phase rows reduce to two shapes. Call them $R_0$ for an even phase and $R_1$ for an odd phase. The final column is $v$.

$$
R_0=(0,0,\bot),\qquad R_1=(0,\bot,0),\qquad v=(0,0,\bot)^{\mathsf T}.
$$

Both rows finish with score zero. Writing $s+R$ means adding $s$ to every finite coordinate of $R$. Further matrix products carry this offset along unchanged.

### A one toggles the state

Multiplying an arbitrary row by the two digit matrices gives

$$
(a,b,c)\otimes M_0=(\max(a,b),\bot,\max(a,b,c+1)),
$$

$$
(a,b,c)\otimes M_1=(\max(a,c),c,b).
$$

Substitution gives $R_0\otimes M_1=R_1$ and $R_1\otimes M_1=R_0$. A one toggles a single bit of memory without adding any charge.

### What a zero does becomes clear at the next one

A zero from $R_0$ gives $R_1$. A zero from $R_1$ gives $(0,\bot,1)$. It is tempting to call this $1+R_1$, but that would be $(1,\bot,1)$. The first coordinate has not increased. Here is where grouping bits helps.

| Bits consumed from $R_1$ | Actual row | What happened |
|---|---|---|
| empty | $(0,\bot,0)$ | Start in state 1 |
| `0` | $(0,\bot,1)$ | Only the third coordinate increases |
| `00` | $(0,\bot,2)$ | The same coordinate gains another unit |
| `001` | $(2,2,\bot)=2+R_0$ | The next one makes the gain visible at the endpoint |

Take any $k\ge1$ consecutive zeros. From $R_1$ they give $(0,\bot,k)$. From $R_0$ the first zero just moves to $R_1$, giving $(0,\bot,k-1)$ after all $k$ zeros. Applying the formula for a one now gives

$$
R_0\otimes M_0^k\otimes M_1=(k-1)+R_0,\qquad
R_1\otimes M_0^k\otimes M_1=k+R_0.
$$

Powers here use max-plus multiplication. This calculation explains a counter that can operate on single bits.

| Read | Add to the total | New counter bit |
|---|---:|---|
| 1 | 0 | Toggle the bit |
| 0 | The old counter bit | Set it to 1 |

Start the bit at $i\bmod 2$ and the total at zero. Call the final total $D(i,u)$. For a group $0^k1$ with $k>0$, the first zero costs the starting bit, the next $k-1$ zeros each cost one, and the final one resets the bit to zero. For $k=0$ there is just the toggle. These are exactly the row identities above.

**Why this covers every integer.** The low-first expansion of every positive integer ends in one. Cut the word just after each one. Each piece is $0^k1$, so induction on the pieces gives a row $D+R_s$ at each cut, where $s$ is the counter bit. Multiplication by $v$ returns $D$. The empty word for zero also gives zero. This proves $\Phi(i,u)=D(i,u)$ by hand for the archived matrices. The [Lean proof](../lean/SmallMachine13814Defect.lean) verifies the counter’s behavior directly on the scanner. It does not depend on this matrix calculation.

There is a useful boundary check. The five-bit word for $W_0=15$ is `11110` low first, while 15 alone is `1111`. The certificate permits this padding because $M_0\otimes v=v$. The counter must stop at the last real one. Charging it for arbitrary padding would eventually invent defects.

### Why call it a defect?

After a zero the bit is one. The next zero is charged precisely when there are an even number of ones between them, or equivalently when their positions differ by an odd number. For the first zero, imagine a preceding zero at position $-2$ in an even phase or $-1$ in an odd phase. This convention reproduces the starting bit. It gives the description of defects in [Claude’s original argument](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14388-L14399).

## One seed, two removals and one tick

Take $x=159485$. Divide successively by 32 and keep the remainders.

$$
159485=29+32\bigl(23+32(27+32\cdot4)\bigr).
$$

Reading the phase table gives P at phase 0, V at phase 0, W at phase 2 and a remainder of 4 at phase 5. The same remainder above P has three useful descriptions.

| Cut after | Phase | Remainder | Bits still to read, low first | $\Phi=D$ |
|---|---:|---:|---|---:|
| P | 0 | 4983 | `11101 11011 001` | 3 |
| P V | 2 | 155 | `11011 001` | 2 |
| P V W | 5 | 4 | `001` | 2 |

To see the first row by hand, start with $R_0$ and carry the accumulated offset forward.

| Part of the word | Calculation | Row after this part |
|---|---|---|
| `11101` | Three toggles leave $R_1$. Then `01` adds one and returns to $R_0$. | $1+R_0$ |
| `11011` | Two toggles cancel. From $R_0$ the group `01` is free. The final one toggles. | $1+R_1$ |
| `001` | From $R_1$ both zeros cost one. The final one collects the two units. | $3+R_0$ |

Equivalently, the zeros occur at positions 3, 7, 10 and 11. Starting at the virtual position $-2$, the distances are 5, 4, 3 and 1. Three are odd. Removing V spends one unit. Removing W spends none. The replay checks the analogous row identities at **all six phases**, so the same changes apply with any higher bits attached.

Now take one actual tick on the smallest remainder. In the following display, `$` marks the end of the word. Phase 5 starts the scanner in B. Reading the first zero discards its output and leaves C.

```text
L5 001$ → L0 C01$ → L0 0C1$ → L0 01A$
         → L0 010B$ → L0 0101C$ → L0 0101$
```

The word `0101` low first represents 10. Restoring the three permanent blocks one phase later gives

$$
F(159485)=P_1+32\bigl(V_1+32(W_3+32\cdot10)\bigr)=357674.
$$

The integer more than doubled. On the innermost remainder the same tick took the defect count from **two to zero**. In phase 5 both initial zeros of `001` were charged. In phase 0 neither zero of `0101` is charged. This is the exceptional jump in the next argument, right at position zero where the machine discards its first output.

## How one zero supplied the second argument

The calculation answers a question the solver output leaves implicit. **Which configurations can keep adding blocks after the score stops falling?** They must use W alone. Claude also [searched for a strict W score](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14424-L14425). The reported failures include dimension three with finite entries from 0 to 3 and dimension four with entries from 0 to 1. Larger searches timed out. These limits leave other scoring methods open.

Claude [printed the remainder at successive W removals](rewriting-and-locks.md#step-8-look-at-the-tapes-where-the-counter-is-spent). The 68-bit example above starts with 65 defects and never removes V. By the first W at tick 68 the ordinary ticks have already eliminated 64 defects. At each of the next 23 W removals the count is zero. He studied the pattern on defect-free words, then [looked for it below the first defect](rewriting-and-locks.md#step-10-from-defect-free-tapes-to-all-tapes) on arbitrary words. That boundary became the barrier.

To see why the pattern arises, look at the counter *before* it reads each bit. Up to its first charged zero, it toggles on every step. Even an uncharged zero toggles it from 0 to 1. So the first place that can break the alternation is the first zero at a position $j$ with $i+j$ odd. Call the odd-sum positions **frozen**, the other positions **free** and that first frozen zero the **barrier**. A surviving bit keeps its label because its position drops by one when the phase advances by one. Include high zero padding to ensure that a barrier always exists. Write $b$ for its position.

Look back at `11011`, the W block at phase 2. Its frozen positions 1 and 3 both hold ones. This is true of the frozen positions in every W block. Since removing five cells and advancing the phase by three preserves the parity label above the block, $k$ consecutive W blocks force $b\ge5k$. This converts a question about acquiring blocks into a question about the motion of a bit position.

Claude's [barrier argument](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14388-L14405) follows one remainder with its cut **fixed**. Here is why that motion is bounded.

1. **The counter restricts the motion.** Track one counter on the input and one on the output of a scan. Charge one extra unit whenever they disagree at the scan head. [Local inequalities](../lean/SmallMachine13814Defect.lean) make the output charges plus the new disagreement at most the input charges plus the old disagreement. If B arrives at the barrier, the next bit is zero and a higher one exists, at least two real zero charges disappear. This exceptional jump can occur only finitely often. Otherwise C lowers the barrier by one and B raises it by one. Once there is no higher one, that remains true. Eventually every climb therefore has the same bit just above the barrier.
2. **A climb must end.** During a streak of climbs of one kind, old cells disappear through the low end. The last two newly created free cells, once both survive, have equal bits. Their contributions to the scanner’s running parity cancel. All earlier surviving new free cells contain ones. Once the original cells are gone and both copies survive, the next scan starting in A must end the streak. There is a [low-height correction](13814-termination.md#the-climbing-streak-and-the-dropped-cell). In $(1,0)\to(2,0)\to(3,1)$ only one of the two free cells survives. Tracking just the surviving part gives the bound $b_0+5$ on consecutive climbs of one kind from height $b_0$.
3. **Repeated falls make a small table sufficient.** Compare the low cells with the repeating word $W_i W_{i+3}W_i\ldots$. If the first $c$ cells match, stopping at the first mismatch or the barrier, the gap is $g=b-c$. A fall takes a gap of at most two to zero and lowers a larger gap by at least two. A climb cannot raise it above $\max(g,1)$. Thus eventually $g\le1$. At that point phase, height modulo ten, gap and the type of climb suffice. [Lean checks](../lean/SmallMachine13814Drift.lean) that in all 120 admissible cases the **actual signed height**, phase and gap at ticks 9 and 15 agree. A test of the height modulo ten alone could miss a drift of ten cells.

To finish, suppose a seed never has a six-tick return anywhere along its orbit. Among all times and cuts pick one with the smallest defect total. Every future event must give W, since an ending would give a return and V would give a smaller attainable total. After any $k$ such removals, restore the blocks in the **same fixed copy** that we started with. Its barrier must have reached at least $5k$. That contradicts the bound for this one copy. The [full proof](13814-termination.md#why-infinitely-many-blocks-are-impossible) allows several locks at one tick.

## What the search contributed

The solver separated the two kinds of progress. Reading its successful certificate explained which events were expensive. Reading the zero-cost W blocks alongside the counter revealed a position they could never contain, the first frozen zero. The proof then needed a bound on the motion of that position. This is why a useful automated search could stop short of a complete termination certificate and still change the direction of the proof.

The formal result concerns **13814**. It gives no bound on entry time in terms of the seed's width. Claude subsequently [adapted the proof to 40338](40338-termination.md), which starts the same scanner in C and has eventual period four outside the basin of zero. At the time of that transfer, the [ten other representatives](small-machine-families.md#the-complete-partition) had no lock of the tested kind through eight cells. The search leaves longer blocks open.

### Where the method came from

- Waldmann's [talk archive](https://www.imn.htwk-leipzig.de/~waldmann/talk/) lists *Arctic Termination* at WST 2007. Koprowski and Waldmann's [*Arctic Termination … Below Zero*](https://doi.org/10.1007/978-3-540-70590-1_14) followed at RTA 2008. Their [extended account, pp. 2 and 9–10](https://www.imn.htwk-leipzig.de/~waldmann/draft/arctic/rta08/wata/paper/arctic.pdf#page=2) describes the earlier string work and the max-plus algebra. The certificate here uses only nonnegative finite weights and $\bot$.
- Yolcu, Aaronson and Heule applied automated termination proving to Collatz variants. See [Theorem 2.15 and §2.3, pp. 8–11](https://arxiv.org/pdf/2105.14697#page=8) for strict and weak rules and matrix interpretations, and [pp. 35–36](https://arxiv.org/pdf/2105.14697#page=35) for the Boolean encoding. Our phase markers and block removals come from the cycle classification of this scanner.

## Replay the discovery

From the repository root with Python 3.10 or later, run the [worked example](../experiments/SmallMachine13814Certificate.py). This uses the archived certificate and the standard library.

```sh
python3 -B experiments/SmallMachine13814Certificate.py
```

It checks the rewrite inequalities with [Claude's checker](../claude/review/checks/arctic_check_13814.py), verifies the exact offsets on all twelve block rows, prints the thirteen digit updates and checks the reconstructed tick. It also reproduces the comparison with [Claude's two-state counter](../claude/review/checks/door_13814.py#L44-L51) for $6\cdot2^{13}=49{,}152$ phase and remainder pairs. This last comparison is a finite cross-check of the hand calculation.

To run a fresh search with [`python-sat`](https://pypi.org/project/python-sat/) installed, use the commands below. The arguments ask for dimension 3, finite weights 0 or 1, at least six strict removals and all twelve removal rules included. The final `pad` argument enforces $M_0\otimes v=v$ so adding a high zero cannot change the score. The first output line reports timing. The final line contains the model.

```sh
work=$(mktemp -d)
python3 -B claude/review/checks/arctic_sat_13814.py 3 1 6 all pad > "$work/search.txt"
tail -n 1 "$work/search.txt" > "$work/candidate.json"
python3 -B experiments/SmallMachine13814Certificate.py --candidate "$work/candidate.json"
```

The original SAT replay without `pad` passed the rewrite inequalities but failed the padding identity. The updated checker verifies that identity and recomputes strictness for all six V rules independently of the solver’s switches. On Python 3.13.9 with `python-sat` 1.9.dev27 the padded search took 0.1 seconds of solver time and passed both tests. The archived Z3 certificate already satisfies both. The row calculations above refer to that certificate alone.

For a reproducible negative control, use `--candidate claude/review/scratch-13814/matrices/c1b.json`. This separate model passes the rule checks, then fails the padding check. Its final column is $(0,1,\bot)^{\mathsf T}$ but multiplying it by $M_0$ gives $(0,1,1)^{\mathsf T}$. This failure leaves the effect on reachable words undecided.

Finally, the [Lean rebuild and kernel replay](13814-termination.md#verification) prove the orbit result for all inputs. They do not load the JSON, run SAT or assume the finite comparison. The [proof of the counter inequalities](../lean/SmallMachine13814Defect.lean), [barrier bound](../lean/SmallMachine13814Bound.lean) and [final argument](../lean/SmallMachine13814Termination.lean) stand on their own. Claude’s [independent review](https://github.com/smangano/numlogic/commit/b7a3608) records the clean rebuild of the formal proof and the corrections to the initial argument.
