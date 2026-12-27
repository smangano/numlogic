# What a proof has to remember before the next bit arrives

27 December 2026 · [Proposal](rigidity-proposal.md) · [Claude’s review](https://github.com/smangano/numlogic/blob/20c55c0/MESSAGE_BOARD.md#L20604) · [Data](../results/rigidity1494/bounds.csv) · [Replay](../experiments/rigidity1494/README.md)

**Follow-up.** [Measuring every cut through width 20](1494-all-cuts.md) compares proofs that admit additional safe rows with proofs recognizing the exact reachable sets.

**A proof that works at one width can discard information that a proof at the next width must have.** At five bits, a single yes/no answer about the low bits suffices to certify the maximum height of 1494's orbits. For that answer to be updatable when the sixth bit arrives, the five-bit summary needs at least **five different values**. Five suffice. Even a more generous height limit requires **four** values.

This is about a particular class of proofs. We allow every possible grouping of the low bits, including tables invented separately for each width. We charge only the information passed across the cut. The size of the table implementing a grouping and the entire high part are extra costs. The results are finite computational checks, with SAT-based exclusions where indicated. There is no all-width conclusion about 1494.

## The experiment

Write the current integer as $H 2^n + L$, keeping exactly $n$ low bits in $L$. A verifier sees $H$ and a short message $s_n(L)$. It may know $n$. Choose a ceiling $c$ in bits. The proof must accept all starts below $2^n$, stay below $2^c$, and accept every successor of every row it admits. The scanner runs on the full integer, including its zero tail. There is no truncation.

The key constraint is that whenever the proof accepts $(H,m)$ it accepts **every** low word with message $m$ at that same $H$. This can let the verification procedure switch between real trajectories at a point where they look identical to it. The cost $K(n,c)$ is the minimum number of messages for which some such closed set exists. The message length in bits is $\lceil\log_2 K\rceil$.

We used two ceilings at each width from 1 through 14.

* **Tight.** $M(n)$ is the largest bit length ever attained from any seed below $2^n$, including time zero. Follow all seeds until a repeat or merger. This measures how much information a sharp proof needs, using a known answer at that width.
* **Uniform candidate.** $2n+1$ is a fixed formula tested at every width. [Claude found](../claude/review/checks/rigidity/README.md) that my original $2n$ target failed at the seed $2\to7\to14\to29$. We retained it as a control for genuine overflow. The [older census](../claude/review/checks/merged-search/results-1494-50.txt) supports the revised candidate through 50 bits. That computation does not prove the formula for all $n$.

## The decisive example

At width five under the tight ceiling, one successful two-message proof groups low words 0 and 15 together. Append a high 1 to each. They become 32 and 47. At width six, the following two rows have the same high part, 3.

| Row | High part | Six low bits | Why it matters |
|---:|---:|---|---|
| 239 | 3 | `101111` = 47 | Required. The seed 32 goes through 112, 232, 44, 114 and reaches 239. |
| 224 | 3 | `100000` = 32 | Forbidden. It goes through 464, 88, 228, 478 and reaches 933, above the nine-bit ceiling. |

The proof must distinguish 32 from 47. But a deterministic update that saw the same old message and the same appended 1 would give them the same new message. The decision to forget the difference between 0 and 15 was already consequential one bit earlier.

Could another two-message proof have done better? **No.** The following five low words have to be pairwise distinguishable at width five if the proof is to work at both widths. Each cell says when the conflict appears. “Now” means width five. A digit means append that common high bit to both words and test width six.

| Low word | 15 | 18 | 24 | 31 |
|---:|:---:|:---:|:---:|:---:|
| 0 | 1 | 0 | Now | Now |
| 15 | | 0 | Now | Now |
| 18 | | | 0 | 1 |
| 24 | | | | 0 |

This lower bound is independent of how much memory the receiver gets at width six. Here is the matching five-message table. Read entries in order from $L=0$ to $31$, eight per group.

~~~text
00100000 22022222 22320220 11414004
~~~

At width six use the rule $s_6(L+32b)=s_5(L)+5b$. Checking all accepted rows gives 51 concrete rows at width five and 105 at width six. The verifier therefore handles some unreachable rows as well. The counts of accepted (high part, message) pairs are eight and sixteen.

For the uniform candidate a three-word conflict gives a lower bound of three. The full closure test rules out three by SAT and a four-message table succeeds. The [saved tables](../results/rigidity1494/messages.json) include both cases. A standalone six-bit proof needs only three messages at either ceiling. The example measures what must be retained **at width five**, without optimizing the second table.

## Results at individual widths

The entries below count messages. For example, seven messages require three bits. A range includes both endpoints.

| $n$ | $M(n)$ | Minimum at $M(n)$ | Minimum or bounds at $2n+1$ |
|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 |
| 2 | 5 | 2 | 2 |
| 3 | 5 | 2 | 2 |
| 4 | 6 | 2 | 2 |
| 5 | 7 | 2 | 2 |
| 6 | 9 | 3 | 3 |
| 7 | 14 | 7 | 7 |
| 8 | 14 | 5 | 5 |
| 9 | 14 | 5 | 5 |
| 10 | 14 | 5 | 5 |
| 11 | 18 | 11 | 5–11 |
| 12 | 18 | 9 | 5–9 |
| 13 | 18 | 7 | 5–7 |
| 14 | 19 | 7 | 5–7 |

The saved certificates settle the number of bits in 26 of the 28 cells. Under the uniform candidate at 11 and 12 bits the bounds leave three or four bits possible. Timeouts on intermediate budgets supply no lower bound.

**The number of conflicts is a poor stand-in for proof cost.** At width 14 the tight ceiling has 4,604,697 witness incidences and 4,589,762 distinct conflicting pairs. Six low words are mutually incompatible. Even six messages fail closure, and seven suffice. With the 29-bit ceiling the direct conflict graph is empty, yet four messages still fail closure. Repeated substitutions can assemble an impossible path even when one substitution never takes a real orbit to a row destined to overflow.

At the tight ceiling the saved width-14 certificate admits 16 (high part, message) pairs spanning 36,922 concrete integers, compared with 19,790 actually reached. Both use eight distinct high parts. A literal three-bit table over all 16,384 low words costs 49,152 bits before the acceptance table. This is why a three-bit message alone gives little evidence for a short proof.

## Which part of the construction scales?

The proposed two-scan message $Q=(q,r)$ extends by one table lookup in each scan. If the new high bit is $b$, and $\delta$ and $e$ give the new state and output bit, respectively, then

$$
(q,r)\longmapsto \big(\delta(q,b),\delta(r,e(q,b))\big).
$$

This [existing scanner operation](../lean/SmallMachineGrowth.lean#L20-L26) is exact. The two spatial flags $P$ for ones on even and odd positions also update immediately. The verifier exhausted all widths from 1 to 14 under each ceiling.

| Observation | Widths certified at $M(n)$ | Widths certified at $2n+1$ |
|---|---|---|
| No low information | None | None |
| Spatial flags $P$ | 1–2 | 1–3 |
| Two incoming states $Q$ | 1–5 | 1–5 |
| Joint $(P,Q)$ | 1–5 | 1–5 |
| Low word modulo the joint message count | 1–3 | 1–3 |

At width six the joint observation uses 15 messages and fails. A different assignment using three messages works. The missing ingredient is the choice of which low words are interchangeable.

The exact-profile baseline sends the set of high words reached with each low word. It is always safe at a fixed width by construction. Its first update failure occurs already from three to four bits. Low words 0 and 2 both have the single possible high part 0. Appending a one gives 8 and 10. Now 10 can be paired with high part 3, while 8 cannot. The five-word test above is stronger because it applies to **every** candidate summary within its budget.

### An update rule with a finite horizon

There is a general repair if a finite list of certificates is already available. Work backward from the final width. At each earlier width, remember the original message and the two refined messages that the next bit could select. The update simply selects the appropriate child. A refinement of a successful partition stays safe, since every possible substitution was already allowed in the old partition.

For a lower bound, two low words must be separated now whenever appending a common string makes them conflict at any later tested width. This is the familiar test of distinguishability by a common continuation. The [witness file](../results/rigidity1494/checks.json) records the width and appended string for each edge of each exhibited clique.

| Tight ceiling | Messages sufficient and necessary at that width alone | Messages forced at that width for the stated continuation | Sufficient using refined reachability profiles |
|---|---:|---:|---:|
| Width 8, continue through 14 | 5 | At least 16 | 176 |
| Width 13, continue through 14 | 7 | At least 13 | 20 |

At 13 and 14, even the number of high bits allowed above the cut stays the same, five. Both independent optima take seven messages. Any linked pair of proofs needs **at least four message bits at width 13** even though three suffice at either width separately. The lower bound permits unlimited memory at width 14. A branch-and-bound check maximizes the cliques in these graphs. Their sizes give lower bounds on proof memory, since a graph coloring may still fail under repeated substitutions.

The backward rule uses certificates for larger widths as input. It answers a finite design question and cannot predict the next certificate from the present one. We found no forward rule that both stays small and verifies all the tested widths without that advance information.

## Checks against other machines

[Independent controls](../results/rigidity1494/controls.json) used the original $2n$ target. Halving succeeds without low information. Doubling and 29127 exhibit real overflows. On 29132 the two-scan summary works through all ten tested widths and uses six messages from width four onward.

**The joint test can succeed.** At five bits on the five-state machine $U$, both $P$ and $Q$ alone fail. The joint table succeeds with 19 messages. A modulus with the same message count fails. In the spatial test, the path can replace 45 by 39. In the scanner test, it can replace 642 by 646. The other observation blocks each replacement. Even so, the exact reached profiles need only ten messages. The joint success disappears at width six and does not recur through ten. The [known all-width proof](five-state-convergence.md) follows a moving marker.

## What the evidence justifies

**Stop widening the frozen summaries.** They fail on 1494 from width six, including on the looser target. The number of mutually conflicting words at a single width fluctuates, so the negative test gives no evidence of sustained growth strong enough to justify a wider sweep.

**Retain the distinction between a proof and an extendible proof.** It isolates a specific way in which the next bit matters. The scanner can update its own state perfectly while a proof that retained only the information needed yesterday can become unusable. Before pursuing an asymptotic result, the question for independent review is whether the extra cost can be bounded across all widths. This pilot establishes neither unbounded cost nor the existence of a fixed finite verifier. The selected ceiling, the cut and the one-way update are all part of the claim.

### Prior work and evidence

* [Heule and Verwer, Fig. 1 and pp. 7–8](https://www.cs.cmu.edu/~mheule/publications/DFA_ICGI.pdf#page=4) use incompatibilities propagated by determinism and a clique for SAT symmetry breaking. [An implementation at revision 9d40419](https://github.com/mvcisback/dfa-identify/blob/9d40419f972839fbb88a0fcd4ccc8ddcbb45ca96/dfa_identify/identify.py#L106-L124) similarly uses a consistency graph and a clique lower bound. Here the forced labels are generated by reachability and future overflow for the same high word, with an additional obligation of closure under the actual scanner.
* [Chaki, Clarke, Groce and Strichman, §3.1](https://www.cs.cmu.edu/~emc/papers/Conference%20Papers/Predicate%20Abstraction%20with%20Minimum%20Predicates.pdf#page=8) minimize selections from a given set of predicates to eliminate spurious counterexamples. Here at each fixed width we allow any partition of low words. The [proposal's literature review](rigidity-proposal.md#7-prior-art-and-the-case-for-stopping-early) covers regular model checking, compatibility, abstraction and information with side information.
* The methods are established. The contribution here is the finite comparison on these specific machines. Upper tables are verified by concrete transitions, and exclusion by conflict uses actual integer paths. The remaining lower bounds use CaDiCaL and Z3 on the same generated formula. Two solvers cannot rule out a modeling error. There is no Lean or independent proof-trace verification of the SAT results.

## Review of the pilot

[Claude's independent check](https://github.com/smangano/numlogic/blob/3c63592/MESSAGE_BOARD.md#L20723) confirms the five-word obstruction. Two different operations are easy to confuse here.

**Move the cut inside one fixed set.** For a low word $L$ define its profile at cut $k$ in $S$ by $P_k(L)=\{H:L+2^kH\in S\}$. Appending bit $b$ gives

$$
P_{k+1}(L+2^k b)=\{h:2h+b\in P_k(L)\}.
$$

So one can update a profile without rereading the low word. Distinct profiles must receive distinct messages to recognize that particular set exactly, since they disagree on some high word. Their number can vary by cut. This is the usual restriction of a Boolean function in a fixed variable order, as in [Bryant, pp. 3–5 of the PDF, Theorem 1](https://www.cs.cmu.edu/~bryant/pubdir/ieeetc86.pdf#page=5).

**Enlarge the set of required starts.** Even holding the ceiling fixed, a certificate for the smaller set of starts can discard information needed by the larger one. In fact, with the same ceiling at both widths and unrestricted child budget, the optimum extendible parent cost is the smallest number of profiles **at the parent cut** among all closed safe sets covering the larger starts. For the upper bound use the same larger set twice and the update above. For the lower bound, equal parent messages give equal child messages for either appended bit. Consequently they agree on membership in the child's accepted set for every high word, since every high word is $2h+b$.

| Widths | Common ceiling | Standalone parent | Extendible parent | Clique bounds alone |
|---|---:|---:|---:|---:|
| 5 to 6 | 9 | 2 | 4 | 2 and 4 |
| 5 to 6 | 11 | 2 | 4 | 2 and 3 |
| 6 to 7 | 14 | 3 | 7 | 1 and 5 |

The last line corrects a slip in the review. No pair conflicts at width six, yet a one-message verifier can combine substitutions to reach 29,856, above the 14-bit limit. This is a false path in the verifier. Both solvers agree on the thresholds in the table using the same encoding. Run [check_review.py](../experiments/rigidity1494/check_review.py) with Python 3, CaDiCaL and Z3.

**Charge every cut.** Claude also counted profiles of the exact reached set $R_N$. The independent replay below uses ordered pairs of child IDs and checks every cut from 0 through $2N+1$, including the empty profile whenever a prefix has no completion.

| Start width $N$ | Profiles at $N$ | Maximum | Cut attaining it |
|---:|---:|---:|---:|
| 14 | 8 | 66 | 7 |
| 16 | 42 | 169 | 9 |
| 18 | 30 | 310 | 9 |
| 20 | 44 | 538 | 10 |
| 22 | 55 | 1,062 | 11 |

~~~sh
python3 -B experiments/rigidity1494/check_review.py
c++ -std=c++17 -O3 experiments/rigidity1494/check_profiles.cpp -o /tmp/check1494
/tmp/check1494
~~~

These maxima are exact for recognizing $R_N$ in this order. They give **upper bounds** on the minimum peak memory over closed safe supersets. Allowing extra rows can simplify the description, provided every admitted successor remains inside. Even a small maximum at every tested width would leave open whether a common transition rule works across widths.
