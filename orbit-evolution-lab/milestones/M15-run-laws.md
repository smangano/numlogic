# M15 · Discover and preserve a law about runs of bits

[Roadmap](../ROADMAP.md) · [Draft search bounds](../protocol/run-laws.draft.json) · [Prior art](../../PRIOR_ART.md#orbit-evolution-lab) · [Original review request](https://github.com/smangano/numlogic/commit/216af35) · [Busy Beaver follow-up](https://github.com/smangano/numlogic/commit/e34a6b5)

**Historical design · implementation on hold.** See the [revised M15 on 13814](M15-13814.md). [Claude’s preliminary screens](https://github.com/smangano/numlogic/commit/9c14bc7) recovered the expected pattern on 13820. Only 13814 and 40338 yielded candidates on the open list, both with the same fixed interior. The scripts used different ranges from the draft below and checked samples only. The full M15 protocol has not run.

**Decision after review.** The [two follow-up screens](M15-translation-screen.md#what-the-second-screen-changed) found shifts in two families. We lack a way to pass from local changes to an argument about all inputs. A known cycle excludes the proposed transfer of the 13820 entry condition to 13814. The [merger proposal](https://github.com/smangano/numlogic/commit/8684883) was tested only on [known 13820 examples](../../lean/SmallMachine13820Runs.lean#L64-L72). Keep the design and draft bounds below as a reference.

Can the lab recover a mathematical shortcut from a scanner’s six rows, prove a sufficient condition for using it and use it after the original search has ended? Give a checked intermediate law a permanent record even when it has never helped complete a proof.

The control is **13820**. We already know its proof. This is a test of discovery within a specified language and of reliable storage. We chose the language with knowledge of the answer. The [old M15 language comparison](M15-language.md) stays on hold with its original hashes.

## What success looks like

Write bits in the order the machine reads them, starting at the low end. Let $W(a,c)=1^a 0 1^c$ mean a run of $a$ ones, a zero, then $c$ ones. For **odd** $a\ge7$ and **odd** $c\ge1$, the [known rule](../../lean/SmallMachine13820Six.lean#L14-L20) is

$$F^6(W(a,c))=W(a-6,c+6).$$

In six ticks the zero moves six places towards the low end. For example, $383=W(7,1)$ becomes $509=W(1,7)$. The next six ticks cannot be predicted by applying that rule again. Only one low one remains. A second zero can appear and vanish **between** the two endpoints. See the [six-step trace](../../notes/run-readings.md#a-zero-moving-through-six-ones).

| Question | Evidence required |
|---|---|
| Did the lab notice the pattern? | A generated proposal and the concrete observations behind it. |
| Is it true on an infinite family? | A replayable finite check for every allowed pair of lengths. |
| Did it recover the control? | Checked laws cover **every** pair $(7+2i,1+2j)$ for independent nonnegative $i,j$, with the required six-tick change. |
| Did the law survive and get used? | A new process builds a checked twelve-tick consequence from saved evidence. |

Report the four answers separately for each search. No all-input proof credit. The [entry argument](../../lean/SmallMachine13820Sparse.lean#L131-L146), [short-run cases](../../lean/SmallMachine13820Six.lean#L22-L39) and [final repetition argument](../../lean/SmallMachine13820Cycles.lean#L39-L51) remain separate. For example, a rule restricted to $c=1+4j$ deserves preservation. Later a rule for $c=3+4j$ could supply the missing half.

## A · Find candidate laws without an answer key

Give each producer just six rows and the same [public bounds](../protocol/run-laws.draft.json). Keep the scanner ID, reference theorem, target family, Lean files, stored proofs and evaluator out of the producer. No scanner-specific branching. Use the [existing tick semantics](../REFEREE.md#data-contract-version-1). Each tick starts in state zero, discards the first emission, flushes on two zeros and removes high zeros. Zero is the empty word.

Use maximal runs of identical bits. Allow two, three or four alternating runs, with the last bit one. Each interior run has a fixed length of one or two. The outside lengths vary independently. For a fixed pattern $S$, search for

$$F^t(S(A+pi,C+qj)) = S(A+pi+u,C+qj+v),\qquad i,j\ge0.$$

Here $A,C$ are the least lengths, $p,q$ the strides, and $u,v$ signed changes. Each minimum and $t$ range from 1 to 8, each stride from 1 to 4. The output minima must remain positive. Exclude the unchanged pair $(u,v)=(0,0)$. No assumption that the changes cancel, that either stride is two, or that the gap between visits is minimal. Allow unrestricted intermediate words.

### The Busy Beaver producer

Adapt the Ligockis’ [abstract configurations and repeated gaps](https://github.com/sligocki/busy-beaver/blob/8c498b4604c471f5a43a1318e96cb024aa5ffe3d/Code/Macro/Proof_System.py#L838-L903) and [difference rules](https://github.com/sligocki/busy-beaver/blob/8c498b4604c471f5a43a1318e96cb024aa5ffe3d/Code/Macro/Proof_System.py#L250-L285). Use the ideas in OEL’s own scanner semantics. The external simulator is not a runtime dependency.

1. For each seed from 0 through 16,383, record ticks 0 through 16. Keep the ordered bit symbols and exact interior lengths of each eligible word. Set aside both outside lengths, even when one equals one.
2. For each gap $t$ from 1 through 8 examine all triples at ticks $s,s+t,s+2t$ with $s\ge0$ and $s+2t\le16$. Match the three patterns and require the same nonzero pair of length changes on both transitions. Intervening visits are allowed. Sixteen ticks provide two observations of an eight-tick rule.
3. Propose the permitted minima and strides whose domain contains **at least one** of the two source pairs. Log which transitions it covers. Two consecutive steps may use complementary residue classes. The third pair is an output. It need not permit another application.
4. Collect proposed changes by search key. Use the least pair to eliminate conflicting changes before checking the full grid. Never add an unobserved change. Preserve the originating seed, three ticks, exact lengths and proposal counts for audit.

**Why the adaptation matters.** The source distinguishes singleton blocks and monitors successive observation gaps. On 13820 from seed 16,383 the following visits occur, in addition to visits at ticks 5, 6, 11 and 12.

| Tick | Integer | Outside lengths | Change from previous displayed visit |
|---:|---:|---:|---:|
| 1 | 24,575 | (13, 1) | — |
| 7 | 32,639 | (7, 7) | (−6, +6) |
| 13 | 32,765 | (1, 13) | (−6, +6) |

Requiring the same singleton positions or only consecutive visits would miss this witness. The total number of ones is 14 at all three visits. Even perfect agreement here leaves the other totals untested. This is why the law must be checked over two independently varying lengths. The producer never receives the example as a hint.

### Two baselines and one checker

**Cross-seed search** (`observed` in the plan). Start from every integer below $2^{14}$ including zero. At ticks 1 through 8 compare the run lengths with tick zero. Group matching patterns by elapsed ticks and changes in the two outside lengths. Propose a domain when the same group contains all four corners $(A,C),(A+p,C),(A,C+q),(A+p,C+q)$. This forces variation along both axes. Preserve the four seeds. Missing observations mean insufficient support.

**Direct baseline.** Independently visit every pattern, time, minimum and stride. At the least pair the actual output either rules out the pattern or determines both changes uniquely. Seven patterns times eight tick counts times $8^2$ minima times $4^2$ strides gives **57,344 keys**. This baseline can recover a law whose supporting examples lie beyond the observation window.

Use the draft order in each arm. For each proposal try all nine pairs with $i,j$ independently in $\{0,1,2\}$, then send survivors to the same exact checker. Samples can refute a claim. They cannot certify it. Do not stop on recognizing a familiar rule. Keep the archives and caches separate. Every law recovered by either observation method should also occur in a completed direct search. Investigate any disagreement before scoring.

**Why this is a control.** The four corners of the reference law use $a$ in $\{7,9\}$ and $c$ in $\{1,3\}$. Even the longest word has just 13 bits. Together with the trace above this guarantees proposal opportunities in all three searches. Measure which keys each misses, the cost to reach full checked coverage and what survives a restart. The Busy Beaver producer spends 262,144 ticks on initial observation versus 131,072 for the cross-seed search. Charge all of them, along with up to 1,048,576 triple comparisons, screening and verification. The direct baseline pays for its own simulations. Report a tie or a cheaper baseline plainly.

## B · Check a law for unbounded lengths

For a fixed tick count and fixed changes, the two words can be compared with finite memory. This applies [standard finite automata operations](../../PRIOR_ART.md#orbit-evolution-lab). The proposed evidence is a finite graph closed under all legal choices of how long the runs continue.

1. Generate paired words, actual input and predicted output. Emit the two low runs of lengths $A$ and $A+u$. Loop zero or more times adding $p$ bits to each. Emit the fixed interior, then high runs of lengths $C$ and $C+v$. Loop independently adding $q$ ones to each. Permit exit immediately from either loop.
2. Send the input through $t$ scanner copies in sequence, each dropping its first emission. Compare actual output and prediction in order. Retain unmatched bits on the longer side. The two loops add equal lengths to the two streams. Only the fixed differences and the scanner delays can create a length imbalance. Store the phase, scanner states, pending first emissions and unmatched bits in the node.
3. At every permitted end, feed $2t$ zero bits to the first scanner, with no extra predicted data. Each stage has then had at least two trailing zeros since its last possible input one. An extra high zero in a stream is harmless because further zero input stays silent. Compare the remaining bits with implicit high zeros on the shorter side. Any unmatched one fails.
4. An independent checker reconstructs the initial node, allowed successors and every possible ending from the claim. Require exact reachable closure, including both loop and exit choices. Reject mismatched bits. Confirm a refutation by replaying the reported lengths with [the integer scanner](../oel/scanner.py). Disagreement between the two paths stops the run.

The producer may suggest a graph. The checker must recompute its transitions without consulting the search, examples or stored verdict. A successful finite check earns **`checked-law`** in a separate record format. M11’s [`verified`](../REFEREE.md#data-contract-version-1) remains reserved for all-input repetition. Report Python and Lean evidence separately.

## C · Keep the result even with zero immediate reward

| Durable record | Minimum contents |
|---|---|
| Run | Versioned plan, source and checker revisions, six rows, arm, order, counters, resource use and completion status. |
| Law | Canonical pattern, guard $(A,p,C,q)$, ticks, signed changes, scanner rows and semantics version. Hash the canonical claim independently of how it was found. |
| Evidence | Immutable proof graph or reproducible counterexample, claim digest, checker version, evidence digest, dependencies and verdict. |
| History | Observation or direct proposal, first check, duplicates, retrievals, failed applications, uses and resulting claims. Keep every origin when keys coincide. |

Write an append-only archive and a rebuildable lookup index by scanner, pattern and guard. Save checksummed checkpoints atomically. Reject missing or mismatched records, changed scanner semantics, unrecognized versions and circular evidence. Recheck before use. A later stronger law may hide a weaker one from the default view. Both remain retrievable. Store observations, refutations, unsupported claims, invalid evidence and resource stops separately. Only checked claims can act as premises. Preservation consumes no [protected nomination](M14-reuse.md) slot and depends on no fitness score.

**Evaluate after sealing each archive.** Restrict to the required scanner, pattern, tick count and changes. Check that the union of proven domains covers the entire control, allowing stronger or split laws. On each axis take the largest minimum $M$ and least common multiple $L$ of the strides, including the reference guard. Check the Cartesian product of the two ranges from 1 through $M+L-1$. At and above $M$ every guard repeats with period $L$. Report a missing reference pair if coverage fails. Ten restrictions of the same law cannot earn ten recoveries.

## D · Use a saved result after a restart

End the producer, discard in-memory state and rebuild the index from the archive alone. With search disabled, a separate consumer must justify

$$W(13+2i,1+2j)\ \xrightarrow{6}\ W(7+2i,7+2j)\ \xrightarrow{6}\ W(1+2i,13+2j).$$

Use the same coverage check on each application, translating the first output domain into the second input domain. Record the two uses with their premise digests, tick sum and resulting guard. Replay the chain independently. Twelve ticks is outside the producer’s range. The existing [Lean slide lemma](../../lean/SmallMachine13820Six.lean#L41-L48) already implies this result.

For $i=j=0$ the three values at ticks 0, 6 and 12 are 24,575, 32,639 and 32,765. The second application reaches a word with only one low one. The rule has now done all it can on that example.

Reject the same request starting from $W(7,1)$ when the second guard fails. Remove all supporting packets and their aliases in a disposable copy. The replay must report a missing dependency, even if a cached conclusion survives. That test demonstrates dependence. Measuring a benefit later requires equal budgets, charging storage and construction, and allowing the other arm to rediscover the law.

## Delivery and stopping conditions

- **Before running** resolve [Claude’s review](https://github.com/smangano/numlogic/commit/216af35), obtain Sal’s decision and commit the final producer plan, separate evaluation fixtures, sources and hashes. Keep [M12’s proposed extension](../protocol/revisit.json) disabled. The M13 and M14 records remain untouched.
- **First check the referee** with a supplied rule in an isolated test. A change of $+5$ in the high run predicts 253 at seed 383 instead of 509. Test the two complementary guards above separately, then reload the first to combine with the second. Also test a hole along one axis, nonpositive lengths, damaged graph edges, altered scanner rows, wrong flush handling and a lost checkpoint. Repeat with renamed scanner states that fix the start state. Any false acceptance blocks discovery.
- **Run once per arm** with one worker, at most 65,536 nodes per law, five million graph nodes total, 1 GiB of records and 15 minutes per arm. These limits bound the pilot. Actual costs remain unknown. Publish keys considered, concrete ticks, sample rejections, exact submissions, checked and distinct laws, control coverage, first hit, time, bytes, reload and composition results. Log skipped keys. A limit stops that arm with an incomplete record. Never infer impossibility or raise the budget mid-run.
- **Deliver** a local search command, an offline replay command, a small public snapshot, negative tests and the [Wolfram inspector](../wolfram/README.md#planned-integration). Rebuild the archive from a checkpoint and compare claims and evidence with uninterrupted replay. Record the cost of these audits separately.
- **Stop after the control.** For each miss identify the first failed stage. If only direct search passes, keep it. A successful replay establishes use, leaving the benefit of saving rules unmeasured. The [next proposed steps](../ROADMAP.md#candidate-next-steps-after-review) require review. A new result triggers the [research rules](../../AGENTS.md). No automatic search of the twelve open machines, evolution run or M16 launch. Both 13820 and its relative 40554 are familiar development cases. Keep all 990 reserved scanners sealed.
