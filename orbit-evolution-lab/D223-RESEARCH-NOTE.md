# D2.23 — Independent critique of cumulative mathematical learning

**Date:** 2026-12-31  
**Status:** Research note for independent review; not an approved experiment, implementation, or milestone result.  
**Reviewed revision:** [PR #162](https://github.com/smangano/numlogic/pull/162), merge commit [7e7dbfba](https://github.com/smangano/numlogic/commit/7e7dbfba70801da05e032dd60c5e0c088ad255fe).

## 1. Executive assessment

I support the direction of D2.23, but recommend strengthening its experimental design before implementation. The central question is not whether OEL can construct a proof using something discovered during an earlier unsuccessful investigation. It is:

> Can experience acquired while investigating one mathematical problem measurably improve OEL's ability to solve previously unseen problems, beyond what an equally resourced system could accomplish by direct mathematical search?

The [revised roadmap](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/D2-DISCOVERY-ROADMAP.md#d223) already requires family separation, matched budgets, removal experiments, unrelated-memory controls, and a stronger enumeration challenge. Five additional distinctions matter:

1. **Proof dependency is not search dependency.**
2. Retrieval of a known solution is not necessarily concept formation.
3. A larger effective search language is not necessarily better search; compare the same primitive language with and without persistent definitions.
4. Learning from unsuccessful investigations is different from accumulating successful theorems.
5. Reduced proof cost is valuable, but must be distinguished from increased proof coverage.

Make D2.23 an explicitly causal experiment with a frozen, task-blind learning phase and a separately evaluated transfer phase. Keep D2.22's qualification gate: a checked concept must contribute on a family outside the design set, recur independently and survive the stronger direct comparison before D2.23 begins. Do not treat selected D2.22 winners as independent D2.23 evidence.

## 2. What D2.3 established

The [D2.3 proof-memory report](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/milestones/D2-proof-memory.md) provides an informative negative result.

| Policy | Verified claims out of 36 |
|---|---:|
| No memory, original proof rule | 6 |
| Earlier proofs | 9 |
| Earlier proofs and revisit queue | 12 |
| No-history direct strengthening (six originals plus six recovered) | 12 |

All six apparent memory gains were recovered without history. The original baseline tested the requested invariant but did not adequately search for stronger invariants.

For goal #7, write $g=R-L$. The two digit transitions are $g'=2g-1$ and $g'=2g+1$. The requested $g\ge0$ is not inductive. But $g\ge1$ is inductive and holds initially. A stored strict inequality gives a valid derivation, but a fresh solver can discover the strengthening. The starting state already determines the viable relation from the small candidate grammar. D2.3 recorded no advantage from its failed-state filter compared with checking the start and trying the stronger relations.

The existence of a proof using memory does not imply that access to memory improves proof discovery. D2.3 establishes useful scheduling and proof-reuse infrastructure; it does not establish cumulative learning against the stronger direct control. Its isolated strengthening comparison was not a timing contest.

The [D2.4 Ratio example](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/milestones/D24-evolution.md) illustrates a related problem: two retained conditions jointly repaired induction, and deleting either condition broke that particular proof. Yet the simpler condition $R\ge2L$ provided an alternative. Both experiments should remain frozen and serve as negative controls for the interpretation of D2.23.

## 3. An evidence hierarchy

| Level | Achievement | Required evidence |
|---|---|---|
| L0 | Retention | An unsuccessful investigation leaves a reusable artifact. |
| L1 | Reuse | A later checked proof references that artifact. |
| L2 | Causal utility | Removing the artifact reduces proof discovery or increases its cost within a controlled comparison. |
| L3 | Cross-family transfer | This benefit occurs on tasks outside the artifact's original problem family. |
| L4 | Cumulative learning | Benefits recur across independent learning histories, survive stronger baselines and grow as useful knowledge accumulates. |

D2.3 demonstrated L0/L1 but did not establish L2 against its stronger direct control. D2.23 should primarily test L2/L3; L4 requires additional evidence. This concerns learning in OEL's persistent knowledge and search policy, not necessarily updating a neural network.

## 4. Mathematical calibration examples

These are examiner-designed diagnostic examples and short mathematical deductions, **not** OEL discoveries or Lean-kernel-verified results. Do not use them as independent held-out discovery tasks.

### A. Deliberately deceptive memory gain

Generalize the D2.3 example:

$$g_0=k\ge1,\qquad g'=ag\pm1,\quad a\ge2.$$

The requested property is $g\ge0$ on every finite word. The bare induction fails at zero, but $g\ge1$ is inductive because $ag-1\ge1$. A memory-enabled OEL could discover this once and reuse it across many parameter choices. A direct symbolic strengthening rule settles the whole family. Parameter variants are not independent mathematical families.

**Expected outcome:** possible marginal cost savings, but no coverage advantage over a competent direct baseline. A substantial discovery advantage here would call the adequacy of the baseline into question.

### B. Two unsuccessful investigations jointly support a new proof

Use the D2.4 register setting.

**Source investigation A.** Start at $(L,R)=(0,0)$.

| Bit | Transition |
|---|---|
| 0 | $(L+2,R+3)$ |
| 1 | $(L-2,R-3)$ |

The original conjecture $L\le R$ on every word is false on the single bit 1: $(-2,-3)$. Nevertheless, both transitions preserve the true invariant

$$P(L,R):\quad L\equiv0\pmod2.$$

**Source investigation B.** Again start at $(0,0)$.

| Bit | Transition |
|---|---|
| 0 | $(L+1,R+4)$ |
| 1 | $(L+1,R-2)$ |

The original conjecture is false on 1, yielding $(1,-2)$. Writing $g=R-L$, the updates change $g$ by $\pm3$. The independently provable invariant is

$$Q(L,R):\quad R-L\equiv0\pmod3.$$

Both investigations failed to prove their requested goal, but each can leave valid mathematical knowledge. A refuted source goal is distinct from a true goal left open at the cutoff.

**Target investigation.** Start at $(0,0)$ and introduce a distinct piecewise register machine:

$$T_0(L,R)=(L+2,R+2),$$

$$T_1(L,R)=
\begin{cases}
(0,-1),&L=1\lor R-L=1,\\
(L,R+3),&\text{otherwise}.
\end{cases}$$

The requested theorem is again $L\le R$ on every word. The conjunction

$$I(L,R)=(L\le R)\land P(L,R)\land Q(L,R)$$

holds initially and is inductive: $P$ rules out $L=1$ and $Q$ rules out $R-L=1$, so neither unsafe branch is taken. Both ordinary transitions preserve all three conditions.

The source laws do **not** by themselves establish target invariants: the target start and preservation conditions must be verified independently. The relevant transfer is the choice of hypotheses and any general proof rules, not an illicit reuse of a machine-specific theorem.

**Deletion tests.**

| Removed condition | Admitted state | Result on bit 1 |
|---|---|---|
| $P$ | $(1,1)$ | $(0,-1)$ |
| $Q$ | $(0,1)$ | $(0,-1)$ |
| Neither | Both bad states excluded | Preservation |

There is also a precise limitation on a restricted proof language. The states $(0,0),(2,2),(0,3)$ are reachable (empty word, 0, 1). Any convex invariant over the two visible registers containing these states must contain $(1,1)$ and $(0,1)$. Both break preservation. Therefore **no convex inductive invariant over the visible registers alone can prove the goal**. In particular, a conjunction of linear inequalities in those registers is insufficient. This does not rule out disjunctions, congruences, and auxiliary-state proofs.

The D2.4 clause format can express the two hypotheses:

~~~json
{
  "aux": [0, 0, 0],
  "clauses": [
    [-1, 1, 0, 0, 2, 0],
    [-1, -1, 1, 0, 3, 0]
  ]
}
~~~

The target update is expressible in the [D2.1 typed language](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/milestones/D2-language.md) using pair, fst, snd, sub, eq, or, if, and fold. However, the current D2.4 checker accepts two-state affine rows, not register-dependent branches, and embeds the safety goal in its candidate hypothesis. Independent certification of the two salvage invariants on their failed source tasks requires a predeclared proof-interface extension. Do not change the frozen D2.4 implementation or retroactively give this example discovery credit.

**Expected outcome:** a calibration for independent salvage, cross-task hypothesis reuse, composition, deletion, and replay. A generic congruence solver could discover both conditions directly. Indeed, the explicit branch tests make that a strong possibility. Retain this direct competitor; do not interpret the convex-invariant obstruction as a general proof-search lower bound.

### C. Transfer of a concept, not a source theorem

Consider a source investigation on pairs of nonnegative integers with

$$F(x,y)=(x+1,y+1).$$

An attempted theorem that every pair with $x<y$ eventually reaches equality is false. During this unsuccessful investigation OEL might construct the measurement $D(x,y)=y-x$ and prove $D(F(x,y))=D(x,y)$.

Now introduce a different target map:

$$G(x,y)=(2x+1,\max(2x+1,x+y)).$$

Ask for a proof that every pair with $0\le x\le y$ eventually reaches equality. The first coordinate grows indefinitely, so the coordinates are not decreasing measures. The old difference measurement satisfies

$$
\begin{aligned}
D(G(x,y))
&=\max(2x+1,x+y)-(2x+1)\\
&=\max(0,D(x,y)-1).
\end{aligned}
$$

By induction,

$$D(G^t(x,y))=\max(0,D(x,y)-t).$$

Equality is reached after exactly $y-x$ ticks (including tick zero for an equal start), and persists. Do not provide this entry bound or the difference measurement to a blind target-stage proposer.

The source theorem about $F$ does not establish a theorem about $G$. It is the concept that might be useful. The map and measurement fit the elementary typed expression primitives, but the unrestricted eventual-equality theorem needs a suitable proof rule beyond the current restricted producer.

**Expected outcome:** a diagnostic of concept reuse versus fact reuse. Direct enumeration of linear measurements plus symbolic simplification of the transition should readily identify the difference too, so challenge the gain. This is not a claim of novelty.

### Three kinds of knowledge

Distinguish reusable definitions/measurements, independently checked laws (with explicit scope), and checked counterexamples or failed obligations. A broken induction step is not necessarily a reachable state and never becomes a true universal claim. An open claim may inform search but cannot be used as a proved premise.

## 5. Causal ablations

| Arm | Intervention | Question |
|---|---|---|
| A0 | Full persistent memory | What does the proposed policy achieve? |
| A1 | Empty persistent memory | Does past experience help? |
| A2 | Remove relevant item and dependent artifacts | Is this discovery responsible? |
| A3 | Replace it with irrelevant checked material of comparable complexity | Does relevance matter? |
| A4 | Retain definitions but remove associated laws | Is the concept useful independently of its proofs? |
| A5 | Retain laws with definitions expanded inline | Is the effect primarily syntactic compression? |
| A6 | Retain material from successful source investigations only | Do failures contribute beyond successful proofs? |
| A7 | Retain material from unsuccessful investigations only | Can failure-derived knowledge help alone? |
| A8 | Shuffle rankings and retrieval priorities | Does learned retrieval contribute? |
| A9 | Allow direct regeneration of removed definitions and laws | Can the missing knowledge be independently reconstructed? |

A2 must include equivalent aliases, dependent proof procedures, cached expressions and persistent search state that encode the removed information. Freeze the deletion procedure; preserve the original journal and use separate physical prefixes or copies. Record whether removal also changed available operators, budget, or retrieval overhead.

**A9 applies to all ablation arms.** Never prohibit rediscovery of a withheld concept or alternative proofs. Otherwise a difference may be manufactured by changing mathematical expressiveness. Treat observed losses from distracting memory as legitimate results. Pair workloads, resource limits, and stochastic streams; predefine how random draws are aligned when trajectories diverge. Select the item-specific interventions by a frozen rule and label per-win analyses as diagnostic unless independently replicated.

For example B, perform the factorial comparison: neither P nor Q; P only; Q only; both. Let $p_{ij}$ be the probability of obtaining a checked proof within the budget under each treatment. The interaction

$$S=p_{11}-p_{10}-p_{01}+p_{00}$$

measures whether the combined material improves search beyond the sum of individual contributions. Positive interaction is evidence about the tested policy and budget, not about absolute mathematical necessity. A deterministic deletion witness shows only necessity within the particular submitted proof.

## 6. Strong matched-budget baselines

Retain the four roadmap methods and add stronger competitors.

| Method | Description |
|---|---|
| E | Fixed canonical enumeration |
| R | Independent random search |
| V | Evolution without persistent memory |
| VM | Evolution with persistent memory |
| DS | Direct strengthening and counterexample-guided invariant synthesis |
| EM | Enumeration with persistent checked memory |
| CM | Mechanical caching/reuse of normalized expressions and proof fragments |
| FP | A predeclared, budgeted portfolio of the strongest inexpensive direct methods |

EM versus VM separates learning from the choice of proposer. If both benefit equally, persistent knowledge may help even though evolution is unnecessary. V versus VM isolates the contribution of persistent knowledge to evolution. CM tests whether mechanical factoring or caching provides comparable benefit.

For the applicable families, the direct portfolio should include exhaustive small-first strengthening, conjunction enumeration, affine and modular invariant synthesis, counterexample-guided/ICE-style repair, algebraic simplification and composition, finite-state product/reachability algorithms and all relevant existing OEL proof procedures. Keep their semantics and permitted proof language aligned. Record a genuinely stronger algorithm separately rather than silently changing a baseline. The [D2 prior-art review](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/D2-PRIOR-ART.md) identifies pertinent work on predicate invention, compression, finite attribute exploration and direct construction. This note does not claim a new algorithm or that external prior art has been exhausted.

### Two budget comparisons

1. **Marginal utility:** match target-stage resources with controlled differences in access to previous work. For paired on/off interventions, charge identical source acquisition when appropriate.
2. **End-to-end utility:** give the no-history competitor the entire cost of the memory-enabled policy, including source investigation, checking and acquisition/retrieval. It may reallocate that budget to target work.

$$B_{\rm total}=B_{\rm source}+B_{\rm memory}+B_{\rm target}.$$

For illustration, a memory-enabled system spending 35 units on sources, 10 on memory costs and 55 on targets must also be compared against a direct policy spending 100 units on targets. Winning the first comparison but losing the second means acquisition has not yet amortized.

Count proposals (duplicates included), interpreter evaluations, SMT calls and solver resources, Lean invocations and kernel-checking cost, CPU time and elapsed time, retrieval/indexing overhead, expanded/unexpanded syntax cost, and storage. Freeze the primary resource cap and report other resource measures rather than equating all proposals. Include cost of verification and handling timeouts consistently. Match final evidence requirements.

Keep the separate 10x direct enumeration challenge on every claimed win, but also challenge with suitable stronger direct synthesis. Ten times a poorly chosen ordering is not a strong control. The challenge permits a different valid proof. A predeclared direct portfolio must actually split its finite budget rather than taking the retrospective best of independently full-budget solvers as if that were a single matched-cost run.

## 7. Frozen source/target protocol

Adapt the [existing two-room design](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/D2-CONCEPT-INVENTION.md):

~~~text
Source exploration (target-blind)
  generate concepts, conjectures, proof attempts, checked salvage and failures
        |
        v
FROZEN HANDOFF: transcript, library, code, seeds, budget, retrieval policy
        |
        v
New public target families
  full memory | empty memory | ablations | direct portfolio
        |
        v
Independent Lean replay, causal analysis, 10x/direct-synthesis challenge
~~~

### Source-task selection

Include false conjectures with verified counterexamples, true conjectures left open within the source budget, successful proofs and investigations yielding nothing useful. Determine whether a source investigation was unsuccessful at the frozen cutoff, not after observing which artifact transferred. Report refuted and open source goals separately. Record who supplied every candidate, definition and strategy. Do not let final target success retroactively classify earlier source attempts.

### Target-task selection

Select complete public task sets by a rule independent of all compared solver outcomes. Possible categories:

- guarded affine-register machines;
- reset-based register dynamics;
- congruence-preserving dynamics;
- digit folds and pattern-counting measurements;
- state synchronization and transducer composition;
- orbit contraction and measures of progress;
- scanner width and potential functions;
- commuting transformations and orbit decomposition.

These are proposed categories, not verified independent family assignments. Freeze family definitions, task generators and splits. Rename and shuffle consistently, deduplicate exact and structurally equivalent tasks, and do not present mere parameter or state permutations as independent families. Do not tune to tasks enumeration missed. Report all tasks including negatives, unsupported cases, losses, and timeouts. Examiner-designed examples in section 4 are calibrations only; use separately generated public confirmation tasks. Do not access or release the reserve for this purpose.

### Persistence-depth experiment

Separate transfer from accumulation. Freeze nested source prefixes

$$M_0\subseteq M_1\subseteq M_2\subseteq M_3.$$

Run an independent fresh target solver for each prefix, held-out targets not feeding back into future prefixes. Compare verified coverage, time to first proof, cost per verified proof, successive source contributions and losses from distraction. Match source and target cost to the corresponding direct policy, and distinguish growing knowledge from growing compute. Replicate with independently generated histories, not simply independent target-search seeds applied to one selected library.

This tests whether additional experience produces additional utility. Do not require all increments to be positive; irrelevant knowledge can legitimately harm search. Look for a reproducible positive trend relative to matched direct computation.

## 8. Falsifiable success criteria

### Mathematical validity (mandatory)

Require exact all-input statements, independent replay with pinned Lean, no outstanding unsupported premises or unauthorized axioms, and scope-correct use of earlier facts. Regenerate source from typed data where appropriate. Finite samples, proof traces without replay and conditional implications with target-equivalent premises are not completed proofs.

### Causal utility (mandatory for learning claims)

At least one cross-family gain must replicate under full versus ablated memory across independent source histories and paired target searches. The ablated system may reconstruct the removed concept. A single deletion breaking a specific proof does not suffice.

### Competitive coverage (proposed thresholds, review and freeze before implementation)

| Metric | Proposed threshold |
|---|---|
| Matched-budget target coverage | At least 10 percentage points above a predeclared strong direct portfolio |
| Cross-family evidence | Benefits on at least two structurally distinct target families |
| Failure-derived contribution | Measurable gain over successful-source-only memory |
| Replication | Independently generated source histories |
| Stronger direct challenge | At least one verified transfer win survives 10x direct enumeration, with other strong direct comparisons reported |
| Causal ablation | Reproducible positive effect of availability of the relevant discovery |

Prefer at least eight genuinely distinct family blocks with multiple target tasks and source/search seeds for confirmatory evaluation. Analyze family-level paired gains and losses; repeating deterministic enumeration for seed alignment is not independent evidence. A possible preregistered directional test would require gains in seven of eight genuinely independent blocks. Under an independent symmetric null with no ties, a one-sided sign-test probability is $9/256\approx0.035$. Treat this as a proposed criterion, not a claim about current data. Specify ties, multiplicity, sampling assumptions, effect sizes and uncertainty in the protocol. If families are purposively chosen rather than independently sampled, report the observed benchmark effect without a population inference. A small pilot can validate accounting but must not be promoted to confirmatory evidence.

### Computational utility (separate endpoint)

If every direct proof is ultimately recovered, memory may still offer useful savings. Suppose acquisition cost is $A$, mean later cost with memory is $c_M$ and direct mean cost is $c_D$:

$$C_M(n)=A+n c_M,\qquad C_D(n)=n c_D.$$

If $c_M<c_D$, memory wins exactly when

$$n>\frac{A}{c_D-c_M}.$$

For example, $A=1000$, $c_D=100$, $c_M=40$ gives first net savings at 17 subsequent proofs under the simple constant-cost model. This is an illustrative accounting model, not a measured run. Account for timeouts/unsolved goals, differing evidence requirements and changing marginal acquisition costs; avoid comparing cost only on easy joint successes.

A fixed primitive language that can express the expanded memory proof already has that proof in its search space. Persistence may change cost and bounded computational accessibility, not absolute mathematical expressibility. Do not infer unbounded impossibility from even a 10x budget failure.

## 9. Implementation and audit recommendations

Preserve the current architecture's distinction between declared parents, imported definitions and checker-assigned proof dependencies in [D2 persistent memory](https://github.com/smangano/numlogic/blob/7e7dbfba70801da05e032dd60c5e0c088ad255fe/orbit-evolution-lab/milestones/D2-memory.md).

| Dependency | Meaning |
|---|---|
| Genealogical | Where the idea originated |
| Definitional | Earlier definitions a candidate imports |
| Logical | Premises a checked proof actually requires |
| Causal | Whether access to previous knowledge changed search outcomes under a controlled intervention |

The fourth requires controlled search, not inspection of a journal or proof alone. Proposed artifact metadata (illustrative, not the current OEL schema):

~~~json
{
  "artifact_id": "canonical-content-hash",
  "kind": "definition",
  "source_family": "opaque-family-id",
  "source_event": 127,
  "source_goal_status": "open",
  "verification_status": "checked",
  "parents": [94, 103],
  "logical_dependencies": [],
  "creation_cost": {
    "proposals": 23,
    "solver_calls": 4,
    "lean_calls": 1,
    "cpu_ms": 2470
  }
}
~~~

A typed definition is not itself an independently proved law; track which semantic, type, or law checks were performed. A definition retained from an open source proof cannot confer proof status on that source conjecture.

Extend the Wolfram memory view to distinguish causal from historical/logical dependencies, and inspect each apparent win alongside its counterfactual runs and alternate direct proofs. Preserve frozen journals and proofs; start separate runs and immutable snapshots for the proposed protocol.

## 10. Interpretation and stopping rule

| Observed result | Legitimate conclusion |
|---|---|
| Memory is used but direct synthesis finds the proof equally cheaply | Reuse, not demonstrated learning utility |
| Same proofs found more cheaply | Computational advantage |
| Memory wins at matched budget but loses to 10x direct search | Bounded search advantage |
| Memory wins stronger direct challenge on fresh families | Strong evidence of operational transfer |
| Removing failure-derived knowledge eliminates replicated gains | Evidence of utility from unsuccessful investigation |
| Enumeration with memory equals evolution with memory | Knowledge helps; evolution is not necessary for this benefit |
| Increasing source experience gives sustained amortized improvements | Stronger evidence of cumulative mathematical learning |
| All gains vanish against strong direct methods | Negative result for the tested method |

Negative results are findings; do not redefine success after observing them. Preserve the roadmap's one frozen comparison and at most one targeted revision. Report the first result as well as the revision; use fresh tasks for confirmation. Retain deterministic mathematics regardless of which policy wins.

## 11. Recommended amendment and questions for independent review

1. Keep D2.22's qualification gate.
2. Separate source exploration and target evaluation by a task-blind frozen handoff.
3. Distinguish definitions, checked laws and failures.
4. Add direct strengthening, persistent-memory enumeration and mechanical caching baselines.
5. Compare both marginal target costs and total acquisition-plus-proof costs.
6. Permit ablated solvers to rediscover the removed concepts.
7. Test increasing chronological source prefixes.
8. Require independently replicated causal gains; report the entire frozen task set.

**Questions for the independent reviewer:** Is the proof-language obstruction in example B correctly scoped? Are there simpler direct competitors that render B and C inadequate as anything beyond calibration? Is the family split sufficient to test real transfer, rather than conjugacy or parameter variation? Does the proposed budget ledger capture the cost of expanding the effective vocabulary? What is the smallest credible frozen test and an explicit stopping condition? Is there a prior-art result or established baseline that obviates the experiment?

The most interesting scientific question is whether OEL can turn an unsuccessful mathematical investigation into a useful concept nobody designed for its eventual application. The decisive evidence is not one historical proof that cites memory: it is repeated improvement in the probability or cost of finding later proofs, against a system with the same primitives, computational resources and freedom to discover alternatives.

**Scope and verification:** This is a research design review based on the public repository material at the pinned PR #162 revision. The new examples are manually derived, not kernel-verified. Suggested thresholds, task categories and metadata are recommendations for review. No new OEL campaign, paid calls, changes to frozen experiments, reserve access or release were made. No novelty is asserted. Independent review, prior-art confirmation and a recorded go/no-go decision under [AGENTS.md](../AGENTS.md) remain prerequisites for implementation.
