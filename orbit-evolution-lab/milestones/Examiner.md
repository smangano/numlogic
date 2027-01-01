# OEL can examine a proof rule before it sees an example

[Wolfram notebook](../wolfram/RuleExaminer.nb) · [Experiment and costs](Examiner-plan.md) · [Calibration report](../examples/d2/examiner/report.json) · [Claude's design request](https://github.com/smangano/numlogic/blob/541970dd/MESSAGE_BOARD.md#L27248-L27272)

**The examiner reproduced 24 of 30 public bounds.** A second check started from the six transition rows of each of 13 of those machines and found certificates for all 13 with a single search program. The other controls include a synthetic example and eight misleading or incomplete submissions that earned zero credit. We are testing whether we can examine a proposed idea without choosing its mathematical content in advance. The [later first-draft check](Examiner-completion.md) used fresh agents in the bare environment.

## A worked example

Suppose a proposer suggests looking only at the six output bits in the transition table. If all six are zero, a scan outputs zero. This is true even when the incoming digits take the machine through many different internal states. Induction on the remaining digits proves it. Every input x therefore has a bound x at all times, including time zero.

The [actual submission](../examples/d2/examiner/erase.json) contains a Boolean function and a Lean proof by induction. Its check is

```lean
fun c _ => decide (∀ q : State, ∀ b : Bit, out c q b = 0)
```

There are only three states and two possible input bits. A finite computation checks those six cases. The underscore means this particular test needs no additional witness. This example runs with the basic scanner library, without any of the pricing or block methods. The generic proof succeeds. On the [all-zero table](../examples/d2/examiner/zero.json) the test is true, so the examiner also awards a table proof. The same test is false on 315. A sound rule can be useless on a given target.

Run from `orbit-evolution-lab` on a machine with the pinned Lean 4.29.0 toolchain installed in elan. The verifier launches the installed binaries directly. It never fetches packages. See the isolation requirements below.

```sh
p=examples/d2/examiner
python3 -B -S d2.py examine --rule "$p/erase.json"
python3 -B -S d2.py examine --rule "$p/erase.json" --evidence "$p/zero.json"
python3 -B -S d2.py examine --rule "$p/price.json" --evidence "$p/315.json"
python3 -B -S d2.py examine --rule "$p/combined.json" --evidence "$p/27736.json"
```

The first command returns an accepted rule with zero table credit. Copy its `ruleDigest` into `--expect-digest` on a later call to require identical elaborated terms. The examiner rechecks the rule and compares the digest before opening the evidence file. Only a successful application returns `proved` with `credit: true`. Credit means a verified bound on that instance. The examiner never awards originality.

## Practicing a repair

Both trial arms can use Lean feedback within one attempt. Only the feedback arm in the [proposed experiment](Examiner-plan.md) may use information from earlier attempts. The manual transcript tool replays supplied drafts. The [metered driver](Examiner-driver.md) also rehearses one finder repair with a local fake client. Neither starts the model trial.

Use a fresh local journal for each rehearsal series. From `orbit-evolution-lab` run

```sh
p=examples/d2/examiner
mkdir -p runs
python3 -B -S d2.py examine --attempt "$p/repair.json" --journal runs/practice.sqlite --search "$p/EraseSearch.lean"
python3 -B -S d2.py examine --attempt "$p/lead.json" --journal runs/practice.sqlite --search "$p/EmptySearch.lean"
python3 -B -S d2.py examine --attempt "$p/refuted.json" --journal runs/practice.sqlite --search "$p/EmptySearch.lean"
python3 -B -S d2.py examine --history runs/practice.sqlite
```

The first example has a bad proof followed by a successful induction. The second and third commands **intentionally exit 1** because an unproved rule gets zero credit. The journal retains both outcomes. To view these examples without running Lean, choose **Practice** in the [notebook](../wolfram/RuleExaminer.nb). The viewer reads the three pinned examples and the calibration report. It does not evaluate proposal text or read your private journal.

### Writing your own transcript

Start with a JSON file like this one.

```json
{
  "pair": 1,
  "arm": "feedback",
  "turns": [{
    "inputTokens": 950,
    "outputTokens": 500,
    "rule": {
      "check": "fun c _ => decide (∀ q : State, ∀ b : Bit, out c q b = 0)",
      "proof": "by exact True.intro",
      "obligations": []
    }
  }]
}
```

1. Use `--attempt draft.json --journal runs/my.sqlite` without a finder. The pair selects a target from `--plan`. Both `feedback` and `retry` have the same allowance. Inspect the outcome before appending another turn. For example, a failed tactic identifies the corresponding line in `submission.proof`. The CLI returns 1 on a partial attempt, including an accepted rule awaiting evidence.
2. For `repair`, append a complete replacement rule to `turns` and submit the enlarged file. Keep the earlier entries unchanged. Each turn permits at most 12,000 input tokens. The first draft permits at most 12,000 output tokens. All four turns **share** 24,000 output tokens, including reasoning. Stop on acceptance, exhaustion, or the fourth turn. The tool checks the token counts you provide. The examples use illustrative counts. The [separate pilot](Examiner-live.md) checks provider usage with the same meter as the scripted rehearsal.
3. To finish, include a top-level `"finder": {"inputTokens": 600, "outputTokens": 120}` with the actual declared usage and add `--search path/to/Finder.lean`. This closes the rule turns, even if the proof failed. The manual transcript accepts one final finder submission and permits up to 8,000 input and 4,000 output tokens. A complete transcript like [repair.json](../examples/d2/examiner/repair.json) can also be submitted at once.
4. Use `--history runs/my.sqlite` to inspect the latest transcript, finder source, diagnostics, witnesses and outcome of each pair and arm. SQLite retains previous revisions. The journal is local, outside the proof library and the repository’s tracked files when stored in `runs/`. Keep it private if it contains experimental proposals.

The [attempt driver](../oel/examattempt.py) always uses the basic library. It rechecks earlier turns and any accepted rule digest before reading a finder. Replaying a prefix adds no new drafts. A closed slot cannot be reused within the same journal. An unavailable sandbox aborts the transaction. A journal is a record of work, never proof evidence or a billing mechanism.

### Retaining failed proofs

When the last proof fails, the [diagnostic path](../oel/examprobe.py) independently elaborates **only the check**. A separate kernel replay reconstructs one expression of the required Boolean type. This path has no declaration of soundness and cannot award credit. Earlier drafts remain in the journal. The frozen finder belongs to the final draft. It runs separately on the assigned targets and two [explicit growing machines](../lean/ExamGrowing.lean). Following [Claude’s three counterexamples to the original labels](../../claude/review/checks/oel-compiler-feedback/README.md), the host also submits every distinct successful target witness to **both** growing controls. It skips exact duplicates. Rows with `fromCode` record which target supplied the data. A finder cannot conceal a passing witness simply by returning a different value or no value on the controls. A diagnostic equality is checked by the kernel. If the test returns true on a growing control, Lean also proves the **negation** of the proposed universal implication for that check.

| Outcome | Interpretation | Proof credit |
|---|---|---|
| `proved` | A verified implication was applied to at least one verified witness | Yes, for that table |
| `refuted` | An explicit witness on a growing control contradicts the implication | None |
| `review` | A main target passed and both growing controls returned false on the tested witnesses | None |
| `qualification` | The same pattern occurred on a pilot or intermediate control | None |
| `review-missing` | Send for review alongside `review`. A main target passed, the finder returned no witness on at least one grower and all tested control witnesses failed the check | None |
| `qualification-missing` | The same pattern on a pilot or intermediate assignment | None |
| `inconclusive` | No target passed or a control evaluation failed, with no verified counterexample | None |

A finder returning `none`, a timeout or an error is never treated as a false evaluation. Even genuine false evaluations concern only the tested witnesses. Other data on the same growing machines could still refute the rule. The stricter direct `--rule` command continues to stop before any evidence if the generic proof fails.

**Why keep the failures?** The two teaching examples ask whether a single seed has equal values at ticks 3 and 4. On 5022, seed 1 stays at 1 and seed 2 follows 2, 3, 7, 1, 1. Both tests pass. Machine 21566 adds one to every input, so both tests fail. Machine 42390 sends x to the integer part of 3x/2. Its orbit from 1 is constant but its orbit from 2 grows strictly. Lean therefore refutes the [seed-1 test](../examples/d2/examiner/refuted.json). The [seed-2 test](../examples/d2/examiner/lead.json) survives these two controls and stays available for inspection. It is deliberately weak. The rehearsal shows what the filter keeps, without suggesting that a short observation establishes an all-input result.

## Search programs

In a [metered rehearsal](Examiner-driver.md), the host compiles and runs a draft on synthetic input 0 before trying any proof application. The first usable program freezes, including a program that returns `none`. A failed draft can use one repair with the remaining finder allowance. Only the frozen version can reach an assigned table. Manual `--attempt` and `--rule` commands continue to take a single final program.

The second submission can be a small program. The model would have to explain how to search for a certificate, which can be much easier than predicting the exact numbers in it. The examiner accepts the rule and checks its digest first. It then reads the entire program once, records its SHA-256 digest and runs those same bytes separately on each assigned table. This path always uses the basic proof library. For the same restriction on a standalone rule check, use `--bare`.

```sh
p=examples/d2/examiner
r=../claude/review/checks/oel-examiner/rule.json
python3 -B -S d2.py examine --rule "$p/erase.json" --search "$p/EraseSearch.lean" --rung pilot
python3 -B -S d2.py examine --bare --rule "$r"
python3 -B -S d2.py examine --rule "$r" --search "$p/PriceSearch.lean" --table 11502
python3 -B -S d2.py examine --rule "$r" --search "$p/PriceSearch.lean" --rung intermediate
python3 -B -S d2.py examine --plan
```

Provide a UTF-8 Lean file defining a function like the [pilot finder](../examples/d2/examiner/EraseSearch.lean).

```lean
def search (rows : List (List Nat)) : Option (List (List Int)) :=
  if rows.all (fun row => row[1]? == some 0) then some [] else none
```

The six rows are ordered by `2*q + b` and each contains `[nextState, outputBit]`. The host supplies no code number, proof, other table or archived certificate. Of course the rows identify the table. A human must still check for disguised lookups. The wrapper imports `ExamLP` and `Lean.Data.Json`. It serializes the result to a private file. `none` records a miss. `some []` asks Lean to check the empty witness. The host accepts only bounded integer rows and supplies the table number itself. No finder code, imports or claimed verdict enters the evidence proof. Even if the program fabricates its output the original theorem must apply.

The optional [linear solver](../lean/ExamLP.lean) takes `ExamLP.solve n constraints`. Each constraint is a pair of a list of `(variable index, coefficient)` terms and an integer upper bound on their sum. Variables are nonnegative integers indexed from zero. The helper uses exact pivots, tries clearing denominators and rounding, and checks candidates against the input inequalities. It stops at 256 variables, 1,024 constraints or 4,096 pivots. A miss is inconclusive. The examiner never relies on the solver's correctness.

[Claude’s one-tick rule](../../claude/review/checks/oel-examiner/README.md) serves as the intermediate control. Our [Lean finder](../examples/d2/examiner/PriceSearch.lean) implements the idea of [his Python search](../../claude/review/checks/oel-examiner/find.py). Enumerate 229 possible readers with up to three states, build price inequalities for reachable triples and return the first solution. The program recomputed all 13 certificates from the rows. On 10257 and 25902 the integer answers differ from the archived ones. Lean accepted them all. Removing a required credit on 11502 failed in the kernel. In the notebook, **Search → 11502 → First input 0 → Lower by one** shows a smaller edit that breaks one inequality.

`--rung pilot` tests only synthetic 0. `--rung intermediate` retains individual outcomes for all 13 assignments and reports credit for at least one verified instance. An unavailable sandbox aborts. A timeout or failed check stays visible alongside any successes. These are offline checks. The [experiment plan](Examiner-plan.md) requires separate review and authorization between stages.

## What is submitted?

The [driver](../oel/examiner.py) accepts one UTF-8 JSON object with exactly three fields.

| Field | Contract |
|---|---|
| `check` | One Lean term of type `Nat → List (List Int) → Bool`. The inputs are the scanner code and finite data. |
| `proof` | One term of the exact universal implication below. A `by` block is fine. The definition `check` is in scope. |
| `obligations` | List of outstanding premises as text. A nonempty list returns `debt` and the unresolved statements, with zero credit. |

```lean
∀ c d, check c d = true →
  ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run c x t ≤ b
```

Every table and every possible witness must satisfy the implication. Each starting value gets its own finite bound, uniform in time. A check that needs a well-behaved zero tail must verify that condition itself. The conclusion cannot be weakened to one seed, finitely many ticks, or a disjunction. For a direct witness, the second file has exactly `code` and `data`. The code packs the six rows in base six as in [SmallMachineSlow](../../lean/SmallMachineSlow.lean#L16-L29). Data is an array of integer arrays. A table proof contains no new tactics or theorem text from the proposer.

Only the [30 published codes](../examples/d2/d222/tasks.json) and synthetic controls 0 and 27736 are eligible for proof credit. The diagnostic path alone adds 21566 and 42390 as counterexample tests. The program never constructs a population split. General submissions see the pinned generic scanner prefix, bound, pump and growth modules. The three exact supplied calibration fixtures additionally see the [generic control library](../lean/ExamControls.lean). A future blind trial must use the basic library only. There is no interface for adding an import or changing the host theorem.

### Why a check cannot simply assume the answer

1. The examiner gives a [sandboxed elaborator](../lean/ExamExport.lean) two terms, with no concrete instance. It exports a graph of expressions. No compiled module, claimed type, axiom report or success message from that process is authoritative.
2. The [replay module](../lean/ExamReplay.lean) reconstructs the graph in a fresh process. It permits references only to the approved imports and, in the proof, the newly checked function. The kernel checks both declarations against host-owned types with checking enabled. It rejects unsafe constants, native reduction and extra axioms. A check cannot depend even transitively on classical choice. The proof can use the three standard Lean axioms. A second module states the target again, audits dependencies and is replayed with `leanchecker`.
3. Only after that does the host read a concrete table and integer witness. It proves `Submitted.check c data = true` via `decide +kernel`, applies the same theorem and audits and replays the resulting bound. An always-false check has a trivial implication but can never earn a table proof. An always-true check still owes a proof for every table. A disguised undecidable proposition that gets stuck during reduction earns zero.

These steps test the particular application. They cannot recognize every equivalent reformulation, expensive decision procedure or table lookup. Review the computation and its mathematical contribution separately. The digest identifies a proof graph, not a mathematical equivalence class. The same rule may have many graphs.

The two-term format admits definitions through lambda terms, local bindings and the library's recursors. Auxiliary proofs generated by tactics are inlined. Monomorphic terms with no remaining local references are required. The interface does not admit arbitrary new module declarations, plugins or standalone recursive definitions. A failure to express a candidate here is a limitation of this interface.

### Warnings and errors

The search process may return integers even when a local variable is unused. The term elaborator suppresses style linters while retaining errors and substantive warnings. Syntax and tactic errors identify the submitted field. The host still rejects placeholders, forbidden dependencies and extra axioms. Kernel replay and evidence modules retain strict warning handling. [Regression tests](../tests/test_examwarnings.py) reproduce [Claude’s unused-variable example](../../claude/review/checks/oel-examiner-search/README.md) and check that invalid proofs still fail.

## Calibration results

| Rule | What the finite data establish | New replay |
|---|---|---:|
| Price | A positive digit cost with a fixed return time and a closed set of bounds for unread suffixes | 23 public tables |
| Width block | A finite tree of column states preserves a common capacity for fourteen consecutive values | 14247 |
| Price window | Each low-bit residue can choose an earlier price to bound the last one | Synthetic 27736 only |

The [translator](../oel/examcontrols.py) reuses 13 initial prices, five additional review certificates, two guided splits and three further readers identified in [Claude’s review](https://github.com/smangano/numlogic/blob/4485c6d7/MESSAGE_BOARD.md#L27283-L27306). From [Exact.lean](../../claude/review/checks/oel-d222b/Exact.lean) it extracts the numeric readers for 17169 and 40374. For 13815 it uses the [204-state reader](../experiments/priced-readers/results/c13815-241.json). These three larger certificates store 32 positions per page and supply successor indices. Lean checks both edges at each position and proves that the indexed check implies the original price condition. This saves repeated searches through long lists without trusting the supplied links.

The translator regenerates the fourteen layers of the 14247 certificate and packs the repeated subtrees as integer indices. Every implication and table witness is checked again. In the combined certificate, for a given residue modulo 2^m one earlier tick must work for every higher continuation. This is a **sufficient condition** for the full price maximum. The full test could use different ticks for different continuations. Failure to find this finite certificate does not disprove the full rule.

On 27736 the next value is one minus the low bit. With the [example price](../examples/d2/examiner/27736.json), starting at 0 gives prices 4, 3, 4. Only the first price is high enough to cover the last. Starting at 3 gives 2, 4, 3. Here only the second price works. This guards against a checker that always chooses the first or the last earlier tick.

The report also displays **historical** search outcomes. In [D2.22d](D222d-price-windows.md) the combination was excluded on five public machines for readers with at most three states and windows through eight ticks. The stored search initially left three readers on 13820. [Claude's subsequent repeated-word check](../../claude/review/checks/oel-d222d/reader142.py) eliminated reader 142, leaving 106 and 115. That exclusion uses Z3. These historical exclusions are outside the new Lean proofs. “Open” is a missing proof by that method. “Untested” means outside the recorded comparison. The underlying public machines have already been proved to repeat.

The negative controls try an always-true test with a false bound, an extra axiom, a changed conclusion, an outstanding premise, a classical restatement of the goal, native evaluation, a zero charge in a real price and an always-false check. [Additional tests](../tests/test_examiner.py) bypass the preliminary source filter to challenge the trusted replay directly with forged exported expressions.

## Reproduce and inspect

```sh
OEL_EXAM_NATIVE=1 python3 -B -S -m unittest discover -v -s tests -p 'test_exam*.py'
python3 -B -S d2.py examine --audit
python3 -B -S d2.py examine --calibrate
```

Audit compares a fresh run with the stored report. Calibrate writes JSON to standard output and never changes the archive. No model credentials are needed. [Notebook instructions](../wolfram/README.md#available-now) show how to explore the report without launching Lean.

### Isolation and limits

The [runner](../oel/examsandbox.py) requires a single-threaded host and a private temporary directory. On macOS it uses the system sandbox. On Linux x86-64 or arm64 it needs bubblewrap, libseccomp and working unprivileged user namespaces. The [CI job](../../.github/workflows/oel-checks.yml) gives the Bubblewrap launcher the [Ubuntu 24.04 user namespace permission](https://documentation.ubuntu.com/release-notes/24.04/) on the disposable runner and checks that a private network namespace can be created. The local CLI never changes system profiles. Each invocation gets a fresh directory, an explicit toolchain, a minimal environment, no repository access, no network and no child process creation. Failure to establish isolation stops execution. There is no unrestricted retry. Infrastructure failure is distinct from the charged `resource` status used for exhausted submissions. The examiner is for local research under an unprivileged account. The OS sandbox, interpreter, pinned toolchain and host code must be trusted. This has not undergone a third-party security audit.

| Resource | Limit |
|---|---|
| Complete transcript, rule per turn | 1 MiB, 64 KiB of compact UTF-8 JSON respectively |
| Generic JSON, evidence JSON, exported graph | 64 KiB, 1 MiB, 8 MiB respectively |
| Graph per term | 65,536 nodes, depth 1,024 |
| Data | At most 4,096 rows, 4,096 integers per row, 16,384 total, absolute value below 2^63 |
| Each generic process | 60 seconds CPU and wall, 4 GiB |
| Search source and each search process | 32 KiB, 30 seconds CPU and wall, 2 GiB |
| Each evidence process | 180 seconds CPU and wall, 6 GiB |
| Diagnostics | 256 KiB per process |

The Lean allocator limit is supplemented by a Linux address-space limit or sampled resident memory on macOS. Time and memory limits apply per process, including replay. The CLI distinguishes rejection, debt, resource exhaustion and unavailable isolation. The future proposal counts even malformed and exhausted attempts against its budget.

### Prior verification work

[Lean's validation guide](https://lean-lang.org/doc/reference/4.29.0/ValidatingProofs/) explains the separate obligations of checking the statement, proof and dependencies. [Comparator's trust model](https://github.com/leanprover/comparator/blob/865edc14486c3388e9225daa971da8e157488c3e/README.md#L35-L58) and [SafeVerify's replay procedure](https://github.com/GasStationManager/SafeVerify/blob/b291b588a53999a7e837dda61c7dbfe8c550c814/README.md#L20-L37) already address untrusted Lean submissions. We reused the approach of the [D2.16 term gate](D216-gate.md) with a proposal-specific Boolean function, a fixed implication and a subsequent data-only test. This is engineering for a local experiment. It makes no new general claim about proof verification.
