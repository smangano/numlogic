# D2.3 · Persistent mathematical memory

[Orbit Evolution Lab](../README.md) · [Programs](D2-language.md) · [Proof rules](D2-proof.md) · [Wolfram notebook](../wolfram/D2Memory.nb) · [Example history](../examples/d2/memory.json)

**What did the failure change?** The lab can select a new comparison by testing it against a previous counterexample. It can also reuse a definition from an unsuccessful attempt or combine two earlier proofs. The [paired comparison](#did-retaining-a-helper-change-the-outcome) checks the accounting for trying a supplied definition first. The [counterexample experiment](D2-counterexamples.md) measures how many checks earlier failures save across different expressions.

## Follow one definition

Open [D2Memory.nb](../wolfram/D2Memory.nb) and choose **Evaluation → Evaluate Notebook**. The [fixture](../oel/d2demo.py) supplies the questions, candidate vocabulary and imports. The response rule selects the comparison in #6. Lean checks the submitted mathematics.

Start with three measurements of a finite bit string. Each starts at zero and processes bits in the given order. If the current value is $u$ and the next bit is $b$, the updates are

| Measurement | Update | Result on the word 101 |
|---|---|---|
| Zero | $2u$ | 0 |
| Append | $2u+b$ | 5 |
| Fill | $2u+1$ | 7 |

All three use the same helper, `double`. The example records the following history.

| Event | What happened | What a later program may use |
|---|---|---|
| 1–2 | Save and protect `double` before any proof wins. | Its code and type. Protection reserves a place for future consideration. |
| 3 | Compare doubling with tripling, starting at zero. Both stay zero. Equality alone fails as an induction hypothesis because equal inputs of 1 give 2 and 3. | The submitted proof remains **open**. The code is available. |
| 4 | Import `double` from #3 and ask if Append equals Fill. Lean refutes it on the single bit 0. | The counterexample and the executable definitions survive together. |
| 5–6 | Import `double` from #4 for Zero ≤ Append, and from #3 for Append ≤ Fill. The second comparison responds to the failure at #4. | Two separately checked inequalities on all finite words. |
| 7 | Derive Zero ≤ Fill. | Lean uses both results in `Int.le_trans`. |
| 8 | Save an unrelated parity helper that the program never calls. | The library keeps it even with zero uses. |
| 9–12 | Apply the same measurement to the countdown and its three altered tables. | The original meets the width deadline. Each control fails on seed 1 with orbit 1 → 1. |
| 13 | Change one state price in the valid certificate for #9. | Lean rejects that submission. The theorem at #9 remains proved. |
| 14 | Ask if Append < Fill. It passes #4’s example because $0 < 1$. | Lean refutes it on the empty word. Both measurements start at zero. |

Select #3, choose **Connections** and move the history slider from 3 to 6. Now jump to #6. Its parent, source of code and proof dependencies answer three different questions. At #7 follow the two premises. The view only shows events through the selected time. For a blind handoff, export a physical prefix since the slider can move forward again.

## Which failures were addressed?

Under **Evidence**, compare #6 and #14. Both respond to #4 and agree on its counterexample, the single zero digit. Their universal conclusions differ. The [response check](../oel/d2response.py) preserves the same two folds, definitions, seeds and domain. It recomputes the old failure and both values on the witness, then checks the proposed change of relation. The link grants no proof status. The journal also records compatible changes that still fail the witness.

For an open closure obligation, the check repeats the old failure and tests whether the replacement comparison meets the D2.2 rule for initial values and preservation under **both** digit updates. In #3 the slopes differ. Changing the relation alone cannot close that obligation. In particular #6 addresses #4, not the open induction in #3.

Use `memory respond` to try equality, weak order and strict order in that order, skipping the old relation. It submits the first locally successful alternative to the usual proof checker. If none passes, it reports that limit. Use `memory attempt ... --responds-to N` to submit a particular revision yourself. Here is a way to reproduce both outcomes after running the demo below.

~~~sh
python3 -B d2.py memory respond "$work/live.db" 4 --title 'First local repair' --origin manual
python3 -B d2.py memory show "$work/live.db" 14 --field claim > "$work/strict.json"
python3 -B d2.py memory attempt "$work/live.db" "$work/strict.json" --responds-to 4 \
  --title 'Try strict order' --origin manual
~~~

## Resume before the next proof

Run these commands from `orbit-evolution-lab/` with Python 3 and the repository's pinned Lean toolchain. The notebook works offline from the bundled JSON.

~~~sh
work=$(mktemp -d)
python3 -B d2.py memory verify examples/d2/memory.json --replay
python3 -B d2.py memory demo "$work/live.db"
python3 -B d2.py memory list "$work/live.db" --status open
python3 -B d2.py memory library "$work/live.db" --at 6
python3 -B d2.py memory export "$work/live.db" --at 6 > "$work/before.json"
python3 -B d2.py memory restore "$work/branch.db" "$work/before.json"
python3 -B d2.py memory compose "$work/branch.db" 5 6 --title 'Both bounds' --origin 'manual'
python3 -B d2.py memory export "$work/branch.db" --at 6 > "$work/again.json"
cmp "$work/before.json" "$work/again.json"
~~~

The two journals now share a prefix. The independent continuation cannot read the original events after #6 through its journal. A fresh `demo` records its own costs and timestamps, so its head changes. `restore` preserves the exact head, replays every checked result and publishes a new database only after the full prefix fits. Supply `--head` to `verify` or `restore` to require a separately saved checkpoint ID.

## Add your own work

~~~sh
python3 -B d2.py memory init "$work/new.db"
python3 -B d2.py memory attempt "$work/new.db" examples/d2/law.json \
  --origin 'manual' --title 'Digits bounded by ones'
python3 -B d2.py memory note "$work/new.db" 'Try the same update on lengths' \
  --origin 'manual' --title 'A possible reuse' --parent 1
echo '{"defs":[],"body":["call","twice",["length",["input"]]]}' > "$work/draft.json"
python3 -B d2.py memory save "$work/new.db" "$work/draft.json" \
  --origin 'manual' --title 'Twice the length' --parent 2 --use 1 double twice
python3 -B d2.py memory show "$work/new.db" 3 --field program > "$work/program.json"
python3 -B d2.py eval "$work/program.json" 101 --word
python3 -B d2.py memory protect "$work/new.db" 3 twice --origin 'manual' \
  --reason 'Reusable even without a deadline proof' --partner 'Length estimates'
python3 -B d2.py memory export "$work/new.db" > "$work/view.json"
~~~

The evaluation gives 6. After loading the notebook, use `D2MemoryView["/absolute/path/to/view.json"]` or `D2MemoryHistory[3, path] // Dataset`. A review is a new event. Up to 12 distinct helper IDs may be protected at a time. A release needs the original program number and name, a reason and Sal's explicit attribution. This is a local record of a decision. It does not authenticate the person at the keyboard. Releasing a helper leaves every prior version available.

## What is safe to reuse?

- **Declared parents** record where an idea came from. Multiple `--parent` arguments are allowed. A note can describe an observation or a mathematical claim outside the language. It has no proof status.
- **Imported definitions** come from `--use EVENT NAME ALIAS`. Each submission can import one helper with its transitive dependencies. The [index](../oel/d2helpers.py) normalizes function names and typed parameter positions. A name change preserves identity. A changed update or dependency gets a new identity. Program ordering and aliases remain in the archive. Structural reachability from the entry expression includes both branches of a conditional. Reachability alone does not show that a particular evaluation ran that code. The library reports occurrences and explicit imports separately.
- **Proof dependencies** are assigned by the checker. [Transitivity](../oel/d2compose.py) accepts two direct, proved D2.2 weak word inequalities with identical ordered definitions and exactly matching middle folds, including their initial values. It regenerates both proofs and checks the derived theorem in Lean. A second rule, [weakening](D2-proof-memory.md), accepts one direct proof of strict inequality or equality and derives its weak form on the very same folds. Neither rule accepts scanner deadlines or chains of prior compositions.
- **Failures** retain the proposed evidence, failed obligation and any checked witness. An attempted import with an incompatible alias or an unsuitable composition records the request without granting a dependency. Invalid JSON, missing event numbers and ill-typed standalone inputs fail before admission. `attempt --evidence FILE` checks a packet against the independently specified completed claim. A rejected submission or checker error returns exit code 1 after writing the record. Inspect the returned status to distinguish an open question from a verified refutation.

## Integrity and limits

The [SQLite journal](../oel/d2journal.py) stores identical content bundles once and charges each occurrence for its metadata. A short write transaction enforces a logical budget of 64 MiB by default, adjustable with `--bytes` on creation. It measures canonical JSON bytes, excluding SQLite pages and temporary Lean files. A full store refuses the append and preserves the previous head. Keep local databases outside Git, for example under `runs/`. The notebook and JSON verifier accept snapshots up to 32 MiB. Export earlier prefixes for larger runs. Exported JSON repeats each event's contents and can be larger than the database budget.

Each event includes a UTC timestamp, elapsed milliseconds before writing, origin, exact typed subject, evidence where applicable and a SHA-256 link to its predecessor. The [integrity check](../oel/d2audit.py) checks hashes, earlier references, helper imports, protection rules and regenerated source. Hashes detect changes relative to a known head. They cannot establish authorship. **Use `--replay` for mathematical verification.** The checker regenerates Lean from typed data, compares against the recorded source, checks the [semantic module](../../lean/OELCountdown.lean) digest and runs the D2.2 kernel replay and axiom audit. It never runs submitted source text. Python validation and translation remain trusted. Unchecked records remain historical observations.

## Reading a replay report

A plain export carries the historical verdicts. **Recorded as proved** tells you what the journal says. A dated **Lean replay reported** label identifies an export whose accompanying report lists that event. The driver creates a report only after fresh replay of every recorded proof and refutation. The [report](../oel/d2receipt.py) binds the ordered event IDs and statuses, history head, toolchain, semantic module and UTC time. It lives outside the append-only history. Restoring a checkpoint restores the events and drops the old report.

~~~sh
python3 -B d2.py memory export "$work/live.db" --replay > "$work/replayed.json"
python3 -B d2.py memory verify examples/d2/memory.json --replay --receipt > "$work/rechecked.json"
~~~

An offline viewer cannot authenticate a replay. The driver rejects stale or incomplete reports and never skips proof checking on account of an attached report. The dated label and comparison are visible at **Latest** only. The bundled history head is `17bc08f89f0e416f024ff1e7a3811526391939cfce20d10d47e8a8730a017dc2`.

## Did retaining a helper change the outcome?

The [review of D2.3](https://github.com/smangano/numlogic/commit/8ddb43b) pointed out that a definition can appear throughout a proof history and still be dispensable. The [comparison](../oel/d2pairs.py) checks two separate questions.

1. **Can we recover the same conclusion directly?** For #5, #6 and #7, expand ordinary helper calls and remove unused definitions. Lean proved each resulting statement by induction without importing `double` or citing earlier proofs. The explicit composition at #7 uses #5 and #6, but direct induction works too. This test exhibits an alternative proof. Failure to find one would leave the question open.
2. **Does retrieval change which runs find a proof by a fixed budget?** Compare matched searches on a single known deadline. Each pair shares the same scanner, D2.2 rule, proposal limit and seeded ordering of all 132 [fresh updates](../oel/d2screen.py). One side spends its first slot on the supplied update, then tries fresh candidates. The other starts immediately with fresh candidates. The fresh order never excludes rediscoveries or alternative proofs. The comparison allows different definitions to prove the same deadline.

### Checking how the supplied first proposal is charged

Open **Comparison** and adjust the proposal limit. These counts are cumulative successes out of 16 orders of the same pool on **one** problem.

| Proposal limit | Without history | Try `advance` first | Try `append` first |
|---:|---:|---:|---:|
| 1 | 0 | 16 | 0 |
| 8 | 1 | 16 | 1 |
| 15 | 4 | 16 | 2 |
| 133 | 16 | 16 | 16 |

The controls deliberately make the expected effect clear. We supplied the exact counting update from #10, a failed deadline on another table. That update was already known to work at #9. It succeeds in one proposal. The distracting update from #4 moves each fresh success one slot later. At 15 proposals it costs two successes. The control side still rediscovers the counting rule under the full budget. These 16 orders cannot tell us how often a learned policy would select useful memories on new problems.

The [plan](../examples/d2/pair-plan.json) fixes the scanner rows and start, helpers, direct checks, seeds and cap. Fresh proposals are ordered by a digest of the format tag, seed and proposal index. Every update examined costs one slot, including retrieval and duplicates. Each run stops at the first candidate that meets the additive rule, exhaustion or the cap. Every distinct positive candidate and direct reconstruction must pass Lean or the entire comparison aborts. Proof replay is shared after search. The budget measures proposals, not elapsed time. Absence of a hit leaves the deadline undecided by that search.

~~~sh
python3 -B d2.py memory compare examples/d2/memory.json examples/d2/pair-plan.json \
  --check examples/d2/comparison.json
~~~

Omit `--check` to emit a fresh report. In a custom plan, give the target only `rows` and `start`. Each selected definition must take an integer and a bit and return an integer. Retrieval imports its dependencies without its enclosing claim, verdict or prices. A custom helper can exceed the fresh grammar. Report that asymmetry when interpreting results. The [saved report](../examples/d2/comparison.json) identifies the input history, plan, proposal pool, winning programs and first successful slots. Use `D2MemoryView[historyPath, comparisonPath]` to load a matching pair. The comparison independently checks its new successes. Use `memory verify --replay` for the underlying history.

## Acceptance and handoff

Refined from [merged PR #138](https://github.com/smangano/numlogic/commit/e8aa919) on Apple silicon with Python 3.15.2 and Lean 4.29.0. The 14-event fixture took 19.0 seconds locally. Fresh replay of four proofs and five refutations took 17.9 seconds. Rebuilding the 32 matched pairs and checking six distinct successful programs took 2.5 seconds. The [tests](../tests/test_d2memory.py) cover restarts, quota rollback, altered exports, protection limits and the separation of responses from proof dependencies.

~~~sh
python3 -B -m unittest discover -s tests
WolframKernel -noinit -noprompt -script wolfram/D2MemoryTest.wls
WolframKernel -noinit -noprompt -script wolfram/D2CountdownTest.wls
~~~

[D2.4](D24-evolution.md) follows this checkpoint. Before evaluating evolution, freeze the policy, tasks, budgets and seeds. Keep fresh proposals available on both sides. Compare matched successes and losses at those budgets, and record the alternatives found when memory is withheld. An import count alone cannot show whether a policy improved discovery.
