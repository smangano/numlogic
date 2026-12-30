# D2.3 · Persistent mathematical memory

[Orbit Evolution Lab](../README.md) · [Programs](D2-language.md) · [Proof rules](D2-proof.md) · [Wolfram notebook](../wolfram/D2Memory.nb) · [Example history](../examples/d2/memory.json)

**Can a failed proof contribute to a later success?** The lab can now keep a program from an unsuccessful attempt, call one of its definitions in a later program and show exactly where that happened. It can also combine two earlier proofs. These are different kinds of reuse.

## Follow one definition

Open [D2Memory.nb](../wolfram/D2Memory.nb) and choose **Evaluation → Evaluate Notebook**. The example is a hand-written integration test. The [fixture](../oel/d2demo.py) chooses the questions and which definitions to reuse. Lean checks the submitted mathematics.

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
| 5–6 | Import `double` from #4 for Zero ≤ Append, and from #3 for Append ≤ Fill. The second idea also credits #4 as a parent. | Two separately checked inequalities on all finite words. |
| 7 | Derive Zero ≤ Fill. | Lean uses both results in `Int.le_trans`. |
| 8 | Save an unrelated parity helper that the program never calls. | The library keeps it even with zero uses. |
| 9–12 | Apply the same measurement to the countdown and its three altered tables. | The original meets the width deadline. Each control fails on seed 1 with orbit 1 → 1. |
| 13 | Change one state price in the valid certificate for #9. | Lean rejects that submission. The theorem at #9 remains proved. |

Select #3, choose **Connections** and move the history slider from 3 to 6. Now jump to #6. Its parent, source of code and proof dependencies answer three different questions. At #7 follow the two premises. The view only shows events through the selected time. For a blind handoff, export a physical prefix since the slider can move forward again.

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
- **Proof dependencies** are assigned by the checker. The first [composition rule](../oel/d2compose.py) accepts two direct, proved D2.2 word inequalities with identical ordered definitions and exactly matching middle folds, including their initial values. It regenerates both proofs and checks the derived theorem in Lean. Scanner deadlines, strict inequalities and chains of prior compositions are outside this rule.
- **Failures** retain the proposed evidence, failed obligation and any checked witness. An attempted import with an incompatible alias or an unsuitable composition records the request without granting a dependency. Invalid JSON, missing event numbers and ill-typed standalone inputs fail before admission. `attempt --evidence FILE` checks a packet against the independently specified completed claim. A rejected submission or checker error returns exit code 1 after writing the record. Inspect the returned status to distinguish an open question from a verified refutation.

## Integrity and limits

The [SQLite journal](../oel/d2journal.py) stores identical content bundles once and charges each occurrence for its metadata. A short write transaction enforces a logical budget of 64 MiB by default, adjustable with `--bytes` on creation. It measures canonical JSON bytes, excluding SQLite pages and temporary Lean files. A full store refuses the append and preserves the previous head. Keep local databases outside Git, for example under `runs/`. The notebook and JSON verifier accept snapshots up to 32 MiB. Export earlier prefixes for larger runs. Exported JSON repeats each event's contents and can be larger than the database budget.

Each event includes a UTC timestamp, elapsed milliseconds before writing, origin, exact typed subject, evidence where applicable and a SHA-256 link to its predecessor. The [integrity check](../oel/d2audit.py) checks hashes, earlier references, helper imports, protection rules and regenerated source. Hashes detect changes relative to a known head. They cannot establish authorship. **Use `--replay` for mathematical verification.** The checker regenerates Lean from typed data, compares against the recorded source, checks the [semantic module](../../lean/OELCountdown.lean) digest and runs the D2.2 kernel replay and axiom audit. It never runs submitted source text. Python validation and translation remain trusted. Unchecked records remain historical observations.

## Acceptance and handoff

Built from [merged PR #137](https://github.com/smangano/numlogic/commit/c9ceff5) on Apple silicon with Python 3.15.2 and Lean 4.29.0. The 13-event fixture took 14.6 seconds locally. Fresh replay checked four proofs and four refutations. Restoring through #6 and recomposing #7 left the first six events byte-identical. The [memory tests](../tests/test_d2memory.py) also cover restarts, quota rollback, altered exports, protection limits and the separation of failed attempts from proof dependencies.

~~~sh
python3 -B -m unittest discover -s tests
WolframKernel -noinit -noprompt -script wolfram/D2MemoryTest.wls
WolframKernel -noinit -noprompt -script wolfram/D2CountdownTest.wls
~~~

D2.3 establishes that a later program **can** use surviving definitions and checked results. The example supplies the imports. It leaves the choice of what to retrieve and recombine to D2.4. Determining whether a helper improved discovery will require matched runs with and without it.
