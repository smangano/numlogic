# M04 · Save, resume and reproduce a run

[Roadmap](../ROADMAP.md) · Requires [M03](M03-pairs.md)

**User story.** If a calculation stops overnight, I can resume it. If a result looks surprising, someone else can replay the exact case from the repository.

Add a local SQLite store with a schema version and portable JSON export. Save a manifest with code revision, interpreter version, grammar and evaluator versions, configuration, random stream states, budgets and seed ranges. Store ordered proposal positions, rejection counts, pair identities, edit ancestry, events and witnesses. Keep large integers exact across SQL and JSON. Retain enough information to reconstruct traces without storing every state of every run.

Commit completed batches and their restart positions atomically. Record explicit run status. Reject incompatible resumes with a clear reason. Keep local databases, temporary files and large reports out of Git. Commit tiny examples and expected summaries.

## Acceptance

- [x] Run a small fixed batch uninterrupted, interrupt a second copy partway through, then resume it. Compare proposal order, identities, witnesses, answers and aggregate counts. Exclude only documented timing and host fields.
- [x] Resume a completed run without creating duplicate records. Change a grammar weight or deadline and confirm that it cannot silently continue the old run.
- [x] Export one pair and replay it in an empty directory with no database. Include a state larger than 64 bits. The replay agrees exactly.
- [x] Show how to inspect a failed or incomplete run and recover its last committed batch.
- [x] Open an exported pair in the Wolfram Notebook without a database connection. Preserve tick zero, exact states and event provenance. Use the same trace format as M01 inside the versioned run export.

**Stop here.** Single-process local execution is sufficient. Provide the manifest and export contract for [M05](M05-baseline.md).

## Handoff 2026-12-19

**Complete.** Verified [7681e84](https://github.com/smangano/numlogic/commit/7681e84) in a clean checkout on macOS ARM64. The [run guide](../RUNS.md) gives the commands and [storage and export contract](../RUNS.md#storage-and-export-contract). The [offline viewer](../wolfram/README.md#open-a-saved-pair) opens the [example exported by 53d524d](../wolfram/3729.export.json).

Run from `orbit-lab/` with a fresh database path.

~~~sh
python3 -B -m unittest discover -s tests
/usr/bin/python3 -B -m unittest discover -s tests
mkdir -p runs
python3 -B -m orbitlab run runs/seven.sqlite --generate configs/demo.json --count 7 --batch-size 2 --max-batches 1 --cutoff 32 --small-cutoff 4 --deadline 4
python3 -B -m orbitlab inspect runs/seven.sqlite
python3 -B -m orbitlab resume runs/seven.sqlite
python3 -B -m orbitlab export runs/seven.sqlite --index 3 --output runs/three.export.json
python3 -B -m orbitlab replay runs/three.export.json
python3 -B -m orbitlab replay wolfram/3729.export.json
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test-analysis.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
git diff --exit-code --stat
~~~

- Python 3.15.2 and 3.9.6 each passed 84 tests. The [normal checkpoint example](../tests/fixtures/seven-proposals.json) paused at index 2, then completed with seven proposals, two eligible, five rejected and zero hits. Index 3 gave `one_pass` but failed the smaller test.
- [Storage tests](../tests/test_store.py) force an exception, a keyboard interrupt and a process exit during a batch. The hard exit leaves SQLite pages to recover. Inspection found the four committed rows. Resume produced all eight exports and the same final summary as the uninterrupted run. All fields were compared. Inspection uses SQLite query-only mode so the engine can still recover a rollback journal.
- [Command tests](../tests/test_run_cli.py) cover repeated resume, changed grammar weights and deadline, and replay with the database and source files gone. Replay detected a changed trace and rejected altered evidence even when its checksum was recomputed. The supplied example also verified under Python 3.9.6 in a directory containing only the JSON, using the package on `PYTHONPATH`.
- Wolfram 15.0.1 passed 66 integrated checks. Rebuilding the notebook left no diff. In a separate copy of just `wolfram/`, `"$kernel" -noinit -noprompt -script test.wls` passed 33 checks. Saved button actions and native rendering preserved 504 at tick zero, B's descent to 0 at tick 1, A's miss at tick 32 and its exact 105-bit state at tick 96. Live clicks and native file dialogs were outside the automated tests.

**Decisions and limits.** One writer owns a database. By default each proposal keeps full M03 evidence except the two reconstructible state arrays. Large failure lists can still use substantial storage. The M03 generator restarts from the three seeds and the next zero-based proposal index. Runtime or driver source changes block ordinary resume. The replay command checks arithmetic independently of the original machine. The notebook displays recorded evidence. No acceptance failures remain.

**Next eligible milestone** is [M05](M05-baseline.md). Its historical generator must retain its own random draw sequence, rejection history, deduplication and one-based eligible-pair numbering. M04 keeps every indexed proposal, so its counts are not the historical experiment.

### PR 9 review follow-up

[d4a5442](https://github.com/smangano/numlogic/commit/d4a5442) addresses the [three review comments](https://github.com/smangano/numlogic/pull/9). [Saved runs](../RUNS.md) can stop after small-range rejection, cap evidence and record a deliberate runtime change. A database becomes visible under the requested name only after initialization succeeds.

To reproduce the storage check, use a new directory and run both commands from `orbit-lab/`. The measurements below compare the original implementation at [506dd67](https://github.com/smangano/numlogic/commit/506dd67) with the review changes on the same Mac. Timing is a single local observation.

~~~sh
mkdir -p runs
python3 -B -m orbitlab run runs/all.sqlite --generate configs/demo.json --count 300 --cutoff 4096 --small-cutoff 256 --deadline 32
python3 -B -m orbitlab run runs/bounded.sqlite --generate configs/demo.json --count 300 --cutoff 4096 --small-cutoff 256 --deadline 32 --stop-on-reject --evidence-limit 3
~~~

| Run | Database bytes | Elapsed | Eligible | Rejected | Larger tests skipped |
|---|---:|---:|---:|---:|---:|
| Original | 228,851,712 | 17.6 s | 53 | 247 | 0 |
| Both options | 1,228,800 | 1.9 s | 53 | 247 | 247 |

All 300 ordered identities, eligibility decisions and hit flags matched and all 300 bounded exports replayed. All 53 eligible comparisons and focused traces agreed. This sample had no hits. The [bounded-run tests](../tests/test_bounded_runs.py) also check a confirmed hit, an unresolved baseline and a failure paired with an unknown.

The [storage tests](../tests/test_store.py) check interrupted initialization, a competing file, version-1 migration, changed runtime history and rollback. A separate seven-proposal run started on Python 3.9.6 with schema 1. It switched to 3.15.2 at index 2 and back to 3.9.6 at index 6. Each switch required explicit authorization. The first export stayed byte-identical and every index replayed. The last-proposal check cannot establish that all future draws will agree.

In a clean copy, 94 tests passed per Python version, with 70 integrated and 33 standalone Wolfram checks. The viewer labels skipped ranges and handles a focused event outside a capped list. The original offline export still opens and the notebook rebuild is byte-identical.
