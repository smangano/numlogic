# Save, resume and verify an Orbit Lab run

[Project guide](README.md) · [Wolfram viewer](wolfram/README.md#open-a-saved-pair) · [M04 checks](milestones/M04-replay.md)

A **proposal** is one ordered pair of rules and its comparison. A **batch** is the group of proposals that SQLite saves together. Each run uses one local database and one writer. A portable export contains one proposal, everything needed to repeat it, and two exact traces.

## Pause and resume seven proposals

Run the commands in this guide from `orbit-lab/` with Python 3.9 or later. Use new filenames each time. The `runs/` directory is ignored by Git.

~~~sh
mkdir -p runs
python3 -B -m orbitlab run runs/seven.sqlite --generate configs/demo.json \
  --count 7 --batch-size 2 --max-batches 1 --cutoff 32 --small-cutoff 4 --deadline 4
python3 -B -m orbitlab inspect runs/seven.sqlite
python3 -B -m orbitlab resume runs/seven.sqlite
python3 -B -m orbitlab export runs/seven.sqlite --index 3 --output runs/three.export.json
python3 -B -m orbitlab replay runs/three.export.json
~~~

The first command that runs the driver pauses after one batch. Proposal indices start at zero, so indices 0 and 1 are available and `next_index` is 2. Resume commits two more pairs, then two more, then the last one. A second resume of a completed run returns its summary without adding rows.

| [Expected summary](tests/fixtures/seven-proposals.json) | Next index | Eligible | Rejected | Hits |
|---|---:|---:|---:|---:|
| Paused | 2 | 1 | 1 | 0 |
| Complete | 7 | 2 | 5 | 0 |

At index 3 only one rule passes the large test, but the pair already failed the small test. Its `outcome` is `one_pass` and its `hit` is false. Every proposed pair is kept, including rejected pairs and duplicate pair IDs. Each occurrence contributes to the **proposal count**. The historical selection and duplicate filters belong to [M05](milestones/M05-baseline.md).

## Skip ineligible pairs and limit stored evidence

The default run tests every start and stores every miss and unknown. When you only need to find hits, you can save work and disk space with two independent settings.

~~~sh
python3 -B -m orbitlab run runs/screen.sqlite --generate configs/demo.json \
  --count 7 --cutoff 32 --small-cutoff 4 --deadline 4 --stop-on-reject --evidence-limit 3
python3 -B -m orbitlab export runs/screen.sqlite --index 3 --output runs/rejected.export.json
python3 -B -m orbitlab replay runs/rejected.export.json
~~~

- **`--stop-on-reject`** first tests both rules on all starts below `--small-cutoff`. If either rule has a definite miss, the pair cannot be a hit. The driver saves the small test and skips the rest. An unknown without a definite miss still requires the larger sweep. If supplied, `--focus-seed` must fit in the small range so the saved traces always come from tested starts.
- **`--evidence-limit N`** keeps the first N misses and first N unknowns for each rule. N must be positive. Counts, minimum-failure checks and the two focused traces still cover the actual sweep. Use this when you can forgo the remaining individual event records.

In this example five of seven larger tests are skipped. Index 3 has `hit=false` and `outcome="not_tested"`. Its `orbit-lab.baseline.v1` record gives the measured cutoff of 4. The manifest preserves the requested cutoff of 32. A complete large sweep with capped lists uses `orbit-lab.comparison-summary.v1`. The [offline viewer](wolfram/README.md#open-a-saved-pair) labels both cases.

Python accepts `RunPlan(..., stop_on_reject=True, evidence_limit=3)`. Both settings are persisted in the manifest. Resume inherits them by default. An explicit `--no-stop-on-reject` or different evidence limit must agree with the original plan.

## Take a pair to another machine

To save supplied rules, give the database path followed by the two rule files. One supplied pair makes a one-proposal run. This is how to reproduce the [bundled 3729 example](wolfram/3729.export.json).

~~~sh
python3 -B -m orbitlab run runs/3729.sqlite examples/3729-a.json examples/3729-b.json \
  --cutoff 512 --small-cutoff 256 --deadline 32 --horizon 96
python3 -B -m orbitlab export runs/3729.sqlite --index 0 --output runs/3729.export.json
python3 -B -m orbitlab replay runs/3729.export.json
~~~

Omit `--output` for JSON on standard output. The driver refuses to replace an existing database or export file. Use **Choose export…** under **Open a saved pair** in [OrbitLab.nb](wolfram/OrbitLab.nb) to play the result offline. The notebook checks the structure and consistency of the recorded events. Python's `replay` verifies the checksum, repeats the selected proposal with its original stopping and evidence settings, and checks the complete saved record including both focused histories.

To verify from an empty folder with just the JSON and the package available on the Python path, run

~~~sh
lab="$PWD"
empty=$(mktemp -d)
cp wolfram/3729.export.json "$empty/"
(cd "$empty" && PYTHONPATH="$lab" python3 -B -m orbitlab replay 3729.export.json)
~~~

The end of A's trace is exactly $504 \times 2^{96}$, a 105-bit integer. B reaches zero at tick 1. Neither replay nor playback needs the original rule files, generator configuration file or database. Replay defaults to local ceilings of 65,536 seeds per rule and 65,536 ticks. Raise `--max-seeds` or `--max-steps` explicitly for a larger trusted calculation. The checksum detects changes to a file. It does not identify who created it or limit the cost of evaluating its rules.

## Recover an interrupted calculation

Inspect the database before restarting. The summary includes `status`, `error`, `next_index`, aggregate `counts` and the original `manifest`. The cursor is the first **uncommitted** proposal. Earlier entries can be exported immediately. An unfinished batch is evaluated again in full.

| Status | Action |
|---|---|
| `paused` | A batch limit or a handled Ctrl-C stopped the run. Use `resume`. |
| `running` | The writer may still be active. If it exited abruptly, SQLite recovers the last commit when the file reopens. Confirm the old process is gone before resuming. |
| `failed` | Read `error`, correct the underlying problem, then resume with the same inputs. A persistent error will recur at that batch. |
| `complete` | Inspect or export any proposal. Resume is idempotent. |

Keep the database and its SQLite sidecar files together on a writable local filesystem so SQLite can recover after a hard stop. Only run one writer at a time. Inspection and export use a consistent snapshot with application writes disabled.

~~~sh
python3 -B -m orbitlab inspect runs/seven.sqlite
python3 -B -m orbitlab resume runs/seven.sqlite --max-batches 1
~~~

The saved settings are sufficient to resume. Optional rule files, generator, count, batch size and budget options on `resume` are assertions. For example, `resume runs/seven.sqlite --deadline 5` refuses the change even after completion. A changed generator weight in a supplied `--generate` file also fails. Without that option the driver uses the stored configuration, so editing the original file cannot silently change a running experiment. Start a separate database to change the experiment.

### Resume after a Python or driver update

By default the Python implementation and version and the driver source digest must match the last committed runtime. If the old environment is unavailable and you accept a change, use

~~~sh
python3 -B -m orbitlab resume runs/seven.sqlite --allow-runtime-change
~~~

The driver repeats the last committed proposal when one exists. A mismatch blocks resume. Agreement on one proposal cannot guarantee that all future draws will agree across runtimes. The override still requires compatible file formats and unchanged experimental settings.

`inspect` retains the original manifest. Its separate `runtime_changes` list records each new Python version and driver revision and digest, starting at the first index committed under that runtime. A failed batch leaves the previous runtime in force. Each export identifies the runtime for its own index. A completed run adds no transition.

## Storage and export contract

- **Manifest.** [RunPlan](orbitlab/manifest.py) produces `orbit-lab.manifest.v1`. It records the Git revision when available, a digest of the actual Python source files, Python implementation and version, grammar and evaluator formats, generator configuration or both supplied rule trees, proposal count, batch size, half-open seed range and comparison budgets. A documentation-only commit can change the Git revision without blocking resume. Portable replay checks the recorded results on the current runtime.
- **Random streams.** The [indexed generator](configs/README.md) initializes a fresh Python `Random` from `orbit-lab.generator.v1/{purpose}/{seed}/{index}`. The purposes are `parent`, `edit` and `observe`. Their three seeds and the committed `next_index` specify the restart state. The exhaustive comparison uses no observation draws. Supplied pairs have null streams. A generator with a shared random stream would need its own checkpoint representation.
- **Database.** [Schema 2](orbitlab/store.py) uses SQLite `user_version`. The `run` row stores the manifest and runtime changes under a checksum, status, last error and cursor. Each `proposals` row stores its zero-based position, pair and family IDs, eligibility, outcome, hit flag, retained evidence except trace arrays, and the original export checksum. The position is the primary key. All rows of a batch, runtime changes and the cursor commit in one transaction. Missing indices block resume. Schema 1 remains readable and upgrades with the first committed change of runtime.
- **Creation.** The driver initializes a temporary database, closes it and publishes it with a hard link in the same directory. Use a local filesystem that supports hard links. An interrupted initialization leaves the requested name free. If an older run left a schema-0 file, check the path and use a fresh filename.
- **Totals.** Without a small cutoff, eligibility is `unchecked`. Two small passes give `eligible`. A definite small failure gives `rejected`. Remaining cases are `unresolved`. The four larger-test outcome counts plus `not_tested` when early stopping is enabled cover all proposals. Only confirmed hits count.
- **Export.** `orbit-lab.export.v1` wraps `manifest`, `index`, the recorded [comparison](README.md#compare-neighboring-rules) and `sha256`. The digest covers the object without `sha256`, using compact, key-sorted, ASCII-escaped JSON. Each focused [analysis](README.md#analyze-one-orbit) embeds an [M01 trace](wolfram/README.md#trace-format) beginning at tick zero. Export reconstructs just these two prefixes and verifies the result against the original checksum. Replay of a generated proposal draws only its saved index. A changed draw or answer fails verification.
- **Size.** State values and seeds remain decimal strings. Rule literals stay exact JSON integers inside SQLite text, even above 64 bits. A small batch size limits lost work on interruption. The evidence limit bounds the number of retained summaries, while individual values and focused traces can still be large.

The Python entry points are `RunPlan`, `start_run`, `inspect_run`, `resume_run`, `export_pair` and `replay_export`. The [storage tests](tests/test_store.py) demonstrate the interface and force an actual process exit during a write.
