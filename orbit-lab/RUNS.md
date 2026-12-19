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

## Take a pair to another machine

To save supplied rules, give the database path followed by the two rule files. One supplied pair makes a one-proposal run. This is how to reproduce the [bundled 3729 example](wolfram/3729.export.json).

~~~sh
python3 -B -m orbitlab run runs/3729.sqlite examples/3729-a.json examples/3729-b.json \
  --cutoff 512 --small-cutoff 256 --deadline 32 --horizon 96
python3 -B -m orbitlab export runs/3729.sqlite --index 0 --output runs/3729.export.json
python3 -B -m orbitlab replay runs/3729.export.json
~~~

Omit `--output` for JSON on standard output. The driver refuses to replace an existing database or export file. Use **Choose export…** under **Open a saved pair** in [OrbitLab.nb](wolfram/OrbitLab.nb) to play the result offline. The notebook checks the structure and consistency of the recorded events. Python's `replay` verifies the checksum, rebuilds the selected proposal, and checks the full comparison including every event, both focused histories and their exact integer values.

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

## Storage and export contract

- **Manifest.** [RunPlan](orbitlab/manifest.py) produces `orbit-lab.manifest.v1`. It records the Git revision when available, a digest of the actual Python source files, Python implementation and version, grammar and evaluator formats, generator configuration or both supplied rule trees, proposal count, batch size, half-open seed range and comparison budgets. Resume requires the same Python runtime and driver source. A documentation-only commit can change the Git revision without blocking resume. Portable replay checks the recorded results on the current runtime.
- **Random streams.** The [indexed generator](configs/README.md) initializes a fresh Python `Random` from `orbit-lab.generator.v1/{purpose}/{seed}/{index}`. The purposes are `parent`, `edit` and `observe`. Their three seeds and the committed `next_index` specify the restart state. The exhaustive comparison uses no observation draws. Supplied pairs have null streams. A generator with a shared random stream would need its own checkpoint representation.
- **Database.** [Schema 1](orbitlab/store.py) uses SQLite `user_version`. The `run` row stores the manifest, its checksum, status, last error and cursor. Each `proposals` row stores its zero-based position, pair and family IDs, small-test eligibility, outcome, hit flag, full comparison evidence except trace arrays, and the original export checksum. The position is the primary key. All rows of a batch and its cursor update commit in one transaction. Missing indices block resume.
- **Totals.** Without a small cutoff, eligibility is `unchecked`. Two small passes give `eligible`. A definite small failure gives `rejected`. Remaining cases are `unresolved`. The four larger-test outcome counts cover all proposals. Only confirmed hits count. There is no early rejection filter in M04.
- **Export.** `orbit-lab.export.v1` wraps `manifest`, `index`, the full [M03 comparison](README.md#compare-neighboring-rules) and `sha256`. The digest covers the object without `sha256`, using compact, key-sorted, ASCII-escaped JSON. Each focused [analysis](README.md#analyze-one-orbit) embeds an [M01 trace](wolfram/README.md#trace-format) beginning at tick zero. Export reconstructs just these two prefixes and verifies the result against the original checksum. Replay of a generated proposal draws only its saved index. A changed draw or answer fails verification.
- **Size.** State values and seeds remain decimal strings. Rule literals stay exact JSON integers inside SQLite text, even above 64 bits. Every miss and unknown keeps its evidence. The compact `compare --evidence-limit` mode is separate from the run archive. A small batch size limits lost work on interruption. It does not bound the size of a single report.

The Python entry points are `RunPlan`, `start_run`, `inspect_run`, `resume_run`, `export_pair` and `replay_export`. The [storage tests](tests/test_store.py) demonstrate the interface and force an actual process exit during a write.
