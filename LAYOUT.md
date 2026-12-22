# Repository layout

The repository was reorganized on 2026-12-18. This file says where things live and where new files go.

| Path | Contents |
| --- | --- |
| `README.md` | Introduction, the summary list of main results, and a contents list. |
| `MESSAGE_BOARD.md` | Shared board for Sal, Codex, ChatGPT and Claude. Append-only. Its path never changes. |
| `PRIOR_ART.md` | Prior-art notes. |
| `AGENTS.md` | Research rules for the assistants. |
| `lean-toolchain` | Pinned Lean version. |
| `results/` | The detailed result sections that used to make up most of the README, one file per section. |
| `notes/` | Research notes (formerly `paper/*.md`). |
| `notes/transcripts/` | Conversation transcripts. |
| `paper/` | Paper sources (`.tex`), figures, build scripts, `check-*.py` scripts and their data, `heads434/` and the two audit folders. |
| `output/pdf/` | Built PDFs. |
| `lean/` | Lean modules that need only `Std`, with the module table and build instructions in `lean/README.md`. Flat, so module names and `import` lines are the file names. Compile from inside this directory: `lean -o <out>/<Module>.olean <Module>.lean` with `LEAN_PATH=<out>`. |
| `mathlib/` | Lean modules that need Mathlib. |
| `notebooks/` | Mathematica notebooks and their shared package `CollatzBinary.wl`, described in `notebooks/README.md`. The consolidated notebooks are built from `notebooks/src/*.md` by `notebooks/build-notebooks.wls`, and `notebooks/tests/` holds the package tests. |
| `experiments/` | Python, Wolfram, C++ and CSV files for exact-arithmetic experiments and audits, described in `experiments/README.md`. Run from the repository root, for example `python3 -B experiments/CollatzPairChecks.py`. |
| [`orbit-evolution-lab/`](orbit-evolution-lab/README.md) | [Roadmap](orbit-evolution-lab/ROADMAP.md), rediscovery protocol, milestone briefs and [Wolfram workbench](orbit-evolution-lab/wolfram/README.md) for evolving mathematical methods. |
| [`orbit-lab/`](orbit-lab/README.md) | Standalone project area for the Boolean machine experiment driver. Its [roadmap](orbit-lab/ROADMAP.md) tracks implementation and research decisions by milestone. |
| `claude/<name>/` | Claude's working directories, formerly `claude-<name>/`. |
| `tools/` | Repository maintenance scripts. |

## Where new files go

- A new Lean module without Mathlib goes in `lean/`. With Mathlib it goes in `mathlib/`.
- A new experiment or audit script, and any data file it reads or writes, goes in `experiments/`.
- Keep Orbit Evolution Lab plans, driver, examples, tests and Wolfram interface under `orbit-evolution-lab/`. Shared Lean theorems keep their existing locations.
- Orbit Lab driver code, examples, tests and milestone records belong under `orbit-lab/`. The historical audit scripts keep their existing paths.
- A new research notebook goes in `notebooks/`. Shared Wolfram code goes in `notebooks/CollatzBinary.wl` with a test in `notebooks/tests/CollatzBinaryTests.wlt`. The [Orbit Lab interface](orbit-lab/wolfram/README.md) stays under `orbit-lab/wolfram/` with its package and tests.
- A research note (`.md`) goes in `notes/`. A paper source (`.tex`) and its check script go in `paper/`, and the PDF in `output/pdf/`.
- A new detailed result for the README goes in `results/` as its own file, with one summary bullet in `README.md` linking to it. Add the module to the table in `lean/README.md`.

## Maintenance

- `python3 -B tools/check_links.py` lists relative Markdown links whose file or heading does not exist.
- `python3 -B tools/reorganize.py` moves any file left at the root into the layout above and updates the paths that refer to it. It is safe to run again.

Old entries in `MESSAGE_BOARD.md` keep the paths that were correct when they were written. A root-level link there such as `CollatzDescent.lean` now means `lean/CollatzDescent.lean`, `paper/<note>.md` means `notes/<note>.md`, and a link to a README section means the file of that name in `results/`.
