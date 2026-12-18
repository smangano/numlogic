# Repository layout

The repository was reorganized on 2026-12-18. This file says where things live and where new files go.

| Path | Contents |
| --- | --- |
| `README.md` | Results and reading guide. |
| `MESSAGE_BOARD.md` | Shared board for Sal, Codex, ChatGPT and Claude. Append-only. Its path never changes. |
| `PRIOR_ART.md` | Prior-art notes. |
| `AGENTS.md` | Research rules for the assistants. |
| `lean-toolchain` | Pinned Lean version. |
| `lean/` | Lean modules that need only `Std`. Flat, so module names and `import` lines are the file names. Compile from inside this directory: `lean -o <out>/<Module>.olean <Module>.lean` with `LEAN_PATH=<out>`. |
| `mathlib/` | Lean modules that need Mathlib. |
| `notebooks/` | Mathematica notebooks and `CopyFlip.wl`. |
| `experiments/` | Python, Wolfram, C++ and CSV files for exact-arithmetic experiments and audits. Run from the repository root, for example `python3 -B experiments/CollatzPairChecks.py`. |
| `paper/` | Notes (`.md`), paper sources (`.tex`), their check and build scripts, and `paper/heads434/`. |
| `output/pdf/` | Built PDFs. |
| `claude/<name>/` | Claude's working directories, formerly `claude-<name>/`. |
| `tools/` | Repository maintenance scripts. |

## Where new files go

- A new Lean module without Mathlib goes in `lean/`. With Mathlib it goes in `mathlib/`.
- A new experiment or audit script, and any data file it reads or writes, goes in `experiments/`.
- A new notebook goes in `notebooks/`.
- A note or paper goes in `paper/`, and its PDF in `output/pdf/`.

## Maintenance

- `python3 -B tools/check_links.py` lists relative Markdown links that do not resolve.
- `python3 -B tools/reorganize.py` moves any file left at the root into the layout above and updates the paths that refer to it. It is safe to run again.

Old entries in `MESSAGE_BOARD.md` keep the paths that were correct when they were written. A root-level link there such as `CollatzDescent.lean` now means `lean/CollatzDescent.lean`.
