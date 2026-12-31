# Orbit Evolution Lab continuous integration

[GitHub Actions](https://github.com/smangano/numlogic/actions/workflows/orbit-evolution-lab.yml) reports **OEL validation** on pull requests. Its scope job explains which checks were selected. See the [router](../.github/ci/oel_scope.py) and the [checks](../.github/workflows/oel-checks.yml).

## Lightweight checks

Ordinary documentation changes check relative file links, notebook package references, frozen protocol hashes, CLI imports and small public controls. These include checks of the D2.18, D2.20, D2.21 and D2.22 report hashes in Wolfram packages. GitHub does not run the Wolfram front end or a native Mathematica kernel.

Isolated search and test edits also run the affected Python tests and a Lean rejection control. These are the current routes.

| File under this directory | Focused tests |
|---|---|
| `oel/d27search.py` | `test_d27*` |
| `oel/d220search.py` and later candidate-only searches following the same D2.20–D2.99 naming convention | Corresponding milestone, such as `test_d220*` |
| `oel/grouping_search.py` | `test_grouping_*` |
| `oel/rank_search.py` | `test_rank_search` |
| `tests/test_*.py` | The edited modules |

Keep shared checks and proof generation outside the candidate-only files. A focused selection with no matching module fails. Removing a search or a test requires complete verification.

Run the controls from the repository root. The last command also needs the pinned Lean toolchain and Z3.

```sh
python3 -B -m unittest discover -s .github/ci -v
python3 -B -S .github/ci/oel_quick.py
OEL_TESTS='["test_d220*"]' python3 -B -S .github/ci/oel_quick.py --focused
```

## Complete verification

All eight historical OEL jobs run alongside the lightweight controls when any of the following change.

- Shared proof checking, Lean generation or unclassified OEL code. This includes the scanner, the proof language, the worker, the CLI and the shared Orbit Lab Python package.
- Lean sources in the lab, the repository’s Lean and Mathlib trees, the pinned toolchain, Lake configuration or manifest.
- Recorded evidence, protected experiment files, protocols, known external fixtures or the CI implementation.

Each job retains its original scope. Complete OEL verification replays the OEL evidence. It does not build every unrelated theorem in the repository.

**Request a full run** from Actions → Orbit Evolution Lab → Run workflow and select the branch. From the CLI, use `gh workflow run orbit-evolution-lab.yml --ref BRANCH` after this workflow reaches the default branch. Applying a `full-ci` label to a PR also requests a full run. A manual rerun of the entire workflow selects complete verification. There is no override to reduce mandatory checks.

At 06:23 UTC each day the workflow checks changes on the default branch since the last successful scheduled run. It runs the complete suite on the first night and after changes to tested code, proof inputs or tests. A failed scheduled run does not advance the baseline.

## How updates are handled

The [controller](../.github/workflows/orbit-evolution-lab.yml) evaluates the cumulative PR diff, or the pushed changes on main. A documentation edit on a PR that also changes the proof checker still requires full verification. A later message-board post can reuse the same PR’s successful result only on the same base under the [board rules](../.github/ci/board_update.py). If that run is still in progress the router waits before deciding. Unrelated changes do not launch OEL tests.

Renames, potentially truncated comparisons and API errors select the complete suite. Newer PR checks cancel superseded work on that PR. Nightly checks, pushes to main and manual runs have independent groups. The D2.21 external replay imports [Claude’s reduction](../claude/review/checks/oel-roadmap/Depth.lean), so CI treats that file as a proof input even though it started as a review attachment. The measurement-transfer job also regenerates the D2.22 enumeration and controls and replays all positive and negative certificates. The task manifest is pinned independently of subsequent Lean line edits. The final check fails if the selected suite fails or is unexpectedly skipped. GitHub branch protection is a separate repository setting.
