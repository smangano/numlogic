# M07 · Explain individual witnesses

[Roadmap](../ROADMAP.md) · Requires [M05](M05-baseline.md) · Can run alongside M06

**User story.** From a surprising row in a report, open the exact rule, its edit, the relevant binary states and the evidence for each conclusion.

Produce a compact Markdown case report and a portable machine-readable record. Include seed, rule versions, original edit, observation limits, tick numbers, integer and binary states, and a replay command. Show the transition from the last distinct state back to a prior one for cycle claims. Keep source-aware explanations out of the blind observer interface.

Use the [development controls](../CONTROLS.md). A written argument gets a source and explicit hypotheses. A machine-checked proof needs a replayable checker or formal statement with its assumptions. Recognizing a pattern in a trace produces a candidate explanation only.

For 3729 A, reuse the [M05 doubling check](../HISTORICAL.md#check-the-doubling-argument-for-3729) suggested in [PR 10](https://github.com/smangano/numlogic/pull/10#discussion_r4990137223). Show the checked tree, seed, disjoint blocks and induction step. Distinguish this check from 3533’s growing-block argument and from the observed bit limits in both cases.

## Acceptance

- [x] Reconstruct and check the period-eight witness for pair 15043. Reject a changed transition and an incorrect period.
- [x] For 5638 show both the original deadline miss and later descent. For 16813 separate the first seed’s fate from the rule-level result.
- [x] Show 3729 and 3533 with their linked growing-block arguments. Removing a proof reference leaves the observed trajectory intact and removes the supporting proof claim. A large value alone never becomes a proof.
- [x] Open the evidence for a selected witness in the Wolfram Notebook. Show the original edit, cycle or proof reference and a reproducible static chart. Check ticks, bit order and exact integers against Python.

**Stop here.** Automatic synthesis of new invariants, Lean formalization and interactive notebooks are follow-ups with their own scope.

## Handoff 2026-12-20

**Complete.** The [witness guide](../WITNESSES.md) describes the command, evidence and file format. The [Python replay](../orbitlab/explanations.py) and [Markdown renderer](../orbitlab/witness_markdown.py) are in [f1dcf86](https://github.com/smangano/numlogic/commit/f1dcf86). The [notebook](../wolfram/README.md#inspect-a-witness) and [static example](../wolfram/witness-preview.png) are in [c97e11b](https://github.com/smangano/numlogic/commit/c97e11b).

**Scope.** The same procedure worked for all 82 retained M05 pairs. For each side and deadline 32, 64 and 1,000, find the least miss in 2 through 4,095 or establish a pass. Observe both sides at each distinct minimum. Export all states for traces through 128 ticks and exact checkpoints for longer runs. Both readers reconstruct the intermediate steps. The five cases named in the brief ship with the notebook. The other 77 can be exported by pair number. The blind observer receives none of this data.

**Reproduce from `orbit-lab/`** in a clean checkout with fresh paths.

~~~sh
mkdir -p runs
python3 -B -m orbitlab explain --pair 15043 --output runs/15043
python3 -B -m orbitlab explain --verify runs/15043/witness.json
python3 -B -m orbitlab explain --pair 3729 --no-proof --output runs/no-proof
python3 -B -m orbitlab explain --verify runs/no-proof/witness.json
python3 -B -m orbitlab historical --full --output runs/history.json
python3 -B -m unittest discover -s tests
/usr/bin/python3 -B -m unittest discover -s tests
PYTHONINTMAXSTRDIGITS=640 python3 -B -m unittest discover -s tests -p 'test_expla*.py'
~~~

The full M05 replay on macOS ARM64 with CPython 3.15.2 took 53.79 seconds. All 82 retained rows matched the original, including the follow-up references. All 157 tests passed on both CPython 3.15.2 and 3.9.6. The 14 witness tests also passed with a 640-digit conversion limit on 3.15.2. The period-eight record includes the transition from 187,735 to 1,466. A changed step, period, source, edit or bit string fails replay. Removing growth support leaves the recorded states intact. Pair 5638 descends at 86. Pair 16813 needs two witnesses, with descents at 33 and 78.

**Check all retained witnesses** in the same directory.

~~~sh
python3 -B - <<'PY'
import json
from pathlib import Path
from orbitlab.explanations import HISTORY, explain, verify
from orbitlab.witness_markdown import markdown

out = Path("runs/witnesses")
out.mkdir()
for row in json.loads(HISTORY.read_text(encoding="utf-8"))["rows"]:
    n = row["number"]
    doc = explain(n)
    file = out / f"{n}.json"
    file.write_text(json.dumps(doc, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    assert verify(json.loads(file.read_text(encoding="utf-8")))
    assert doc["replay"] in markdown(doc)
PY
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test-analysis.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend --witnesses "$PWD/runs/witnesses"
mathics -q -f wolfram/test-analysis.wls
~~~

Wolfram 15.0.1 rebuilt the notebook without a diff and passed 104 checks with the bulk import. It reconstructed all 174 trace views, including 100 descents, 63 repetitions and 11 bit-limit stops. These are counts of traces, including both sides of each comparison. A standalone copy of `wolfram/` passed 58 checks using `"$kernel" -noinit -noprompt -script test.wls` from that copy. The analysis validator passed in Wolfram and Mathics3. Static charts and tables were rendered. Live mouse clicks and file dialogs were not automated.

## PR 12 review follow-up

[2e941ec](https://github.com/smangano/numlogic/commit/2e941ec) addresses Claude’s requests for a [direct check of claims](https://github.com/smangano/numlogic/pull/12#discussion_r4990893759) and a [finite check for 3533](https://github.com/smangano/numlogic/pull/12#discussion_r4990893755). The earlier handoff records the original test counts. The [updated guide](../WITNESSES.md) explains the induction and the two verification modes.

~~~sh
python3 -B -m orbitlab explain --pair 3533 --output runs/3533
python3 -B -m orbitlab explain --check runs/3533/witness.json
python3 -B -m orbitlab explain --verify runs/3533/witness.json
python3 -I -S runs/3533/check_witness.py runs/3533/witness.json
PYTHONINTMAXSTRDIGITS=640 python3 -B -m unittest discover -s tests -p 'test_portable_witness.py'
~~~

Both modes checked all 82 pairs and 174 traces. An equivalent rewrite passed direct verification and failed strict replay. The standalone program rejected a second lap presented as period 16, a hidden deadline miss and a corrupted checkpoint. It also verified the mathematics of the original 3533 export from d8ca1e9. Wolfram retains that file’s original written label.

In a clean checkout the 20,000-pair replay reproduced all 82 retained rows. All 167 tests passed on Python 3.9.6 and 3.15.2. The 15 explanation tests and seven standalone verification tests passed with the stricter digit limit. Wolfram passed 106 integrated checks with the full witness directory and 60 in a standalone copy. The notebook rebuilt without a diff and Mathics3 passed the validator.

**Limits and next step.** Wolfram uses the bundled M05 history and proof text as references. Python checks finite hypotheses for both growth arguments. The universal steps are written inductions. A bit-limit event alone supports neither claim. No new invariants, Lean proofs or training runs were attempted. [M08](M08-decision.md) is a research decision and requires review before a new study.
