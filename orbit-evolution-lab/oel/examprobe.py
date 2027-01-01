"""Keep a failed proof's test separate from verified applications.

Only the test is reconstructed. A positive on a growing control provides
an actual Lean refutation of this proposed implication. Negative evaluations
are facts about particular integer witnesses, never proofs of soundness.
"""
from contextlib import contextmanager
from hashlib import sha256
import json
import shutil
from tempfile import TemporaryDirectory

from . import examiner as gate, examsearch
from .examsandbox import ExamError, Runner

GROWING = (21566, 42390)


def _copy_modules(src, dest):
    for path in src.glob("*.olean"):
        shutil.copyfile(path, dest / path.name)


@contextmanager
def candidate(bank, check):
    gate.screen_term("check", check)
    with TemporaryDirectory(prefix="exam-probe-") as temp:
        runner = Runner(temp)
        folder = runner.cwd
        _copy_modules(bank, folder)
        terms = folder / "input.terms"
        terms.write_text(json.dumps(dict(check=check), ensure_ascii=False), encoding="utf-8")
        (folder / "Front.lean").write_text(gate.FRONT_CHECK, encoding="utf-8")
        runner.run([*gate.FLAGS, "Front.lean"], export="export.terms")
        graph = gate.load(folder / "export.terms", 8 << 20)
        raw = gate._graph([graph], count=1)
        terms.write_bytes(raw)
        log = gate._build(runner, "Candidate", """import ExamReplay
set_option maxHeartbeats 2000000
run_elab ExamReplay.replayCheck
#print axioms Submitted.check
""")
        terms.unlink()
        gate._audit(log, ["Submitted.check"])
        gate._replay(runner, ["Candidate"])
        # No proof of a growing control is available during elaboration or to a finder.
        # The host introduces these two theorems only for diagnostic replay.
        try:
            log = gate._build(runner, "ExamGrowing", (gate.LEAN / "ExamGrowing.lean").read_bytes())
            gate._audit(log, [f"ExamGrowing.unbounded{c}" for c in GROWING])
            gate._replay(runner, ["ExamGrowing"])
        except ExamError as err:
            raise ExamError("unavailable", f"growth control failed: {err}") from err
        yield folder, sha256(raw).hexdigest()


def _evaluate(folder, code, rows):
    """Check the actual equality. Never infer false from an exception."""
    if code not in GROWING:
        gate.evidence(dict(code=code, data=rows))
    else:
        gate.validate_data(rows)
    with TemporaryDirectory(prefix="exam-diagnostic-") as temp:
        runner = Runner(temp)
        _copy_modules(folder, runner.cwd)
        text = f"""import Candidate
import ExamGrowing
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def witness : List (List Int) := {rows}
"""
        for value in ("true", "false"):
            source = text + f"""theorem evaluation : Submitted.check {code} witness = {value} :=
  by decide +kernel
#print axioms evaluation
"""
            names = ["evaluation"]
            if value == "true" and code in GROWING:
                source += f"""theorem refuted : ¬ ExamReplay.Sound Submitted.check := by
  intro h
  exact ExamGrowing.unbounded{code} (h {code} witness evaluation)
#print axioms refuted
"""
                names.append("refuted")
            try:
                log = gate._build(runner, "Probe", source)
            except ExamError as err:
                if value == "true" and err.status == "rejected":
                    continue
                raise
            gate._audit(log, names)
            gate._replay(runner, ["Probe"])
            return value


def _probe(folder, runner, source, code):
    case = dict(code=code, growing=code in GROWING)
    try:
        find = examsearch._find if code in GROWING else examsearch.find
        case["data"] = find(runner, source, code)["data"]
        case["result"] = _evaluate(folder, code, case["data"])
    except ExamError as err:
        if err.status == "unavailable":
            raise
        case.update(result=err.status, reason=str(err)[:1500])
    return case


def _cross_checks(folder, cases):
    """Reuse every different successful witness, even when the finder abstains."""
    for control in cases:
        if not control["growing"]:
            continue
        seen = [control["data"]] if "data" in control else []
        for hit in cases:
            if hit["growing"] or hit["result"] != "true" or hit["data"] in seen:
                continue
            seen.append(hit["data"])
            row = dict(code=control["code"], growing=True, fromCode=hit["code"], data=hit["data"])
            try:
                row["result"] = _evaluate(folder, row["code"], row["data"])
            except ExamError as err:
                if err.status == "unavailable":
                    raise
                row.update(result=err.status, reason=str(err)[:1500])
            yield row


def classify(cases):
    controls = [r for r in cases if r["growing"]]
    if any(r["result"] == "true" for r in controls):
        return "refuted"
    direct = {r["code"]: r["result"] for r in controls if "fromCode" not in r}
    if (set(direct) != set(GROWING) or any(v not in ("false", "miss") for v in direct.values())
            or any(r["result"] != "false" for r in controls if "fromCode" in r)):
        return "inconclusive"
    hits = {r["code"] for r in cases if r["result"] == "true" and not r["growing"]}
    if not hits:
        return "inconclusive"
    label = "review" if any(hits.intersection(f) for f in examsearch.FAMILIES) else "qualification"
    return label+"-missing" if "miss" in direct.values() else label


def run(bank, check, source, codes):
    if not codes or len(codes) > len(examsearch.INTERMEDIATE):
        raise ValueError("expected a nonempty public panel")
    for code in codes:
        gate.evidence(dict(code=code, data=[]))
    with candidate(bank, check) as (folder, digest), examsearch.engine() as runner:
        cases = [_probe(folder, runner, source, code) for code in (*codes, *GROWING)]
        cases += list(_cross_checks(folder, cases))
        return dict(status=classify(cases), checkDigest=digest, credit=False, cases=cases)
