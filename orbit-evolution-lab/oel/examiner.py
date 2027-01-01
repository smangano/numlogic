"""Offline rule examiner. Neither a prover client nor a search procedure.

Phase 1 has no table inputs. Only two closed terms cross from an isolated
elaborator to the fresh kernel environment. Phase 2 supplies only integers,
either directly or from a separate search process.
"""
from contextlib import contextmanager
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from . import d222tasks, weighted_kernel
from .examsandbox import ExamError, Runner

HERE = d222tasks.D2 / "examiner"
LEAN = Path(__file__).resolve().parents[1] / "lean"
CORE = ("SmallMachineSlow", "SmallMachineBound", "SmallMachinePump", "SmallMachineGrowth")
CONTROLS = ("OELPrice", "D222dWindow", "D222cCore", "D222cTrie", "D222cCheck", "ExamControls")
RULES = ("price", "block", "combined")
FLAGS = ["lean", "-DwarningAsError=true"]
# No user strings interpolated here, even for the untrusted front end.
# Leave warnings fatal for genuine proof issues. Silence style linters only
# on submitted terms. Trusted builds and evidence replay stay strict.
_FRONT = """import ExamBank
import ExamExport
open SmallMachineSlow
namespace Submitted

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
def check : Nat → List (List Int) → Bool := submitted% "check"
"""
FRONT_CHECK = _FRONT + """end Submitted
run_elab ExamExport.writeCheck
"""
FRONT = _FRONT + """theorem sound : ∀ c d, check c d = true → ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b :=
  submitted% "proof"

end Submitted
run_elab ExamExport.write
"""
VERIFY = """import ExamReplay
set_option maxHeartbeats 2000000
run_elab ExamReplay.replay
"""
AUDIT = """import ExamRule
theorem fixed : ∀ c d, Submitted.check c d = true →
    ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run c x t ≤ b :=
  Submitted.sound
#print axioms Submitted.check
#print axioms Submitted.sound
#print axioms fixed
"""


def _object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate key")
    return result


def load(path, limit=65536):
    with Path(path).open("rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ExamError("resource", "submission byte limit")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_object)
    except (ValueError, RecursionError) as exc:
        raise ExamError("rejected", "expected bounded UTF-8 JSON") from exc


def proposal(obj):
    if type(obj) is not dict or set(obj) != {"check", "proof", "obligations"}:
        raise ExamError("rejected", "expected exactly check, proof and obligations")
    if type(obj["obligations"]) is not list or any(
            type(t) is not str or not t.strip() for t in obj["obligations"]):
        raise ExamError("rejected", "obligations must be an array of statements")
    if obj["obligations"]:
        raise ExamError("debt", "unresolved premises, no credit")
    for key in ("check", "proof"):
        screen_term(key, obj[key])
    return obj


def screen_term(key, t):
    """Apply identical syntax restrictions to proof and diagnostic submissions."""
    if type(t) is not str or not t.strip() or any(
            not c.isprintable() and c not in "\n\t" for c in t):
        raise ExamError("rejected", "expected a printable Lean term")
    # Early diagnostics only. The security boundary is the sandbox plus
    # reconstruction against fixed types, never text screening.
    if re.search(r"\b(axiom|sorry|admit|native_decide|unsafe|run_tac|run_elab|"
                 r"set_option|import|initialize|elab|macro|syntax|extern)\b|#", t):
        raise ExamError("rejected", "commands, added axioms and native evaluation are unavailable")
    if key == "check" and re.search(r"\b(classical|Classical|noncomputable)\b", t):
        raise ExamError("rejected", "the test must compute on finite data")


def _graph(graph, *, count=2):
    """Bound untrusted index arithmetic and depth before feeding Lean's decoder."""
    def nat(i, hi):
        if type(i) is not int or not 0 <= i < hi:
            raise ExamError("rejected", "invalid term index")
    def require(ok):
        if not ok:
            raise ExamError("rejected", "invalid proof graph")
    require(count in (1, 2) and type(graph) is list and len(graph) == count)
    for root in graph:
        require(type(root) is list and len(root) == 2)
        index, rows = root
        require(type(rows) is list and len(rows) <= 65536)
        nat(index, len(rows))
        depths = []
        for i, row in enumerate(rows):
            require(type(row) is list and row and type(row[0]) is str)
            tag = row[0]
            args = []
            if tag in ("nat", "var", "sort"):
                require(len(row) == 2)
                nat(row[1], {"nat": 1 << 1024, "var": 1024, "sort": 17}[tag])
            elif tag in ("const", "proj"):
                require(len(row) == (3 if tag == "const" else 4) and type(row[1]) is str
                        and 0 < len(row[1]) <= 384 and row[1].isprintable())
                if tag == "const":
                    require(type(row[2]) is list and len(row[2]) <= 16)
                    for u in row[2]:
                        nat(u, 17)
                else:
                    nat(row[2], 65536)
                    args = row[3:]
            else:
                require(tag in ("app", "forall", "lam", "let") and len(row) == (4 if tag == "let" else 3))
                args = row[1:]
            for child in args:
                nat(child, i)
            depth = 1 + max((depths[j] for j in args), default=0)
            if depth > 1024:
                raise ExamError("resource", "proof depth limit")
            depths.append(depth)
    return json.dumps(graph, separators=(",", ":"), ensure_ascii=False).encode()


@cache
def helper(name):
    """Use the same immutable Lean bytes throughout one examiner process.

    The pilot primes these entries while verifying its content revision.
    Later finder and diagnostic builds must use those exact bytes.
    """
    if name not in ("ExamExport", "ExamReplay", "ExamLP", "ExamGrowing"):
        raise ValueError("unknown examiner helper")
    return (LEAN / (name+".lean")).read_bytes()


def _build(runner, name, raw):
    path = runner.cwd / (name + ".lean")
    path.write_bytes(raw if isinstance(raw, bytes) else raw.encode())
    return runner.run([*FLAGS, "-o", name + ".olean", path.name])


def _replay(runner, names):
    text = runner.run(["leanchecker", "-v", *names])
    if sorted(text.splitlines()) != sorted("replaying " + m for m in names):
        raise ExamError("unavailable", "incomplete kernel replay")


def _audit(text, names):
    lines = text.splitlines()
    if len(lines) != len(names):
        raise ExamError("rejected", "incomplete axiom audit")
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not (line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= weighted_kernel._AXIOMS):
            raise ExamError("rejected", f"unexpected axiom report for {name}")


@contextmanager
def library(controls=False):
    """Build fresh generic modules. No scanner instance, even for calibration."""
    with TemporaryDirectory(prefix="exam-library-") as temp:
        runner = Runner(temp)
        if runner.run(["lean", "--short-version"]).strip() != "4.29.0":
            raise ExamError("unavailable", "expected Lean 4.29.0")
        try:
            modules = list(CORE)
            for name in CORE:
                _build(runner, name, weighted_kernel._core(name))
            if controls:
                for name in CONTROLS:
                    _build(runner, name, (LEAN / (name+".lean")).read_bytes())
                modules.extend(CONTROLS)
            # Growth imports Pump, but neither imports Bound. Include all
            # advertised modules, including finite_max in the bare bank.
            imports = [*CORE, CONTROLS[-1]] if controls else CORE
            _build(runner, "ExamBank", "".join(f"import {name}\n" for name in imports))
            for name in ("ExamExport", "ExamReplay"):
                _build(runner, name, helper(name))
            _replay(runner, [*modules, "ExamBank", "ExamExport", "ExamReplay"])
        except ExamError as err:
            raise ExamError("unavailable", f"library build failed: {err}") from err
        yield runner.cwd


@contextmanager
def admit(bank, obj):
    """Return a session only after Lean accepts the generic theorem and its audit."""
    obj = proposal(obj)
    with TemporaryDirectory(prefix="exam-rule-") as temp:
        runner = Runner(temp)
        for path in bank.glob("*.olean"):
            shutil.copyfile(path, runner.cwd / path.name)
        terms = runner.cwd / "input.terms"
        terms.write_text(json.dumps(obj, ensure_ascii=False), encoding="utf-8")
        (runner.cwd / "Front.lean").write_text(FRONT, encoding="utf-8")
        runner.run([*FLAGS, "Front.lean"], export="export.terms")
        # No process receives front-end artifacts other than this validated DAG.
        # Even a fabricated graph must prove the exact implication in ExamReplay.
        payload = _graph(load(runner.cwd / "export.terms", 8 << 20))
        terms.write_bytes(payload)
        _build(runner, "ExamRule", VERIFY)
        terms.unlink()
        _audit(_build(runner, "ExamAudit", AUDIT), ["Submitted.check", "Submitted.sound", "fixed"])
        _replay(runner, ["ExamRule", "ExamAudit"])
        yield runner.cwd, sha256(payload).hexdigest()


def evidence(case):
    if type(case) is not dict or set(case) != {"code", "data"}:
        raise ExamError("rejected", "expected exactly code and data")
    c, rows = case["code"], case["data"]
    # Synthetic controls never need the public archive or its task list.
    if type(c) is not int or (c not in (0, 27736) and
                             c not in {t["code"] for t in d222tasks.check()["tasks"]}):
        raise ExamError("rejected", "use a public calibration table or a synthetic control")
    return c, validate_data(rows)


def validate_data(rows):
    """Enforce integer and shape limits, independent of the target allowlist."""
    if (type(rows) is not list or len(rows) > 4096 or
            any(type(row) is not list or len(row) > 4096 for row in rows) or
            sum(map(len, rows)) > 16384 or
            any(type(x) is not int or abs(x) >= 2**63 for row in rows for x in row)):
        raise ExamError("rejected", "expected bounded rows of signed integers")
    return rows


def apply(session, cases):
    """Replay a batch atomically. Search panels call this once per table."""
    folder, _ = session
    if not 1 <= len(cases) <= 32:
        raise ExamError("rejected", "expected one to 32 applications")
    text = ["import ExamAudit", "set_option maxRecDepth 60000", "set_option maxHeartbeats 0"]
    names = []
    for i, case in enumerate(cases):
        c, data = evidence(case)
        text.append(f"""def data{i} : List (List Int) := {data}
theorem test{i} : Submitted.check {c} data{i} = true := by decide +kernel
theorem bounded{i} : ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run {c} x t ≤ b :=
  fixed {c} data{i} test{i}
#print axioms test{i}
#print axioms bounded{i}""")
        names.extend([f"test{i}", f"bounded{i}"])
    with TemporaryDirectory(prefix="exam-evidence-") as temp:
        runner = Runner(temp, timeout=180, memory_mb=6144)
        for path in folder.glob("*.olean"):
            shutil.copyfile(path, runner.cwd / path.name)
        _audit(_build(runner, "Evidence", "\n".join(text)+"\n"), names)
        _replay(runner, ["Evidence"])


def submission(rule_path, data_path=None, expected=None, *, search_path=None,
               table=None, rung=None, bare=False):
    if search_path is None:
        if table is not None or rung is not None:
            raise ValueError("select --search before choosing a table or rung")
    elif (data_path is not None or (table is None) == (rung is None) or
          rung not in (None, "pilot", "intermediate")):
        raise ValueError("search needs exactly one of --table and --rung, without --evidence")
    stage = "rule"
    result = {"credit": False}
    try:
        obj = load(rule_path)
        proposal(obj)
        # Only exact, public calibration submissions see the control library.
        # Search submissions always get the basic library, even if the source
        # matches a special calibration fixture exactly.
        controls = not bare and search_path is None and any(
            obj == load(HERE / (key+".json")) for key in RULES)
        with library(controls) as bank, admit(bank, obj) as session:
            result["ruleDigest"] = session[1]
            if expected is not None and expected != session[1]:
                raise ExamError("rejected", "rule differs from its frozen expression digest")
            if search_path is not None:
                from . import examsearch
                stage = "search"
                source = examsearch.read_program(search_path)
                result["programDigest"] = sha256(source).hexdigest()
                targets = (examsearch.INTERMEDIATE if rung == "intermediate" else
                           (0,) if rung == "pilot" else (table,))
                cases = examsearch.run(session, source, targets)
                result["cases"] = cases
                result["proved"] = sum(c["status"] == "proved" for c in cases)
                if result["proved"]:
                    return dict(result, stage="evidence", status="proved", credit=True)
                # Preserve individual failures (including timeouts) on a panel.
                return dict(result, stage=cases[0].get("stage", stage) if len(cases) == 1 else "panel",
                            status=cases[0]["status"] if len(cases) == 1 else "miss")
            if data_path is None:
                return dict(result, stage=stage, status="accepted")
            stage = "evidence"
            apply(session, [load(data_path, 1 << 20)])
            return dict(result, stage=stage, status="proved", credit=True)
    except ExamError as err:
        if err.status == "debt":
            result["obligations"] = obj["obligations"]
        return dict(result, stage=stage, status=err.status, reason=str(err)[:2000])
