"""Execute an untrusted witness finder after accepting a generic rule.

The finder is ordinary Lean code in a disposable sandbox. It receives six
rows and the optional generic ExamLP helper. Its only output of interest is
one list of integer rows. No compiled object ever reaches the proof bank.
"""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from . import d222tasks, examiner
from .examsandbox import ExamError, Runner

INTERMEDIATE = (321, 10257, 11502, 13173, 13377, 17262, 19278,
                23649, 25803, 25902, 28350, 28922, 28940)
FAMILIES = ((5022, 28935), (13814, 40338), (13820, 40554))
CLAUDE_RULE = d222tasks.ROOT / "claude/review/checks/oel-examiner/rule.json"
CLAUDE_DIGEST = "8b897fd6770bd4793b42103be7a702cc8acf07e34d86b350eb7c9f1d0164f5c0"
MAX_SOURCE = 32768
SECONDS = 30


def read_program(path):
    with Path(path).open("rb") as stream:
        return program(stream.read(MAX_SOURCE+1))


def program(source):
    if len(source) > MAX_SOURCE:
        raise ExamError("resource", "search program exceeds 32 KiB")
    try:
        source.decode("utf-8")
    except UnicodeError as exc:
        raise ExamError("rejected", "expected a UTF-8 Lean search program") from exc
    if not source.strip() or b"\0" in source:
        raise ExamError("rejected", "missing or malformed search program")
    return source


@contextmanager
def engine():
    # This directory never contains the rule, any public proof, or a model's
    # other submissions. Each runner.run stages a separate private copy.
    with TemporaryDirectory(prefix="exam-search-") as temp:
        runner = Runner(temp, timeout=SECONDS, memory_mb=2048)
        try:
            examiner._build(runner, "ExamLP", (examiner.LEAN / "ExamLP.lean").read_bytes())
        except ExamError as err:
            raise ExamError("unavailable", f"search helper failed: {err}") from err
        yield runner


def find(runner, source, code):
    # Select and validate the host's table before dispatching any user code.
    examiner.evidence(dict(code=code, data=[]))
    return _find(runner, source, code)


def _find(runner, source, code):
    """Use a host-selected table. Callers must restrict codes before entry."""
    table = d222tasks.rows(code)
    wrapper = f"""
#eval do
  let f : List (List Nat) → Option (List (List Int)) := search
  IO.FS.writeFile "export.terms" (Lean.toJson (f {table})).compress
"""
    path = runner.cwd / "Search.lean"
    path.write_bytes(b"import ExamLP\nimport Lean.Data.Json\n" + source + b"\n" + wrapper.encode())
    output = runner.cwd / "export.terms"
    try:
        # The only useful output is a list of integers. A harmless warning
        # in this isolated program need not disqualify a valid witness.
        runner.run(["lean", path.name], export=output.name)
        data = examiner.load(output, 1 << 20)
    finally:
        output.unlink(missing_ok=True)
    if data is None:
        raise ExamError("miss", "program returned no witness")
    # Apply the same integer bounds to both proof targets and synthetic
    # diagnostic controls. Only the former pass the proof path's allowlist.
    return dict(code=code, data=examiner.validate_data(data))


def run(session, source, codes):
    """Record every outcome. Only a fresh kernel proof earns table credit."""
    if not codes or len(set(codes)) != len(codes) or len(codes) > len(INTERMEDIATE):
        raise ValueError("expected distinct targets within one panel")
    results = []
    with engine() as runner:
        for code in codes:
            stage = "search"
            try:
                case = find(runner, source, code)
                stage = "evidence"
                examiner.apply(session, [case])
                results.append(dict(**case, status="proved"))
            except ExamError as err:
                if err.status == "unavailable":
                    raise
                results.append(dict(code=code, stage=stage, status=err.status, reason=str(err)[:1500]))
    return results


def calibrate():
    """One bare proof, one frozen finder, thirteen independent applications."""
    obj = examiner.load(CLAUDE_RULE)
    with examiner.library() as bank, examiner.admit(bank, obj) as session:
        if session[1] != CLAUDE_DIGEST:
            raise RuntimeError("Claude's proof differs from the independently checked rule")
        source = read_program(examiner.HERE/"PriceSearch.lean")
        cases = run(session, source, INTERMEDIATE)
        for case in cases:
            if case["status"] != "proved":
                raise RuntimeError(f"search calibration failed: {case}")
        # A mandatory root credit must be positive. Zero out that exact
        # entry, keeping the table, reader and all other data unchanged.
        case = next(c for c in cases if c["code"] == 11502)
        rows = [r[:] for r in case["data"]]
        root = d222tasks.rows(11502)[0][0] + 3*rows[0][0]
        if rows[3][root] <= 0:
            raise RuntimeError("expected a positive root")
        rows[3][root] = 0
        try:
            examiner.apply(session, [dict(code=11502, data=rows)])
        except ExamError as err:
            if err.status != "rejected" or "Tactic `decide` proved" not in str(err) or "is false" not in str(err):
                raise
        else:
            raise RuntimeError("zero root credit passed")
        return dict(ruleDigest=session[1], programDigest=sha256(source).hexdigest(),
                    cases=cases, negative="rejected")
