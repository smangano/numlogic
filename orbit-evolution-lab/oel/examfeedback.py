"""Two offline groups. Qualification has no access to panel results."""
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from hashlib import sha256
import json
from multiprocessing import get_context
import shutil
import sys
from tempfile import TemporaryDirectory

from . import d222tasks, examiner as gate, examnovel as prior
from . import examprompts, examsearch as search, scanner
from .examsandbox import ExamError, Runner

HERE = gate.HERE / "feedback"
SLOTS = ("A1", "B1", "B2", "A2", "B3", "A3", "A4", "B4")
PARTS = ("check", "proof", "obligations")
STAGES = (("rule", 4), ("finder", 2))


def retry(action, record):
    """One host retry with the same inputs. Never retry a miss or a budget stop."""
    for i in range(2):
        try:
            return action()
        except ExamError as exc:
            # Keep this pilot's exception to the resource policy local.
            # The synthetic smoke check can wrap the original Lean error.
            if exc.status != "unavailable" and not any(
                isinstance(err, ExamError) and "failed to create thread" in str(err).lower()
                for err in (exc, exc.__context__)
            ):
                raise
            if i:
                raise ExamError("unavailable", str(exc)) from exc
            record["retries"] = record.get("retries", 0) + 1
            print("Host unavailable, retrying once", file=sys.stderr, flush=True)


def encode(table):
    return sum((2*q+b) * 6**i for i, (q, b) in enumerate(table))


def example(obj):
    if type(obj) is not dict or set(obj) != {*PARTS, "rows", "x", "data"}:
        raise ExamError("rejected", "expected check, proof, obligations, rows, x, data")
    try:
        table = scanner.table(obj["rows"])
    except ValueError as exc:
        raise ExamError("rejected", str(exc)) from exc
    x = obj["x"]
    if type(x) is not int or not 0 < x < 2**63:
        raise ExamError("rejected", "need a positive widening input below 2^63")
    y = scanner.tick(table, x)
    if y.bit_length() <= x.bit_length():
        raise ExamError("rejected", f"example input {x} gives {y}, no increase in bits")
    code = encode(table)
    return dict(code=code, x=x, y=y), gate.validate_data(obj["data"])


def rule(obj):
    return gate.proposal({k: obj[k] for k in PARTS})


def _instance(session, code, rows, widening=None):
    """Only host integers and validated data enter source. No panel whitelist changes."""
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("bad scanner code")
    data = gate.validate_data(rows)
    terms = f"""import ExamAudit
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def data0 : List (List Int) := {data}
theorem test0 : Submitted.check {code} data0 = true := by decide +kernel
theorem bounded0 : ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run {code} x t ≤ b :=
  fixed {code} data0 test0
"""
    names = ["test0", "bounded0"]
    if widening is not None:
        x, y = widening["x"], widening["y"]
        if type(x) is not int or type(y) is not int or not 0 < x < 2**63 or not 0 < y < 2**64:
            raise ValueError("invalid widening step")
        boundary = 1 << x.bit_length()
        terms += f"""open SmallMachineSlow
theorem wider : Flushes {code} ∧ tick {code} {x} = {y} ∧
    0 < {x} ∧ {x} < {boundary} ∧ {boundary} ≤ {y} := by decide +kernel
"""
        names.append("wider")
    terms += "".join(f"#print axioms {n}\n" for n in names)
    with TemporaryDirectory(prefix="feedback-evidence-") as tmp:
        runner = Runner(tmp, timeout=prior.SECONDS, memory_mb=prior.MEMORY)
        for path in session[0].glob("*.olean"):
            shutil.copyfile(path, runner.cwd / path.name)
        gate._audit(gate._build(runner, "Evidence", terms), names)
        gate._replay(runner, ["Evidence"])


def _qualify(path, record):
    if "-finder-" in path.name:
        search.smoke(search.read_program(path))
        return
    obj = gate.load(path)
    ex, data = example(obj)
    record["example"] = ex
    with gate.library() as bank, gate.admit(bank, rule(obj)) as session:
        record["digest"] = session[1]
        _instance(session, ex["code"], data, ex)


def draft(name):
    if name not in {f"{s}-{kind}-{i}.txt" for s in SLOTS for kind, cap in STAGES
                    for i in range(1, cap + 1)}:
        raise ValueError("invalid draft")
    path = HERE / name
    result = dict(file=name, sha256=sha256(path.read_bytes()).hexdigest())
    try:
        retry(lambda: _qualify(path, result), result)
        result["status"] = "accepted"
    except ExamError as exc:
        if exc.status == "unavailable":
            raise
        msg = examprompts._diagnostics(str(exc))
        if not msg and "digest" in result:
            msg = "Lean could not verify the supplied example."
        result.update(status=exc.status, diagnostic=msg)
    return result


def phases(slot):
    return [[t for t in slot["drafts"] if f"-{k}-" in t["file"]] for k, _ in STAGES]


def frozen():
    slots = gate.load(HERE / "frozen.json", 1 << 20)
    if tuple(s["id"] for s in slots) != SLOTS:
        raise ValueError("wrong slots or ordering")
    for slot in slots:
        rules, finders = phases(slot)
        if rules + finders != slot["drafts"] or not rules:
            raise ValueError("missing or reordered drafts")
        if (rules[-1]["status"] == "accepted") != bool(finders):
            raise ValueError("only qualifying rules advance")
        for (kind, cap), turns in zip(STAGES, [rules, finders]):
            if not turns:
                continue
            if (len(turns) > cap or any(t["status"] == "accepted" for t in turns[:-1])
                    or (len(turns) < cap and turns[-1]["status"] != "accepted")):
                raise ValueError("wrong stopping point")
            for i, t in enumerate(turns, 1):
                name = f"{slot['id']}-{kind}-{i}.txt"
                if (t["file"] != name or t["status"] not in ("accepted", "rejected", "resource", "debt")
                        or sha256((HERE / name).read_bytes()).hexdigest() != t["sha256"]):
                    raise ValueError("changed draft")
    return slots


def wide_cycle(code, x=0):
    """Return a concrete closed walk or None, never infer impossibility from None."""
    table = scanner.table(d222tasks.rows(code))
    for start in [x, *range(1024)]:
        seen, path = {}, []
        value = start
        for step in range(4097):
            if value.bit_length() > 256:
                break
            if value in seen:
                cycle = path[seen[value]:]
                if max(cycle).bit_length() - min(cycle).bit_length() >= 2:
                    return cycle
                break
            if step == 4096:
                break
            seen[value] = len(path)
            path.append(value)
            value = scanner.tick(table, value)
    return None


def attempt(session, runner, src, code, author):
    # An off-panel scanner must be exactly this author's validated example.
    # Public evidence still goes through the ordinary examiner whitelist.
    if code != author and code not in prior.panel():
        raise ValueError("expected the author's own example or a public task")
    result = dict(code=code, status="untested", stage="search", data=None)
    try:
        def find():
            if code == author:
                return search._find(runner, src, code)
            return search.find(runner, src, code)
        case = retry(find, result)
        if case["code"] != code:
            raise ValueError("unexpected result")
        result.update(stage="evidence", data=case["data"])
        if code == author:
            retry(lambda: _instance(session, code, case["data"]), result)
        else:
            retry(lambda: prior._bounded(session, case), result)
        result["status"] = "proved"
    except ExamError as exc:
        if exc.status not in ("miss", "rejected", "resource"):
            raise
        result.update(status=exc.status, diagnostic=examprompts._diagnostics(str(exc))[:500])
    return result


def authored_families(rules):
    """Exclude overlap even with a parseable table from an unsuccessful early draft."""
    result = set()
    for turn in rules:
        try:
            obj = gate.load(HERE / turn["file"])
            table = scanner.table(obj["rows"])
        except (ExamError, KeyError, TypeError, ValueError):
            continue
        result.add(d222tasks.family(encode(table)))
    return result


def _slot(bank, slot):
    rules, finders = phases(slot)
    last = rules[-1]
    panel = prior.panel()
    result = dict(id=slot["id"], example=None, baseline=None, selfTest=None, cycles=[],
                  panel=[dict(code=c, stage="unavailable", status="untested", data=None) for c in panel])
    if not finders:
        return result
    obj = gate.load(HERE / last["file"])
    ex, data = example(obj)
    if ex != last["example"]:
        raise ValueError("example drift")
    code = ex["code"]
    result["example"] = ex
    families = authored_families(rules)
    with ExitStack() as stack:
        def enter(ctx, *args):
            return retry(lambda: stack.enter_context(ctx(*args)), result)
        ses = enter(gate.admit, bank, rule(obj))
        if ses[1] != last["digest"]:
            raise ValueError("rule drift")
        retry(lambda: _instance(ses, code, data, ex), result)
        loop = wide_cycle(code, ex["x"])
        if loop:
            result["cycles"].append(dict(code=code, values=loop, source="author"))
        price = enter(gate.admit, bank, gate.load(search.CLAUDE_RULE))
        if price[1] != search.CLAUDE_DIGEST:
            raise ValueError("baseline changed")
        runner = enter(search.engine)
        result["baseline"] = attempt(price, runner, search.read_program(gate.HERE / "PriceSearch.lean"),
                                     code, code)
        if finders[-1]["status"] == "accepted":
            src = search.read_program(HERE / finders[-1]["file"])
            result["selfTest"] = attempt(ses, runner, src, code, code)
            for i, c in enumerate(panel):
                case = attempt(ses, runner, src, c, code)
                case["seen"] = d222tasks.family(c) in families
                result["panel"][i] = case
                if case["status"] == "proved":
                    loop = wide_cycle(c)
                    if loop:
                        result["cycles"].append(dict(code=c, values=loop,
                                                     source="seen" if case["seen"] else "unseen"))
                print(slot["id"], c, case["stage"], case["status"], file=sys.stderr, flush=True)
    return result


def replay():
    slots = frozen()
    panel = prior.panel()
    out = dict(version=1, spent=0, credit=False, targets=prior.MAIN, controls=panel[len(prior.MAIN):],
               evidenceMiB=prior.MEMORY, evidenceSeconds=prior.SECONDS)
    with ExitStack() as stack:
        bank = retry(lambda: stack.enter_context(gate.library()), out)
        # One single-threaded sandbox host per active session.
        pool = stack.enter_context(ProcessPoolExecutor(max_workers=4, mp_context=get_context("spawn")))
        out["slots"] = list(pool.map(_slot, [bank]*len(slots), slots))
    return out


if __name__ == "__main__":
    if sys.argv[1:] == ["--run"]:
        print(json.dumps(replay(), ensure_ascii=False, separators=(",", ":")))
    else:
        for name in sys.argv[1:]:
            print(json.dumps(draft(name), ensure_ascii=False), flush=True)
