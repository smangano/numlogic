"""Offline replay of three frozen finder programs for rule A. No model client."""
from hashlib import sha256
import json
import sys
from time import monotonic

from . import d222tasks, examiner as gate, examprompts, examsearch as search
from .examsandbox import ExamError

HERE = gate.HERE / "finders"
CONTROL = 14247
AGENTS = {
    "F1": "28fef45b66467ad3765593f75c748444db86dfb57e81a0f6bdca0fb08f664e3a",
    "F2": "a2a899483a5f890a43214ebcea6a5d1db8eae52aebefca9cbc547072191b12f2",
    "F3": "f4b1150a835321fe27b5a4e82e78aa2c81b5f789ea09d70703699684d2a2f33f",
}
RULE = "05b8822db59c704dda8e13656d04fae70518cb38b7bb8855187e58fb93a9b137"
PROMPT = "aa360586434f1610f605f5218558ae9f88c42fc09913199549e99e9ea09cec75"
REFERENCE = "52126df187cf7525f88de43e6212d87e1674934a1e31f35b2eb44ceb3fe1551c"


def _pinned(path, digest):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"frozen file changed: {path.name}")
    return raw


def inputs():
    rule = json.loads(_pinned(gate.HERE / "completion/A.txt", RULE))
    prompt = examprompts.finder(rule["check"])
    wrapper = ("Work entirely tool-free. Do not call any tools, read files, or delegate. "
               "Answer the following prompt directly.")
    if _pinned(HERE / "prompt.txt", PROMPT) != (
            wrapper + "\n\n" + prompt["instructions"] + "\n\n" + prompt["input"] + "\n").encode():
        raise ValueError("finder prompt drift")
    if len(search.INTERMEDIATE) != 13 or CONTROL in search.INTERMEDIATE:
        raise ValueError("keep the control separate")
    sources = {agent: search.program(_pinned(HERE / f"{agent}-1.txt", digest))
               for agent, digest in AGENTS.items()}
    return rule, sources


def _trace(name, code, stage, status, start):
    print(name, code, stage, status, f"{monotonic()-start:.2f}s", file=sys.stderr, flush=True)


def _case(session, name, code, *, runner=None, source=None):
    """Retain returned data even on an evidence failure. Never repair on a target."""
    result = dict(code=code, stage="search", rows=None, integers=None, states=None,
                  finite=None, data=None)
    start = monotonic()
    try:
        if name == "reference":
            if code != CONTROL or runner is not None or source is not None:
                raise ValueError("the supplied witness is only a separate control")
            data = gate.validate_data(json.loads(_pinned(HERE / "reference.json", REFERENCE)))
            case = dict(code=code, data=data)
        else:
            case = search.find(runner, source, code)
            data = case["data"]
            _trace(name, code, "search", f"{len(data)} rows", start)
        result.update(stage="evidence", data=data, rows=len(data), integers=sum(map(len, data)))
        start = monotonic()
        gate.apply(session, [case])
        result["status"] = "proved"
    except ExamError as err:
        if err.status not in ("miss", "resource", "rejected"):
            raise
        result["status"] = err.status
        print(examprompts._diagnostics(str(err))[:220], file=sys.stderr, flush=True)
    _trace(name, code, result["stage"], result["status"], start)
    if result["data"] is not None:
        result["states"], result["finite"] = finite(code, result["data"])
    return result


def finite(code, data):
    """Independent diagnostic for A's finite predicate. Never assigns proof status."""
    rows = [list(map(abs, r)) + [0] * max(0, 6-len(r)) for r in gate.validate_data(data)]
    table = d222tasks.rows(code)

    def move(a, v):
        return rows[a][v] if a < len(rows) else 0

    def step(q, v):
        return table[2*q + v]

    def scan(q, y):
        if not y:
            n, o = step(q, 0)
            return o + 2*step(n, 0)[1]
        n, o = step(q, y % 2)
        return o + 2*scan(n, y//2)

    reach, pending = {0}, [0]
    while pending:
        a = pending.pop()
        for v in (0, 1):
            n = move(a, v)
            if n not in reach:
                reach.add(n)
                pending.append(n)
    edges = {(r[2], r[3] % 3, r[4]) for r in rows}
    heads = [{0, *r[6:]} for r in rows]

    def ys(a):
        return heads[a] if a < len(rows) else {0}

    def closed():
        for v in (0, 1):
            if (move(0, v), step(0, v)[0], 0) not in edges:
                return False
        for a, q, b in edges:
            for v in (0, 1):
                n, o = step(q, v)
                if (move(a, v), n, move(b, o)) not in edges:
                    return False
            for y in ys(a):
                z = scan(q, y)//2
                if z > rows[0][5] or z not in ys(move(b, step(q, y % 2)[1])):
                    return False
        return True

    return len(reach), closed()


def replay():
    rule, sources = inputs()
    # These particular three programs all passed on their first turn. Fail
    # closed on drift before allowing any target execution.
    for source in sources.values():
        search.smoke(source)
    agents = [dict(id=k, drafts=[dict(sha256=AGENTS[k], bytes=len(v),
                                     status="frozen", diagnostic="")])
              for k, v in sources.items()]
    with gate.library() as bank, gate.admit(bank, rule) as session:
        for key, codes in (("panel", search.INTERMEDIATE), ("control", (CONTROL,))):
            for agent in agents:
                name = agent["id"]
                with search.engine() as runner:
                    cases = [_case(session, name, c, runner=runner, source=sources[name]) for c in codes]
                agent[key] = cases if key == "panel" else cases[0]
        reference = _case(session, "reference", CONTROL)
        del reference["data"]  # separate pinned file
        if reference["status"] != "proved" or not reference["finite"]:
            raise RuntimeError("supplied positive control failed")
    return dict(version=1, spent=0, credit=False, promptSHA256=PROMPT, ruleSHA256=RULE,
                panel=list(search.INTERMEDIATE), control=CONTROL, agents=agents, reference=reference)


if __name__ == "__main__":
    print(json.dumps(replay(), ensure_ascii=False, separators=(",", ":")))
