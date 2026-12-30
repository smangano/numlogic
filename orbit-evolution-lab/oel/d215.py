"""D2.15. Stock automation first, then an audit of two proof templates."""

from hashlib import sha256
import json
from pathlib import Path

from . import d214, d214apply, d214search, d215stock, weighted_kernel


LAB = Path(__file__).resolve().parents[1]
# D2.14 at c3d5e3e9. Also require a fresh, byte-identical price proof.
_HASHES = {
    "oel/d214search.py": "42a83b4595143bcf7717a1c201d179d96b59e330b288b1fd3ea7952f117f3e4a",
    "lean/D214Base.lean": "386f7144e273bf944905bc6df61598373581bd73ec35f7da397e142b6f4315f0",
    "examples/d2/d214/D214Schema.lean": "31faf076828cf23609ed1572c955850544ea14ceedcc1f31a780a57515179db6",
}


def pinned(relative):
    data = (LAB / relative).read_bytes()
    if sha256(data).hexdigest() != _HASHES[relative]:
        raise ValueError(f"frozen source changed: {relative}")
    return data


def size(data):
    return dict(lines=len(data.splitlines()), bytes=len(data))


def _type_check(module, name, goal):
    # The consumer fixes the exact requested type independently of the
    # candidate. No tactics or generated source text enter this check.
    return (f"import {module}\n\ntheorem requested {d215stock.GOALS[goal]} := "
            + (f"{name} p next fee s g fold charge stride change" if goal == "price"
               else f"{name} p s g n start step ret") + "\n").encode()


def _verify(module, name, source, goal):
    header = f"theorem {name.split('.')[-1]} {d215stock.GOALS[goal]} := by\n"
    if source.count(header.encode()) != 1:
        raise ValueError("unexpected theorem statement")
    with weighted_kernel._workspace() as (_, compile_module, replay):
        checked = []
        if goal == "price":
            compile_module("D214Base", pinned("lean/D214Base.lean"))
            checked.append("D214Base")
        compile_module(module, source)
        compile_module("Exact", _type_check(module, name, goal))
        replay(checked + [module, "Exact"])
        d214apply._audit(compile_module, "Exact", [name, "requested"])


def frozen():
    pinned("oel/d214search.py")
    proposal = d214.generate()
    source = proposal["source"].encode()
    if source != pinned("examples/d2/d214/D214Schema.lean"):
        raise ValueError("price output changed")
    _verify("D214Schema", "D214.recovered", source, "price")
    # D2.14 takes no goal argument and the conclusion in emit is fixed.
    # Inspect every surviving configuration, not just the selected one.
    # Changing an operator can alter a hypothesis but never the conclusion.
    table = d214search.screen()
    conclusions = set()
    for choice in d214search.proposals(table, None):
        header = d214search.emit(choice, "").split(" := by", 1)[0]
        conclusions.add(header.splitlines()[-1].strip())
    if conclusions != {d215stock.PRICE.splitlines()[-1].strip()}:
        raise ValueError("unrecognized frozen conclusion")
    return proposal


def transfer():
    original = frozen()
    from . import d215clock
    if d215clock.generate("price") != original:
        raise ValueError("price result changed through the extension")
    clock = d215clock.generate("clock")
    _verify("D215Clock", "clock", clock["source"].encode(), "clock")
    direct = (LAB / "lean/D215Direct.lean").read_bytes()
    _verify("D215Direct", "clock", direct, "clock")
    costs = dict(extension=size((LAB / "oel/d215clock.py").read_bytes()), direct=size(direct))
    tasks = [dict(goal="price", frozen="proved", extended="proved", new_rules=0,
                  reused_rules=len(original["search"]["steps"])),
             dict(goal="clock", frozen="unsupported", extended="proved",
                  new_rules=len(clock["steps"]), reused_rules=0)]
    return tasks, costs, clock


def build():
    trials = d215stock.run(pinned("lean/D214Base.lean"))
    tasks, costs, clock = transfer()
    data = dict(format="oel.d215.transfer.v1", trials=trials, cost=costs, transfer=tasks,
                clock_steps=clock["steps"], frozen_sha256=_HASHES)
    return {"report.json": json.dumps(data, sort_keys=True, indent=2) + "\n",
            "D215Clock.lean": clock["source"]}


def run(*, write=None, check=None):
    if write is not None and check is not None:
        raise ValueError("choose either write or check")
    files = build()
    if write is not None:
        write.mkdir(parents=True, exist_ok=False)
        for name, text in files.items():
            (write / name).write_bytes(text.encode())
    if check is not None:
        if {p.name for p in check.iterdir()} != set(files):
            raise ValueError("unexpected D2.15 file list")
        for name, text in files.items():
            path = check / name
            if path.is_symlink() or not path.is_file() or path.read_bytes() != text.encode():
                raise ValueError(f"D2.15 replay differs in {name}")
    report = json.loads(files["report.json"])
    results = [r["verdict"] for r in report["trials"] if r["goal"] in ("price", "clock")]
    return dict(target_attempts=len(results), proved=results.count("proved"),
                resource=results.count("resource"), transfer=report["transfer"], cost=report["cost"])
