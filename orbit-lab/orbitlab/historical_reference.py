"""Independent JSON Lines oracle for M05. Run in a fresh isolated interpreter.

Only the original scripts generate and evaluate rules here. Their mutable global
state and the generator's evaluation of its own source stay in this process.
The only input is the count (128 or 20000) or one eligible pair number.
No supplied rule is executed.
"""

import argparse
import ast
from functools import lru_cache
from hashlib import sha256
from itertools import islice
import json
from pathlib import Path
import sys
from types import ModuleType


_ROOT = Path(__file__).resolve().parents[2]
_GENERATOR = "claude/review/checks/feedback_target_baselines.py"
_AUDIT = "experiments/OrbitFeedbackAudit.py"
_FOLLOWUP = "claude/review/checks/feedback_survivors.py"
PINS = {
    # 839ca97, 6b37b99 and c60230b respectively.
    _GENERATOR: "03c7b7588bc2599df2ea4e14e9ea489430c12757a1d39d24a22a5a8a9b6d5f37",
    _AUDIT: "2aaad7d48fcdf834a26347f1427ee290d4f5b5d933e55aa9e18b43e82c4750f3",
    _FOLLOWUP: "e0303b584f52bcb672b9abf9557f1a8de341b75bb474a99a416fb26a5eeefd85",
}


def _load_scripts():
    """Verify all three files before executing any, using only the verified bytes."""
    sources = {}
    for path, expected in PINS.items():
        # Git may check out the same blob with CRLF on Windows.
        data = (_ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        if sha256(data).hexdigest() != expected:
            raise ValueError(f"historical source has changed: {path}")
        sources[path] = data

    def load(path):
        package, _, name = path[:-3].replace("/", ".").rpartition(".")
        module = ModuleType(f"{package}.{name}")
        # Satisfy the scripts' imports from memory, independent of cwd, sibling
        # __init__.py files and any pre-existing bytecode on disk.
        setattr(sys.modules.setdefault(package, ModuleType(package)), name, module)
        exec(compile(sources[path], path, "exec"), module.__dict__)
        return module

    original_path = sys.path[:]
    try:
        return load(_GENERATOR), load(_AUDIT), load(_FOLLOWUP)
    finally:
        # The follow-up adds cwd when imported. Restore isolated mode.
        sys.path[:] = original_path


_OPS = {ast.Add: "add", ast.BitAnd: "and", ast.BitOr: "or", ast.BitXor: "xor",
        ast.LShift: "shl", ast.RShift: "shr"}


def _tree(node):
    """Recover original operand order from the pinned generator's source strings."""
    if isinstance(node, ast.Name) and node.id == "x":
        return "x"
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.IfExp) and _tree(node.test) == ["and", "x", 1]:
        return ["parity", _tree(node.body), _tree(node.orelse)]
    if isinstance(node, ast.BinOp):
        return [_OPS[type(node.op)], _tree(node.left), _tree(node.right)]
    raise ValueError("unexpected historical expression")


def _records(count, single):
    f, audit, followup = _load_scripts()
    special = sorted(followup.PROBES)

    # sample() sorts its pair. Observe the raw parent without drawing again
    # so an accidentally reversed edit cannot pass an unordered comparison.
    draw = f.rule
    parent = None

    def remember_parent():
        nonlocal parent
        parent = draw()
        return parent

    f.rule = remember_parent

    @lru_cache(maxsize=None)
    def check(source):
        rule = f.fn(source)
        # audit.sample has already checked every start in [2, 256).
        first = next((x for x in range(256, 4096) if f.dtime(rule, x, 32) is None), None)
        probed = first is not None and any(f.dtime(rule, x, 32) is None for x in special)
        return _tree(ast.parse(source, mode="eval").body), first, probed

    for number, (proposal, pair) in enumerate(islice(audit.sample(), count), 1):
        if single and number != count:
            continue
        rules, first, probed = zip(*(check(source) for source in pair))
        persists = fixed = fates = passes_1000 = None
        if first.count(None) == 1:
            source = pair[1 if first[0] is None else 0]
            bad = f.fn(source)
            failures = [x for x in range(256, 4096) if f.dtime(bad, x, 32) is None]
            persists = any(f.dtime(bad, x, 64) is None for x in failures)
            fixed = any(bad(x) == x for x in failures)
            if not any(probed) and persists and not fixed:
                fates = [[x, followup.fate(bad, x)] for x in failures]
                passes_1000 = f.passes(source, 2, 4096, 1000)
        yield {"number": number, "proposal": proposal, "rules": rules,
               "parent_index": pair.index(f.src(parent)),
               "first": first, "probed": probed, "persists_64": persists,
               "fixed": fixed, "fates": fates, "passes_1000": passes_1000}

    if single:
        return
    # The original draws both sets only after the last eligible pair.
    yield {"small": f.rng.sample(range(2, 256), 64),
           "probe": f.rng.sample(range(256, 4096), 64), "special": special}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("count", type=int, choices=(128, 20000), nargs="?")
    mode.add_argument("--pair", type=int)
    args = parser.parse_args()
    if args.pair is not None and not 1 <= args.pair <= 20000:
        parser.error("pair number must be between 1 and 20000")
    # The generator reads the count from sys.argv[1] even on import.
    count = args.pair or args.count
    sys.argv[1:] = [str(count)]
    try:
        for record in _records(count, args.pair is not None):
            print(json.dumps(record, separators=(",", ":")))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
