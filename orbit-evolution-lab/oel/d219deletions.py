"""Independent single-lemma deletion trials. The input must have passed D2.18."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256

from . import d216, d216gate, d217lang, d217lean, d219cut


def replay_deletions(task, parent, compile_module, replay):
    """Share only fixed imports and solver evidence. Never import another trial."""
    def trial(item):
        i, decl = item
        name = decl["name"]
        try:
            edited, removed = d219cut.cut(parent, name)
        except ValueError:
            return dict(name=name, removed=0, status="blocked")
        result = dict(name=name, removed=removed, sha256=sha256(d216._encode(edited)).hexdigest())
        try:
            trace = d217lang.compile_proof(edited, scanner=task["goal"] != "clock", credit=True)
            d217lean.replay_program(trace, compile_module, replay, supported="using" in parent,
                                    conditional="assuming" in parent, credit=True,
                                    module=f"D219Trial{i}", checked=f"D219Check{i}")
        except d216gate.ResourceLimit:
            return dict(result, status="resource")
        except ValueError:
            return dict(result, status="breaks")
        return dict(result, status="survives")

    # Each module is checked in a fresh Lean process. Preserve submission
    # order even when adjacent trials finish in the opposite order.
    with ThreadPoolExecutor(max_workers=2) as pool:
        return list(pool.map(trial, enumerate(parent["lemmas"])))
