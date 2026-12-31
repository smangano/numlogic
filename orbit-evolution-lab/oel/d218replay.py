"""External correspondence check, outside the OEL worker and its score.

Rebuild the exact public proposal in a second temporary directory. Here, and
only here, bring in the library through the barrier bound (no termination or
cycle classification module) and prove the proposal's pending hypotheses.
"""

from . import d214apply, d216lean, d217lang, d217lean, d218phase, weighted_kernel
from .d216controls import rows


LIBRARY = (
    "SmallMachineSlow", "SmallMachineBound", "SmallMachinePump", "SmallMachineRegular",
    "SmallMachine13820", "SmallMachine13814Image", "SmallMachine13814Invariant",
    "SmallMachine13814Block", "SmallMachine13814Six", "SmallMachine13814Window",
    "SmallMachine13814First", "SmallMachine40338Phase", "SmallMachine40338Wait",
    "SmallMachine40338Prefix", "SmallMachine40338Barrier", "SmallMachine40338Motion",
    "SmallMachine40338Defect", "SmallMachine40338Streak", "SmallMachine40338Gap",
    "SmallMachine40338Drift", "SmallMachine40338Bound",
)


def replay(*, searched=False):
    task = dict(rows=rows(40338), goal="cycles")
    if searched:
        from . import d220controls, d220lean, d220search
        proposal = d220controls.proof()
        plan = proposal["using"]
        args = d220search.search(task["rows"], plan)["args"]
    else:
        proposal = d218phase.program()
    trace = d217lang.compile_proof(proposal, scanner=True, credit=True)
    source, _ = d217lean.render(trace, supported=searched, credit=True)
    finish = "D220Completion" if searched else "D218Completion"
    with weighted_kernel._workspace() as (_, compile_module, check):
        for name in LIBRARY:
            compile_module(name, (weighted_kernel._REPO / "lean" / (name + ".lean")).read_bytes())
        for name in ("D216Bank", "D218Fold"):
            compile_module(name, (d216lean._LEAN / (name + ".lean")).read_bytes())
        compile_module("D216Task", d217lean.target(task).encode())
        if searched:
            d220lean.compile_support(task, plan, args, compile_module, check, fold_ready=True)
        compile_module("D217Proof", source.encode())
        compile_module("D218Correspondence", (d216lean._LEAN / "D218Correspondence.lean").read_bytes())
        compile_module(finish, (d216lean._LEAN / (finish+".lean")).read_bytes())
        check([*LIBRARY, "D216Bank", "D218Fold", "D216Task", "D217Proof", "D218Correspondence", finish])
        d214apply._audit(compile_module, finish, [
            "D216.rows", "D216.valid", "Proposal.accepted", "agreement", "correspondence", "completed40338"])


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--searched", action="store_true", help="rebuild D2.20 with its fitted counter")
    replay(searched=parser.parse_args().searched)
    print("40338 external replay passed. Library lemmas supply the two premises.")
