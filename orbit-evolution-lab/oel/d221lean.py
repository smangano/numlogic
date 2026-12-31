"""Produce local Lean certificates from the two frozen public reader winners."""

from . import d220lean


def _reader(mode, result):
    arm = result["arms"][mode]
    reader = arm["fits"][0]
    block = result["block"]
    n, gain = len(reader["edges"])//2, reader["gain"]
    domain = sorted(r for r, _ in block["map"])
    start = dict(zip(domain, reader["start"]))
    # A stopped run enters state n, which has no further cost.
    dead = f"({n}, 0)"
    edges = [dead if i < 0 else str(divmod(i, 2)) for i in reader["edges"]]
    step = d220lean._lookup("2*q+b", enumerate(edges), dead)
    init = d220lean._lookup("r", start.items(), "0")
    m = f"(score {mode})"
    lines = [
        f"def {mode} : Reader where",
        f"  edge q b := {step}",
        f"  start r := {init}",
        f"  padding := {n if mode == 'padded' else 0}", "",
    ]
    if mode == "padded":
        lines += [f"theorem stops : ∀ i : Fin {n}, (path padded i.val padded.padding 0).1 = {n} := by",
                  "  decide +kernel", ""]
    lines += [f"theorem {mode}_gain (x : Nat) (hx : onBlock x) :",
              f"    score {mode} (insertB x) = score {mode} x + {gain} := by",
              "  unfold onBlock at hx", "  rcases hx with h | h"]
    for r, image in block["map"]:
        upper, s = divmod(image, 4)
        length = block["length"]
        lines.extend([
            f"  · have put : insertB x = {4 << length}*(x/4)+{image} := by simp [insertB, h]",
            "    rw [put, score, score, h]",
            f"    have prefix_gain := read_pack {mode} {start[s]} {length} {upper} {start[r]} "
            f"{gain} (x/4) (by decide +kernel)",
            f"    rw [show ({4 << length}*(x/4)+{image})%4 = {s} by omega,",
            f"        show ({4 << length}*(x/4)+{image})/4 = 2^{length}*(x/4)+{upper} by omega]",
            "    exact prefix_gain",
        ])
    lines += ["", f"theorem {mode}_depth (bound : Bounded {m}) (x : Nat) (hx : onBlock x) :",
              "    ∃ K : Nat, ∀ t k y : Nat, onBlock y →",
              "      run D216.code x t = Depth.iter insertB k y → k ≤ K :=",
              f"  depth_of_score {m} {gain} (by decide) {mode}_gain bound x hx", ""]
    return lines


def render(result):
    if result["width"] != 2 or [r for r, _ in result["block"]["map"]] != [1, 2]:
        raise ValueError("expected the two public low residues")
    lines = ["-- Generated from the D2.21 public search, before any external completion.",
             "import D221Reader", "", "namespace D221", "open SmallMachineSlow D220", ""]
    for mode in ("finite", "padded"):
        lines += _reader(mode, result)
    return "\n".join([*lines, "end D221", ""])


def replay(*, external=False):
    """Build the public proposal in a clean directory. Only --external adds
    the earlier library, through the bound, never the termination theorem.
    """
    from . import d214apply, d216lean, d217lean, d220search, d221, weighted_kernel

    report = d221.check()
    source = render(report)
    if source != (d221.PUBLIC / "D221Selected.lean").read_text():
        raise ValueError("D2.21 Lean source differs from the search")
    task, plan = d221.inputs()
    evidence = d220search.search(task["rows"], plan)["args"]
    with weighted_kernel._workspace() as (_, build, replay_modules):
        d217lean.prepare(task, evidence, plan, build, replay_modules, credit=True)
        reduction = weighted_kernel._REPO / "claude/review/checks/oel-roadmap/Depth.lean"
        build("D221Reduction", reduction.read_bytes())

        def module(name):
            build(name, (d216lean._LEAN / (name+".lean")).read_bytes())

        module("D221Reader")
        build("D221Selected", source.encode())
        module("D221Challenges")
        replay_modules(["D221Reduction", "D221Reader", "D221Selected", "D221Challenges"])
        d214apply._audit(build, "D221Challenges", [
            "D221.stops", "D221.padded_gain", "D221.finite_gain", "D221.cost_of_depth",
            "D221.padded_depth", "D221.finite_depth", "D221.broken"])
        if external:
            from .d218replay import LIBRARY

            for name in LIBRARY:
                if name not in ("SmallMachineSlow", "SmallMachineBound"):
                    build(name, (weighted_kernel._REPO / "lean" / (name+".lean")).read_bytes())
            module("D221Returns")
            module("D221Completion")
            replay_modules([*LIBRARY, "D221Returns", "D221Completion"])
            d214apply._audit(build, "D221Completion", [
                "D221.identify", "D221.padded_bound", "D221.finite_bound", "D221.W_depth",
                "D221.W_depth_finite", "D221.wait", "D221.four_of_depth", "D221.all_four",
                "D221.completed"])
