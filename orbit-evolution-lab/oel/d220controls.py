"""Fixed public calibration. The proof skeleton is supplied, the maps and reader are not."""

from . import d218entry, d218phase
from .d216controls import rows


def plan(kind, pick=0):
    return dict(kind=kind, width=2, limit=3, pick=pick)


def proof():
    """Keep the D2.18 entry, height argument and final double induction.

    Replace the two insertions, the counter and their local laws with references
    to generic search results. The parent proof and its hypotheses are otherwise
    familiar. Nothing here is used by the searcher or its Lean generator.
    """
    p = dict(kind="proof", defs=[], lemmas=[], using=plan("counter"))
    d218entry.add(p)
    # The old entry module also provided facts for the hand-written
    # commutation proof. The D2.18 dependency audit found these five idle.
    superseded = {"B0", "B1", "oddB", "F1", "F2"}
    p["lemmas"] = [lemma for lemma in p["lemmas"] if lemma["name"] not in superseded]
    prior = d218phase.program()
    aliases = {"D": "countBits(x)", "V": "insertA(x)", "W": "insertB(x)"}
    for d in prior["defs"]:
        if d["name"] in aliases:
            p["defs"].append(dict(d, value=aliases[d["name"]]))
        elif d["name"] in ("heightInit", "heightRead", "height", "H", "event", "wait", "boundH"):
            p["defs"].append(d)

    facts = {"nextGood": "stepClosed", "drop": "countDrop", "pushV": "commuteA",
             "pushW": "commuteB", "DV": "chargeA", "DW": "ignoreB"}
    keep = {"height00", "height01", "height11", "level1", "level2", "stays",
            "shapeW1", "shapeW2", "HW1", "HW2", "HW", "runV", "runW"}
    for lemma in prior["lemmas"]:
        name = lemma["name"]
        if name in facts:
            lemma["proof"] = [["exact", facts[name]+"(x,ok)"]]
        elif name in ("shapeW1", "shapeW2"):
            r = name[-1]
            # This is the original height calculation. Lean must check the
            # neutral block actually supplied by the search has that shape.
            rhs = lemma["type"].split("==")[1]
            expected = {"1": 14, "2": 21}[r]
            lemma["proof"] = [
                ["have", "lowPair", f"(4*y+{r})%4=={r}", [["omega"]]],
                ["have", "high", f"(4*y+{r})//4==y", [["omega"]]],
                ["unfold", "W", "insertB"], ["rw", "lowPair", "high"],
                ["change", f"32*y+{expected}=={rhs}"], ["omega"]]
        elif name not in keep:
            continue
        p["lemmas"].append(lemma)
    d218phase.finish(p)
    return p


def examples():
    task = dict(goal="cycles", rows=rows(40338))
    yield "block", "40338 · Commuting insertion", task, plan("block")
    yield "counter", "40338 · Charging and neutral blocks", task, plan("counter")
    yield "offset", "40338 · A different terminal charge", task, plan("counter", 1)
    yield "proof", "40338 · Use the local laws", task, proof()
    yield "no-block", "13814 · No block fit", dict(goal="cycles", rows=rows(13814)), plan("block")
    yield "no-counter", "25902 · Blocks alone", dict(goal="cycles", rows=rows(25902)), plan("counter")
