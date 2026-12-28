"""Summaries and the independent beam schedule audit from the locked logs."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

import audit
import beam_audit
import replay

ROOT = Path(__file__).resolve().parent


def runs():
    frozen = json.loads((ROOT/"freeze.json").read_text())
    root = ROOT/"locked"
    if json.loads((root/"manifest.json").read_bytes())["runtime"] != frozen:
        raise ValueError("unexpected worker build")
    return {policy:audit.read(root,policy) for policy in ("cycle","beam","wide")}


def summary(records):
    path = records["cycle"]
    if path["stop"]!="memory" or path["log"][-1][3]!="memory":
        raise ValueError("wrong stopping rule")
    cycle = [dict(splits=k,states=r[4],groups=r[6],edges=r[7],forward=r[8],
                  cuts=r[9],rate=r[10],K=r[11],cycleLength=len(r[13]))
             for k,r in enumerate(path["log"][:-1])]
    beams=[]
    for name in ("beam","wide"):
        row = records[name]
        ok = [r for r in row["log"] if r[3]=="ok"]
        best = row["log"][row["best"]-1]
        beams.append(dict(policy=name,attempts=len(row["log"]),admitted=len(ok),
                          maxStates=max(r[4] for r in ok),cap=row["bands"][-1],
                          rates=dict(Counter(r[10] for r in ok)),
                          bestRate=str(min(Fraction(r[10]) for r in ok)),
                          bestAt=row["best"],bestStates=best[4],bestGroups=best[6],
                          bestAllowance=best[11],bestA=best[12],maxCuts=max(r[9] for r in ok),
                          rounds=len(row["rounds"])))
    return dict(code=path["code"],cycle=cycle,nextStates=path["log"][-1][4],beams=beams)


def verify(records):
    decisions = {}
    for policy in ("beam","wide"):
        run = records[policy]
        decisions[policy] = beam_audit.audit(run)
        replay.replay(run,run["best"])
    # Largest path prefix below the generic all-cuts checker's memory limit.
    path = records["cycle"]
    at = next(i for i,r in enumerate(path["log"]) if r[9]>replay.CUT_LIMIT)
    replay.replay(path,at)
    decisions["cycle"] = {"genericCoverageThroughSplit":at-1}
    return decisions


if __name__=="__main__":
    f = {"summary":summary, "verify":verify}[sys.argv[1]]
    print(json.dumps(f(runs()),indent=2,sort_keys=True))
