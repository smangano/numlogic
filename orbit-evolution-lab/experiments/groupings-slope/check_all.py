"""Replay fixed submissions, with no search or evaluation of the final graph."""
import argparse
import ctypes as ct
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import audit
import python_graphs
import witnesses

ROOT = Path(__file__).resolve().parent


def expected(name):
    return json.loads((ROOT/"verified"/name).read_bytes())


def check(directory, lib, controls, python_products):
    source = ROOT/("control" if controls else "locked")
    tables = directory/"tables"
    frozen = json.loads((ROOT/"freeze.json").read_bytes())
    audit.require(json.loads((source/"manifest.json").read_bytes())["runtime"]==frozen,
                  "worker runtime")
    for policy in ("beam","wide","cycle"):
        run = audit.read(source,policy)
        audit.require(run["code"]==(21566 if controls else 1494),"scanner code")
        dump = policy=="cycle"
        if dump:
            tables.mkdir()
        report = audit.check(lib,run,tables if dump else None)
        if not controls:
            audit.require(report==expected(policy+"-check.json"),"audit counts")
        print(policy,report["counts"]["cycles"],"cycles checked",flush=True)
        if not dump:
            continue
        reps = witnesses.extract(run,tables)
        if not controls:
            audit.require(reps==expected("reps.json"),"group representatives")
            witnesses.verify(run,reps,expected("graphs.json"))
        if python_products:
            graphs = [python_graphs.one(run["code"],at,row,tables)
                      for at,row in enumerate(run["log"],1) if row[3]=="ok"]
            if not controls:
                audit.require(graphs==expected("graphs.json"),"graph replay")
            print("Generic Python products checked",len(graphs),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--controls",action="store_true",help="replay only the increment machine")
    p.add_argument("--python-graphs",action="store_true",help="rebuild full cycle-path products in Python")
    args=p.parse_args()
    with TemporaryDirectory() as d:
        work=Path(d)
        so=work/"checks.so"
        audit.build(so)
        check(work,ct.CDLL(str(so)),args.controls,args.python_graphs)
