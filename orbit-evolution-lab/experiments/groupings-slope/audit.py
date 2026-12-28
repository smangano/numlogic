"""Check locked paths and cycles, including the size-only stopping reader.

The generator is untrusted. Check the regenerated tables with separate Moore
refinement, a closed one-tick simulation and a quotient map for each split.
The large reader at the memory stop is never passed to the graph constructor.
"""
from collections import Counter
import ctypes as ct
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import types

HERE = Path(__file__).resolve().parent
if (HERE/"source.json").exists():
    # Standalone replay from the same exported modules on Neo.
    modules = json.loads((HERE/"source.json").read_bytes())
    for name,src in modules:
        mod = types.ModuleType(name)
        if name=="oel":
            mod.__path__=[]
        mod.__package__="oel" if name.startswith("oel") else ""
        sys.modules[name]=mod
        exec(compile(src,name,"exec"),mod.__dict__)
else:
    sys.path.insert(0,str(HERE.parents[1]))
import slope
from oel.grouping_graph import score, verify


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path, policy):
    manifest = json.loads((path/"manifest.json").read_bytes())
    entry = next(r for r in manifest["runs"] if r["policy"]==policy)
    data = gzip.decompress((path/(policy+".json.gz")).read_bytes())
    require(sha256(data).hexdigest()==entry["sha256"],"log hash")
    r = json.loads(data)
    require(r["source"]==manifest["runtime"]["hashes"]["source.json"],"source hash")
    require(r["policy"]==policy and r["fields"]==list(slope.FIELDS),"schema")
    return r


def build(dest):
    includes = HERE if (HERE/"normalize.inc").exists() else HERE.parent/"groupings-expanded"
    subprocess.run(["c++","-std=c++17","-O3","-fPIC","-shared","-I",str(includes),
                    *[str(HERE/name) for name in ("wide.cc","minimal.cc","cert.cc")],
                    "-o",str(dest)], check=True)


def check(lib, run, dump=None):
    policy,code = run["policy"],run["code"]
    single = policy=="cycle"
    parents, seen = {}, {}
    use = Counter(row[0] for row in run["log"])
    stats = Counter()
    final = None
    for at,row in enumerate(run["log"],1):
        src,i,j,status = row[:4]
        parent = parents.get(src)
        use[src] -= 1
        if src and not use[src]:
            del parents[src]
        stats[status] += 1
        if at==1:
            require((src,i,j)==(0,-1,-1),"bad root")
            table,moves = slope.initial(code)
        else:
            require((i,j) in parent.edges,"bad split")
            if single:
                require((i,j)==next(parent.splits(True)) and src==at-1,"cycle priority")
            if parent.degree[i]==1:
                require(status=="empty","empty split")
                continue
            table,moves = parent.split(lib,(i,j))

        n = len(table)//3
        require(n==row[4] and lib.minimal(n,table)==1,"size or minimality")
        stats["minimal"] += 1
        if parent:
            labels = (ct.c_int*len(moves))(*moves)
            require(lib.refines(parent.size,parent.product,len(parent.moves),parent.moves,
                                i,j,n,table,labels)==1,"wrong quotient")
        if n>run["bands"][-1]:
            require(status=="memory","cap")
            if single:
                final = dict(states=n,sha256=slope.table_id(table))
            continue
        key = slope.table_id(table)
        if key in seen:
            require(status=="duplicate" and row[5]==seen[key],"duplicate")
            continue
        require(status=="ok" and key==row[5],"reader")
        seen[key]=at
        node = slope.Node(lib,code,table,moves,at)
        if use[at]:
            parents[at]=node
        rate,K,A,_,cuts = node.key
        groups = len(moves)
        require([groups,len(node.edges),node.size,cuts,str(rate),str(K),A,list(node.cycle)]
                ==row[6:14],"logged scores")
        present = slope.buf(groups*groups)
        ne = lib.validate(code,n,table,groups,node.size,node.product,present)
        require(ne==len(node.edges) and all(present[u*groups+v] for u,v in node.edges),
                "product closure")
        ring = row[13]
        require(ring and all(present[u*groups+v] for u,v in zip(ring,ring[1:]+ring[:1])),
                "missing cycle edge")
        actual = Fraction(sum(moves[u] for u in ring),len(ring))
        require(rate==actual and (code!=1494 or 4*actual>=1),"cycle lower bound")
        stats["cycles"]+=1
        if single:
            proof=score(tuple(moves),node.edges)
            verify(tuple(moves),node.edges,proof)
            require((proof.rate,proof.allowance,proof.cycle)==(rate,K,node.cycle),"cycle score")
            if dump:
                (dump/f"{at}.bin").write_bytes(bytes(table))
                (dump/f"{at}.json").write_text(json.dumps(list(moves)))
        del node
    require(not parents,"pending parents")
    return dict(policy=policy,counts=dict(stats),overCap=final)


if __name__=="__main__":
    lib=ct.CDLL(str(HERE/"checks.so"))
    policy = sys.argv[1]
    run=read(Path(sys.argv[2]),policy)
    dump = Path(sys.argv[3]) if len(sys.argv)>3 else None
    if dump:
        dump.mkdir()
    print(json.dumps(check(lib,run,dump),sort_keys=True))
