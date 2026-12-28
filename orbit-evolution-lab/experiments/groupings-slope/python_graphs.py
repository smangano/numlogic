"""Independent generic Python products on the accepted cycle-path tables."""
from pathlib import Path
from struct import iter_unpack
import json
import sys

from audit import read, require, sha256
from oel.grouping_product import product, scanner, move_pairs
from oel.grouping_graph import score, verify
from oel.grouping_reader import Joint
from oel.grouping_search import signature
from oel.scanner import tick


def one(code, at, row, directory):
    data = (directory/f"{at}.bin").read_bytes()
    require(sha256(data).hexdigest()==row[5], "wrong table")
    moves = tuple(json.loads((directory/f"{at}.json").read_text()))
    joint = Joint(tuple((i,j) for i,j,k in iter_unpack("<iii",data)),
                  tuple(k if k>=0 else None for i,j,k in iter_unpack("<iii",data)),moves)
    require((joint.states,len(moves))==(row[4],row[6]),"reader size")
    rows = scanner(code)
    pairs = move_pairs(rows,joint)
    graph = product(code,joint,limit=1<<24)
    require((len(graph.step),len(graph.edges))==(row[8],row[7]),"graph size")
    proof = score(moves,graph.edges)
    verify(moves,graph.edges,proof)
    require([str(proof.rate),str(proof.allowance),signature(moves,graph.edges)[0],
             list(proof.cycle)]==row[10:14],"score")
    edges = {}
    for i,j,x in graph.witnesses:
        y = tick(rows,x)
        require((joint.vertex(x),joint.vertex(y),y.bit_length()-x.bit_length())
                == (i,j,moves[i]),"false edge")
        edges[i,j] = x
    ring = proof.cycle
    return dict(at=at,pairs=len(pairs),edges=len(edges),forward=len(graph.step),
                cycle=[[i,j,moves[i],edges[i,j],tick(rows,edges[i,j])]
                       for i,j in zip(ring,ring[1:]+ring[:1])])


if __name__ == "__main__":
    logdir, tables, start, step = sys.argv[1:]
    run = read(Path(logdir),"cycle")
    for at in range(int(start),len(run["log"])+1,int(step)):
        row = run["log"][at-1]
        if row[3]=="ok":
            print(json.dumps(one(run["code"],at,row,Path(tables))),flush=True)
