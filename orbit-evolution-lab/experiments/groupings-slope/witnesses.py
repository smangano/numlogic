"""Small cycle checks from the scanner, split ledger and label representatives.

One integer per group fixes the renumbering induced by each split. Only
regeneration needs the large accepted readers. Checking uses integer ticks.
"""
from array import array
import json
from pathlib import Path
import sys

from audit import read, require, sha256
from oel.grouping_product import scanner
from oel.scanner import tick


def extract(run, path):
    """Recover the first low-bit BFS input of each valid label."""
    result = []
    for row in run["log"]:
        if row[3] != "ok":
            continue
        data = (path/f"{len(result)+1}.bin").read_bytes()
        require(sha256(data).hexdigest()==row[5], "reader mismatch")
        table = array("i",data)
        queue = [(0,0)]
        reps = []
        for u,(x,bit) in enumerate(queue):
            if table[3*u+2] == len(reps):
                reps.append(x)
                if len(reps)==row[6]:
                    break
            for b in (0,1):
                if table[3*u+b] == len(queue):
                    queue.append((x | (b << bit),bit+1))
        require(len(reps)==row[6],"missing representative")
        result.append(reps)
    return result


def verify(run, reps, graphs):
    """Check all the listed cycles without reading any large reader table."""
    rows = scanner(run["code"])
    renamings = []

    def classify(x):
        # A split uses the parent's labels at x and F(x). Fold the later
        # steps back toward x to obtain the current partition label.
        current = []
        for _ in range(len(renamings)+1):
            y = tick(rows,x)
            current.append(y.bit_length()-x.bit_length())
            x = y
        for level,names in enumerate(renamings):
            if level==0:
                current = [names[m] for m in current]
            else:
                edge = tuple(run["log"][level][1:3])
                current = [names[(a,(a,b)==edge)] for a,b in zip(current,current[1:])]
        return current

    require(len(graphs)==len(reps)==len(run["log"])-1,"incomplete trace")
    for k,(representatives,g) in enumerate(zip(reps,graphs)):
        r = run["log"][k]
        require(r[0]==k and r[3]=="ok" and g["at"]==k+1, "not a single path")
        require(len(representatives)==r[6]==k+3, "group count")
        edge = tuple(r[1:3])
        names = {}
        for x in representatives:
            pair = classify(x)
            key = pair[0] if k==0 else (pair[0],tuple(pair)==edge)
            require(key not in names, "duplicate representative")
            names[key] = len(names)
        renamings.append(names)
        ring = g["cycle"]
        require(ring and [a for a,*_ in ring]==r[13], "wrong cycle")
        gain = 0
        for i,(a,b,m,x,y) in enumerate(ring):
            require(tick(rows,x)==y and y.bit_length()-x.bit_length()==m,"wrong tick")
            require(classify(x)==[a,b] and b==ring[(i+1)%len(ring)][0],"wrong edge")
            gain += m
        require(4*gain>=len(ring),"cycle too slow")


if __name__=="__main__":
    directory = Path(sys.argv[1])
    run = read(directory,"cycle")
    if len(sys.argv)==3:
        print(json.dumps(extract(run,Path(sys.argv[2])),indent=2))
    else:
        out = directory.parent/"verified"
        verify(run,json.loads((out/"reps.json").read_bytes()),
               json.loads((out/"graphs.json").read_bytes()))
        print("All recorded cycle edges checked.")
