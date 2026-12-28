"""Least C with a deterministic C-colouring of the cut graph of a word under the depth-k filter. python3 detmin2.py tag word k ..."""
import sys, subprocess
tag, v = sys.argv[1], sys.argv[2]
def call(k, C):
    r = subprocess.run(["python3", "det_word.py", str(k), str(C), v], capture_output=True, text=True).stdout
    return [l for l in r.split('\n') if l.startswith('depth')][0].split()
for k in map(int, sys.argv[3:]):
    l = call(k, 2); q = int(l[l.index('clique') + 1]); chi = None
    for C in range(q, 30):
        l = call(k, C)
        if chi is None and l[-4] == 'True': chi = C
        if l[-1] == 'True': print(tag, "len", len(v), "depth", k, "clique", q, "chromatic", chi, "deterministic", C, flush=True); break
