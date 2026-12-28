import sys, subprocess, os
v, k, cm = sys.argv[1], sys.argv[2], sys.argv[3]
def call(C):
    r = subprocess.run(["python3", os.path.join(os.path.dirname(os.path.abspath(__file__)), "det_word_prefix.py"), k, str(C), v], capture_output=True, text=True, env=dict(os.environ, CUTMAX=cm)).stdout
    return [l for l in r.split('\n') if l.startswith('depth')][0].split()
l = call(2); q = int(l[l.index('clique') + 1]); chi = None
for C in range(q, 30):
    l = call(C)
    if chi is None and l[-4] == 'True': chi = C
    if l[-1] == 'True': print("depth", k, "cuts 0.." + cm, "clique", q, "chromatic", chi, "deterministic", C, flush=True); break
