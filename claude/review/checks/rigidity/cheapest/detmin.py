import sys, subprocess
v = sys.argv[1]; out = []
for k in map(int, sys.argv[2:]):
    c = None
    for C in range(2, 17):
        r = subprocess.run(["python3", "det_word.py", str(k), str(C), v], capture_output=True, text=True, timeout=200).stdout
        line = [l for l in r.split('\n') if l.startswith('depth')][0].split()
        if c is None and line[-4] == 'True': c = C
        if line[-1] == 'True': out.append((k, int(line[line.index('clique') + 1]), c, C)); break
    print("filter depth, clique, chromatic, deterministic:", out[-1], flush=True)
