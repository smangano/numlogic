"""Compare relax output at N = 14, cut 6 with Codex's CSV. Usage: compare.py out14.txt"""
import csv, os, sys
root = os.path.abspath(__file__).rsplit('claude/review', 1)[0]
R = {tuple(map(int, l.split()[:2])): tuple(map(int, l.split()[2:])) for l in open(sys.argv[1])}
bad = 0
for r in csv.DictReader(open(root + 'results/rigidity1494/six-bit-pairs.csv')):
    s, w, n = R[int(r['a']), int(r['b'])]
    bad += (w > 19) != (r['forced19'] == '1') or (w > 29) != (r['forced29'] == '1') or bool(r['closed_rows']) and (int(r['closed_rows']), int(r['closed_height'])) != (n + 19790, w)
print("pairs", len(R), "disagreements", bad, "| all closed:", all(v[0] == 0 for v in R.values()), "| widest", max(v[1] for v in R.values()), "| (5,44)", R[5, 44], "(5,47)", R[5, 47])
