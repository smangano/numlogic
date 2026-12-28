"""Bad-cop tally for PR 115 (priced-reader searches on 13815 and 40374). Reads the saved pools and trials of that PR.
Run from the repository root on the PR branch:  python3 claude/review/checks/pr115-priced-readers/tally.py"""
import json
from math import comb
R = "orbit-evolution-lab/experiments/priced-readers/results/"
for c in (13815, 40374):
    rows = json.load(open(R + f"pool-{c}.json"))["rows"]; t = json.load(open(R + f"trials-{c}.json"))["summary"]
    win = [r for r in rows if r["status"] == "integer"]; n = len(rows); k = len(win)
    p = 1 - comb(n - k, 64) / comb(n, 64)
    ev = t["methods"]["evolution"]; rd = t["methods"]["random"]
    tail = sum(comb(32, j) * p**j * (1 - p)**(32 - j) for j in range(ev["hits"]["64"] + 1))
    print(f"{c}: {k} accepted of {n}; chance of a hit within 64 distinct draws {p:.4f} (expected {32*p:.1f} of 32); random {rd['hits']['64']}, evolution {ev['hits']['64']}; P(at most that many for evolution under chance) {tail:.4f}; origins of evolution's hits {ev['winning_origins']}")
    print("   accepted descriptions (history, scanner copies, counter, modulus) -> states, joint triples:")
    for r in sorted(win, key=lambda r: r["joint"]): print("    ", r["spec"], r["states"], r["joint"])
    at_edge = sum(1 for r in win if r["spec"][1] == 4 or r["spec"][0] == 5 or r["spec"][3] == 4)
    print(f"   accepted readers using a maximal value of some coordinate (5 history bits, 4 copies or modulus 4): {at_edge} of {k}")
