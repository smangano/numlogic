"""Print a max-plus certificate as a weighted graph, the form in which it is read by hand.

A d x d max-plus matrix for a letter is a set of edges  state r --letter/weight--> state k,  one for each
finite entry.  The value of a word is the largest total weight of a path that starts in a state allowed by
the start row, follows one edge per letter and stops in a state allowed by the end column.

What to look for:
  1  the edges with positive weight (they are the only places where anything is counted);
  2  how the digits move the states that those edges touch (that is the memory of the counter);
  3  which states the start rows and the end column allow.

Usage (from the repository root): python3 claude/review/checks/arctic_graph.py CERT.json [letters]
   letters defaults to 01 (a settled word has no head letters); pass 01ABC to see the head matrices too.
"""
import json
import sys


def main():
    cert = json.load(open(sys.argv[1]))
    letters = sys.argv[2] if len(sys.argv) > 2 else "01"
    d = cert["D"]
    for x in letters:
        m = cert["M"][x]
        edges = [(r, k, m[r][k]) for r in range(d) for k in range(d) if m[r][k] is not None]
        print(f"letter {x}:", "  ".join(f"s{r}->s{k}" + (f" (+{w})" if w else "") for r, k, w in edges))
    for i, row in enumerate(cert["u"]):
        print(f"start row {i}:", "  ".join(f"s{k}" + (f" (+{w})" if w else "") for k, w in enumerate(row) if w is not None))
    print("end column:", "  ".join(f"s{k}" + (f" (+{w})" if w else "") for k, w in enumerate(cert["v"]) if w is not None))
    positive = [(x, r, k, cert["M"][x][r][k]) for x in letters for r in range(d) for k in range(d) if cert["M"][x][r][k]]
    print("positive edges:", ", ".join(f"s{r}->s{k} on {x} (+{w})" for x, r, k, w in positive) or "none")


if __name__ == "__main__":
    main()
