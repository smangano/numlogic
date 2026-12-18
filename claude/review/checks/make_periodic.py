"""Rewriting systems for the aligned-pair map restricted to ONE periodic label word.

usage: make_periodic.py <outdir> <word> [<word> ...]      e.g.  make_periodic.py srs 01 001 011
Alphabet as in aligned-pairs.srs (binary a,b; ternary e,f,g; leading 1 = c).
End markers m_0..m_{n-1} = "dzyxwvu"[j]: marker m_j means "the next label must be word[j]".
Label 0: w = 8u -> 9u   (aaa m_j ->| ee m_{j+1});  label 1: w = 8u+7 -> 9u+8  (bbb m_j ->| gg m_{j+1}).
"""
import sys
MARK = "dzyxwvu"
AUX = ["ae ->= ea", "af ->= eb", "ag ->= fa", "be ->= fb", "bf ->= ga", "bg ->= gb",
       "ce ->= cb", "cf ->= caa", "cg ->= cab"]
out = sys.argv[1]
for word in sys.argv[2:]:
    n = len(word)
    assert set(word) <= {"0", "1"} and n <= len(MARK)
    rules = []
    for j, ch in enumerate(word):
        m, m2 = MARK[j], MARK[(j + 1) % n]
        rules.append(f"aaa{m} ->| ee{m2}" if ch == "0" else f"bbb{m} ->| gg{m2}")
    path = f"{out}/periodic-{word}.srs"
    open(path, "w").write("\n".join(rules + AUX) + "\n")
    print(path, len(rules), "+", len(AUX))
