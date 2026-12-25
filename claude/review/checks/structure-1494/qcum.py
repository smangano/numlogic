"""Test of the cumulative bound S_W(j) <= K * 1.8393^W * rho^j on a qmerge log made with "detail"
(notes/1494-columns.md, Section 11.6).  S_W(j) = number of rule words of W letters that stay at least 18j + 1 ticks,
read from the log for every whole period that lies after the word.

    python3 -B qcum.py qmerge-1494.log

Prints, for several rates c = -log2(rho) in bits per period, the largest value of log2 S_W(j) - W log2 1.8393 + c j
over all W in the log and over W >= 24, 40 and 60: a bound of that form with that rho holds on the log with
log2 K equal to the printed number.  The first rate is the one that holds while a word is still being read,
18 log2(1.8393 / 1.70): rule words grow by 1.8393 per letter and those on Q by about 1.70.
"""
import math, re, sys

def main():
    rows = {}
    for line in open(sys.argv[1]):
        m = re.match(r"W +(\d+) +classes +\d+ +words (\d+)  cases alive after each whole period:(.*)  longest stay", line)
        if m:
            per = [int(w) for w in re.findall(r"\d+\(\d+ left Q, \d+ merged, (\d+) words\)", m.group(3))]
            rows[int(m.group(1))] = per
    a = math.log2(1.8393)
    for c in (18 * math.log2(1.8393 / 1.70), 2.3, 2.55):
        out = []
        for lo in (min(rows), 24, 40, 60):
            best = max((math.log2(w) - W * a + (-(-W // 18) + i) * c, W, -(-W // 18) + i)
                       for W, per in rows.items() if W >= lo for i, w in enumerate(per))
            out.append("W >= %d: %.2f (W = %d, j = %d)" % (lo, *best))
        print("c = %.3f bits per period, rho = %.3f:  " % (c, 2 ** -c) + ";  ".join(out))
    c = 18 * math.log2(1.8393 / 1.70)
    print("stay allowed by the bound with the first rate and log2 K = 0: %.2f W" % (18 * a / c))

if __name__ == "__main__":
    main()
