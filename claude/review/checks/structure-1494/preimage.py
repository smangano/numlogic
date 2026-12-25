"""Which rule words have the same image under a zero cell (notes/1494-columns.md, Section 11.1).

    python3 -B preimage.py N            (N = 13: 5 s)

Claim: two rule words of N letters have the same image under the cell started at 0, and leave it at the same bit,
exactly when they differ by cancelling pairs: a C that opens (cell at 0) with its closer on the next tick.  The number
of words with a given image and final bit is 2^s, where s counts the free slots for such pairs:
  after a closer at p, the tick pairs (p+2+3i, p+3+3i) that end before the next forced opener or the end of the word;
  before the first forced opener at q with letter r (B = 1, C = 2), the pairs (t, t+1) with t+1 < q, q-(t+1) = r mod 3.
The script enumerates all rule words of N letters, groups them by (image, final bit) and compares the group size with
2^s computed from each member.  The class of the all-A image with final bit 0 has no forced opener and is skipped.
"""
import sys, collections
SEND = ((0, 2, 0), (1, 0, 0))            # SEND[bit][letter], letters A, B, C = 0, 1, 2


def rule_words(n):
    out = []

    def rec(w, last):
        if len(w) == n:
            out.append(tuple(w))
            return
        t = len(w)
        rec(w + [0], last)
        if last is None:
            rec(w + [1], t)
            rec(w + [2], t)
        elif (t - last) % 3:
            rec(w + [(t - last) % 3], t)
    rec([], None)
    return out


def cell0(w):
    b, o = 0, []
    for x in w:
        o.append(SEND[b][x])
        if x:
            b ^= 1
    return tuple(o), b


def forced(w):
    """ticks of the events that are not in a cancelling pair, in order (opener, closer, opener, ...)"""
    ev = [t for t in range(len(w)) if w[t]]
    keep, i = [], 0
    while i < len(ev):
        if i + 1 < len(ev) and w[ev[i]] == 2 and ev[i + 1] == ev[i] + 1:
            i += 2
            continue
        keep.extend(ev[i:i + 2])
        i += 2
    return keep


def slots(w):
    n, ev = len(w), forced(w)
    if not ev:
        return None
    q, r = ev[0], w[ev[0]]
    s = sum(1 for t in range(0, q - 1) if (q - 1 - t) % 3 == r % 3)
    for i in range(1, len(ev), 2):
        nxt = ev[i + 1] if i + 1 < len(ev) else n
        s += max(0, (nxt - ev[i] - 1) // 3)
    return s


def main():
    n = int(sys.argv[1])
    words = rule_words(n)
    groups = collections.defaultdict(list)
    for w in words:
        groups[cell0(w)].append(w)
    bad, skipped, sizes = 0, 0, collections.Counter()
    for ws in groups.values():
        ss = set(slots(w) for w in ws)
        if None in ss:
            skipped += 1
            continue
        if len(ss) != 1 or len(ws) != 2 ** ss.pop():
            bad += 1
        sizes[len(ws)] += 1
    print(f"length {n}: {len(words)} rule words, {len(groups)} classes (image, final bit), mismatches {bad}, "
          f"class sizes {sorted(sizes.items())}, skipped {skipped}")


if __name__ == "__main__":
    main()
