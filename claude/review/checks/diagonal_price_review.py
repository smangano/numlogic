"""Independent checks for the review of PR 73: diagonal window prices for 13815 and 40374.

Bad-cop thread, 24 December 2026.  Run from the repository root:

    python3 -B claude/review/checks/diagonal_price_review.py            # reads the Lean tables at commit 135ce52
    python3 -B claude/review/checks/diagonal_price_review.py HEAD       # after the merge
    python3 -B claude/review/checks/diagonal_price_review.py 135ce52 10 # seeds below 2^10 in part 3 (default 13)

About two and a half minutes in plain Python.

Everything here is my own code.  It imports neither Codex's tools/diagonal_graph.py and tools/gen_diagonal.py nor
search.py, language.py and check.py of the coordinate-change thread; only claude/machines/show.py for the real tick.

 1. Levels read off the real ticks (cell t of level s = scanner state and bit at position s - 2t of F^t(x))
    against the sweep rule as SmallMachineDiagonal.lean defines it.
 2. The price P of the JSON files, in exact fractions, against the packed integer price of the Lean files
    (Cert.price), on every short word, on random long words and on the words of real orbits.
 2b. The packed tables themselves against the JSON files, entry by entry: the language mask, every weight and
    every folded ending.  With the definition of Cert.price this gives equality on every nonempty word.
 3. Real orbits: the word is in the language from the stated level on, and P never rises on the stated parity.
    Also: all short words, one double step at a time (closure, entry from all words, P(G(Y)) <= P(Y)).
 4. The row checks of the five Lean certificates (Cert.check and Cert.Valid), reimplemented.
 5. The empty word.
 6. The width bound the argument certifies against the true largest width, on small seeds.
"""
import os
import random
import re
import subprocess
import sys
import json
import itertools
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(ROOT, "claude", "machines"))
from show import dec, step  # noqa: E402

SYM = "abcdef"                      # cell 2*state + bit
JSON_DIR = os.path.join(ROOT, "claude", "review", "checks", "coordinate-change", "diagonal-price")
SETUP = {40374: dict(p=True, q=0, first=3), 13815: dict(p=False, q=4, first=1)}   # parity, quiet cell, entry level n + first


# ---- the scanner table, by the arithmetic of the Lean definitions ------------------------------------------------
def st(c, y):
    return (c // 6 ** y % 6) // 2


def emit(c, y):
    return c // 6 ** y % 6 % 2


def sweep(c, grow, b, ys):
    out = []
    for y in ys:
        out.append(2 * st(c, y) + b)
        b = emit(c, y)
    if grow:
        out.append(b)               # mk 0 b
    return out


def level(c, x, s):
    ys = [x & 1]
    for j in range(s):
        ys = sweep(c, j % 2 == 1, (x >> (j + 1)) & 1, ys)
    return ys


def double(c, p, ys):
    return sweep(c, not p, 0, sweep(c, p, 0, ys))


def trim(q, ys):
    i = 0
    while i < len(ys) and ys[i] == q:
        i += 1
    return ys[i:]


# ---- the JSON certificate ------------------------------------------------------------------------------------
def load_json(code):
    d = json.load(open(os.path.join(JSON_DIR, f"price_{code}.json")))
    assert d["code"] == code and d["k"] == 5 and d["KW"] == 3
    return set(d["allowed"]), {g: Fraction(v) for g, v in d["w"].items()}, d["conv"]


def in_language(allowed, word):
    s = "^^" + "".join(SYM[y] for y in word)
    return all(s[i:i + 3] in allowed for i in range(len(s) - 2))


def price_json(w, word, unit=1):
    """P of a trimmed word (times `unit` when w holds the weights times `unit`).  The original checker gives the
    empty word the price 0."""
    if not word:
        return 0
    s = "^^^^" + "".join(SYM[y] for y in word) + "$$$$"
    return unit * len(word) + sum(w.get(s[i:i + 5], 0) for i in range(len(s) - 4))


# ---- the Lean certificates, parsed from the source ---------------------------------------------------------------
class Cert:
    def __init__(self, text):
        def num(name):
            m = re.search(r"\b%s := (0x[0-9a-fA-F]+|\d+|true|false)\s" % name, text)
            v = m.group(1)
            return v == "true" if v in ("true", "false") else int(v, 0)

        def data(name):
            m = re.search(r"private def %sData : Nat := (0x[0-9a-fA-F]+)" % name, text)
            return int(m.group(1), 16) if m else 0
        self.c, self.p, self.q, self.span = num("c"), num("p"), num("q"), num("span")
        self.src, self.dst, self.scale, self.size = num("src"), num("dst"), num("scale"), num("size")
        self.rowData, self.linkData, self.weightData, self.endingData = data("row"), data("link"), data("weight"), data("ending")
        assert "(rowData >>> (44*i)) % 17592186044416" in text and "(linkData >>> (72*i)) % 4722366482869645213696" in text
        if self.weightData:
            assert "(weightData >>> (12*i)) % 4096" in text and "(endingData >>> (14*i)) % 16384" in text
        else:
            assert "private def weight (_ : Nat) := 0" in text and "private def ending (_ : Nat) := 0" in text
        self.W, self.E = self.fields(self.weightData, 12), self.fields(self.endingData, 14)    # tables, for speed only

    @staticmethod
    def fields(x, width):
        raw = x.to_bytes((x.bit_length() + 7) // 8 + 1, "little")
        bits = "".join(f"{b:08b}"[::-1] for b in raw)                    # bit i of x at position i
        return [int(bits[i:i + width][::-1], 2) for i in range(0, len(bits) - width + 1, width)]

    def row(self, i): return (self.rowData >> (44 * i)) % (1 << 44)
    def link(self, i): return (self.linkData >> (72 * i)) % (1 << 72)
    def weight(self, i): return self.W[i] if i < len(self.W) else 0     # = (weightData >>> (12*i)) % 4096
    def ending(self, i): return self.E[i] if i < len(self.E) else 0     # = (endingData >>> (14*i)) % 16384

    def skip(self, h, y): return h % 64 == 0 and y == self.q
    def push(self, span, h, y): return 0 if self.skip(h, y) else (h % span) * 8 + (y + 1)
    def allows(self, mask, h, y): return mask == 0 or self.skip(h, y) or (mask >> ((h % 64) * 8 + (y + 1))) % 2 == 1

    def language(self, mask, ys):
        h = 0
        for y in ys:
            if not self.allows(mask, h, y):
                return False
            h = self.push(8, h, y)
        return True

    def cut(self, i):
        a = self.row(i)
        return (a % 4096, (a >> 12) % 4096, (a >> 24) % 2, (a >> 25) % 2)       # h, k, b, d

    def credit(self, i): return (self.row(i) >> 26) - 100000
    def dest(self, i, y): return (self.link(i) >> (12 * y)) % 4096
    def first(self, v, y): return 2 * st(self.c, y) + v[2]
    def second(self, v, y): return 2 * st(self.c, self.first(v, y)) + v[3]
    def last(self, v): return 2 * st(self.c, v[2]) + v[3] if self.p else v[3]

    def move(self, v, y):
        return (self.push(self.span, v[0], y), self.push(self.span, v[1], self.second(v, y)),
                emit(self.c, y), emit(self.c, self.first(v, y)))

    def pay(self, h, y): return 0 if self.skip(h, y) else self.scale + self.weight(h * 8 + y + 1) - 64 * self.scale
    def finish(self, h): return self.ending(h) - 256 * self.scale

    def price(self, ys):
        h, total = 0, 0
        for y in ys:
            total += self.pay(h, y)
            h = self.push(self.span, h, y)
        return total + self.finish(h)

    def reserve(self, h): return (8 if h == 0 else 7 if h < 8 else 6 if h < 64 else 5 if h < 512 else 4) * self.scale * 64
    def units(self, h, y): return 0 if self.skip(h, y) else self.scale

    def edge(self, i, y):
        v = self.cut(i)
        if not self.allows(self.src, v[0], y):
            return True
        z, j = self.second(v, y), self.dest(i, y)
        return (self.allows(self.dst, v[1], z) and j < self.size and self.cut(j) == self.move(v, y)
                and self.credit(i) + self.pay(v[1], z) <= self.credit(j) + self.pay(v[0], y)
                and self.units(v[0], y) + self.reserve(self.push(self.span, v[0], y)) <= self.reserve(v[0]) + self.pay(v[0], y))

    def stop(self, i):
        v = self.cut(i)
        z = self.last(v)
        return (self.allows(self.dst, v[1], z)
                and self.credit(i) + self.pay(v[1], z) + self.finish(self.push(self.span, v[1], z)) <= self.finish(v[0])
                and 0 <= self.reserve(v[0]) + self.finish(v[0]))

    def valid(self):
        return (self.span in (8, 512) and self.size > 0 and self.cut(0) == (0, 0, 0, 0) and self.credit(0) == 0
                and all(self.stop(i) and all(self.edge(i, y) for y in range(6)) for i in range(self.size)))


def lean_certs(rev, code):
    text = subprocess.check_output(["git", "show", f"{rev}:lean/SmallMachineDiagonal{code}.lean"], cwd=ROOT, text=True)
    out = {}
    for name in ("First", "Entry", "Price"):
        m = re.search(r"\nnamespace %s\n(.*?)\nend %s\n" % (name, name), text, re.S)
        if m:
            out[name] = Cert(m.group(1))
    return out


# ---- the parts ------------------------------------------------------------------------------------------------
def part1(code, bits=9, levels=44):
    T = dec(code, 3)
    cells = 0
    for x in range(1 << bits):
        orbit = [x]
        for _ in range(levels // 2 + 1):
            orbit.append(step(T, 3, orbit[-1]))
        for s in range(levels + 1):
            ys = level(code, x, s)
            assert len(ys) == s // 2 + 1
            for t, cell in enumerate(ys):
                y, k, q = orbit[t], s - 2 * t, 0
                for i in range(k):
                    q = T[(q, (y >> i) & 1)][0]
                assert cell == 2 * q + ((y >> k) & 1), (code, x, s, t)
                cells += 1
    print(f"  1. {code}: sweep levels = cells of the real ticks, seeds below 2^{bits}, levels 0 to {levels}: {cells} cells agree")


def short_words(q, length, lang=None):
    """Trimmed words (first cell not quiet) of the given length, optionally inside the JSON language."""
    for word in itertools.product(range(6), repeat=length):
        if word[0] != q and (lang is None or in_language(lang, word)):
            yield list(word)


def language_words(allowed, q, lo, hi):
    """Trimmed words of lo to hi cells inside the JSON language, by extension of two-letter contexts."""
    nxt = {}
    for g in allowed:
        nxt.setdefault(g[:2], []).append(g[2])
    stack = [("^^", [])]
    while stack:
        ctx, word = stack.pop()
        if lo <= len(word):
            yield word
        if len(word) < hi:
            for ch in nxt.get(ctx, ()):
                stack.append((ctx[1] + ch, word + [SYM.index(ch)]))


def part2_and_3(code, rev, bits):
    S = SETUP[code]
    p, q = S["p"], S["q"]
    allowed, w, conv = load_json(code)
    assert conv == ("odd" if p else "even")
    assert "^^" + SYM[q] not in allowed, "a language word starts with the quiet cell"
    certs = lean_certs(rev, code)
    C = certs["Price"]
    assert (C.c, C.p, C.q, C.span) == (code, p, q, 512) and C.src == C.dst
    k = C.scale
    assert all((v * k).denominator == 1 for v in w.values()), "the scale does not clear the denominators"
    assert all(v >= 0 for g, v in w.items() if "^" not in g and "$" not in g)
    wk = {g: int(v * k) for g, v in w.items()}
    PJ = lambda ys: price_json(wk, ys, k)                       # k times the JSON price, an integer
    print(f"  {code}: {len(allowed)} language windows, {len(w)} weights, largest |weight| {max(abs(v) for v in w.values())}, "
          f"Lean scale {k}, parity {'odd' if p else 'even'}, quiet cell {SYM[q]}")
    G = lambda ys: trim(q, double(code, p, ys))
    # every short trimmed word: prices, language tests, entry from all words
    n_all = 0
    for L in range(1, 8):
        for ys in short_words(q, L):
            n_all += 1
            pj = PJ(ys)
            assert C.price(ys) == pj == C.price([q, q] + ys), (code, ys, C.price(ys), pj)
            assert in_language(allowed, ys) == C.language(C.src, ys) == C.language(C.src, [q] + ys), (code, ys)
            z = G(ys) if code == 13815 else G(G(ys))
            assert in_language(allowed, z), (code, "entry", ys)
    print(f"  2. {code}: Lean price = {k} x JSON price on all {n_all} trimmed words of 1 to 7 cells; the two language tests agree; "
          f"from any of these words {'one double step leads' if code == 13815 else 'two double steps lead'} into the language")
    # every language word up to 11 cells: closure and the price inequality, one double step at a time
    n_lang, worst, tight = 0, None, 0
    for ys in language_words(allowed, q, 1, 11):
        n_lang += 1
        pj = PJ(ys)
        assert C.price(ys) == pj and C.language(C.src, ys)
        z = G(ys)
        assert in_language(allowed, z), (code, "closure", ys)
        d = PJ(z) - pj
        assert d <= 0, (code, "price rises", ys, z, d)
        assert pj >= k * (len(ys) - 512)
        tight += d == 0
        worst = d if worst is None else max(worst, d)
    print(f"  3. {code}: all {n_lang} language words of 1 to 11 cells: G keeps them in the language and P(G(Y)) <= P(Y); "
          f"largest change {Fraction(worst, k)}, equality on {tight} words")
    # random long words in the language
    rng = random.Random(73)
    nxt = {}
    for g in allowed:
        nxt.setdefault(g[:2], []).append(g[2])
    done = 0
    while done < 20000:
        s, L = "^^", rng.randrange(12, 80)
        while len(s) < L + 2 and s[-2:] in nxt:
            s += rng.choice(nxt[s[-2:]])
        ys = [SYM.index(ch) for ch in s[2:]]
        if not ys:
            continue
        assert in_language(allowed, ys) and C.language(C.src, ys)
        pj = PJ(ys)
        assert C.price(ys) == pj
        z = G(ys)
        assert in_language(allowed, z) and PJ(z) <= pj
        done += 1
    print(f"     {code}: the same on 20,000 random language words of up to 80 cells")
    # real orbits
    par = 1 if p else 0
    steps = early = 0
    longest = 0
    for x in range(1 << bits):
        n = x.bit_length()
        first = n + S["first"]
        if first % 2 != par:
            first += 1
        ys, prev = [x & 1], None
        for s in range(first + 80):
            ys = sweep(code, s % 2 == 1, (x >> (s + 1)) & 1, ys)
            lv = s + 1
            if lv % 2 != par:
                continue
            word = trim(q, ys)
            if lv == first - 2 and not in_language(allowed, word):
                early += 1
            if lv >= first:
                assert in_language(allowed, word) and C.language(C.src, ys), (code, x, lv)
                pj = PJ(word)
                assert C.price(ys) == pj or (not word and code == 13815), (code, x, lv)
                if prev is not None:
                    assert pj <= prev, (code, x, lv)
                    steps += 1
                prev = pj
                longest = max(longest, len(word))
                assert word or code == 40374, "an empty word on an even level of 13815"
    print(f"     {code}: real orbits, seeds below 2^{bits}: in the language from level n + {S['first']} on and P never rises, "
          f"{steps} double steps; longest word {longest} cells; {early} seeds are outside the language two levels earlier")
    return certs, w, allowed


def tables(code, certs, allowed, w):
    """The packed Lean tables against the JSON file, entry by entry (no words involved)."""
    C, k = certs["Price"], certs["Price"].scale
    D = "^" + SYM                                              # history digit 0 is padding, digits 1..6 are a..f
    hist = [h for h in itertools.product(range(7), repeat=4) if all(h[i] == 0 or h[i + 1] != 0 for i in range(3))]
    assert len(hist) == 1 + 6 + 36 + 216 + 1296                # padding only in front
    # language: bit ((d1*8 + d2)*8 + y + 1) of the mask, for the two cells before y
    lean = {D[d1] + D[d2] + SYM[y] for d1 in range(7) for d2 in range(7) if d1 == 0 or d2 != 0 for y in range(6)
            if (C.src >> ((d1 * 8 + d2) * 8 + y + 1)) & 1}
    extra, missing = lean - allowed, allowed - lean
    # weights: entry (history of four cells, new cell) holds scale * (w + 64)
    n_w = 0
    for h in hist:
        for y in range(6):
            g = "".join(D[d] for d in h) + SYM[y]
            if g == "^^^^" + SYM[C.q]:
                continue                                       # a leading quiet cell is skipped, never looked up
            idx = ((h[0] * 8 + h[1]) * 8 + h[2]) * 8 + h[3]
            assert C.weight(idx * 8 + y + 1) == k * (w.get(g, 0) + 64), (code, g)
            n_w += 1
    assert set(w) <= {"".join(D[d] for d in h) + SYM[y] for h in hist for y in range(6)} | \
        {"".join(D[d] for d in h[j - 1:]) + "$" * j for h in hist for j in range(1, 5)}, "a JSON window has no place in the tables"
    # endings: entry (history of four cells) holds scale * (the four windows that contain $ + 256)
    n_e, empty = 0, None
    for h in hist:
        idx = ((h[0] * 8 + h[1]) * 8 + h[2]) * 8 + h[3]
        g = "".join(D[d] for d in h)
        fold = sum(w.get(g[j - 1:] + "$" * j, 0) for j in range(1, 5))     # y1 y2 y3 y4 $, y2 y3 y4 $ $, y3 y4 $ $ $, y4 $ $ $ $
        if idx == 0:
            empty = (C.ending(0) - 256 * k, k * fold)           # the empty word: Lean's price, and the JSON windows
            continue
        assert C.ending(idx) == k * (fold + 256), (code, g)
        n_e += 1
    print(f"  2b. {code}: tables read directly: language mask = the {len(allowed)} JSON windows"
          + ("" if not extra and not missing else f" except {sorted(extra)} extra and {sorted(missing)} missing")
          + f"; {n_w} weight entries = {k} x (w + 64); {n_e} ending entries = {k} x (the four $ windows + 256); "
          f"empty word: Lean {empty[0]}, the four JSON windows give {Fraction(empty[1], 1)}")
    assert not missing
    return extra


def part4(code, certs):
    for name, C in certs.items():
        assert C.valid(), (code, name)
    print(f"  4. {code}: Cert.Valid recomputed for " + ", ".join(f"{n} ({C.size} rows, span {C.span}, scale {C.scale})" for n, C in certs.items()))
    names = list(certs)
    for a, b in zip(names, names[1:]):
        assert certs[a].dst == certs[b].src
    assert certs[names[0]].src == 0


def part5(code, certs, w):
    S = SETUP[code]
    p, q = S["p"], S["q"]
    C = certs["Price"]
    g = double(code, p, [])
    print(f"  5. {code}: double of the empty word = {g} (trimmed: '{''.join(SYM[y] for y in trim(q, g))}'), "
          f"JSON price of that = {price_json(w, trim(q, g))}, Lean price of [] = {C.price([])}, of [{SYM[0]}] = {C.price([0])}")
    assert 2 * st(code, q) + 0 == q and emit(code, q) == 0, "the quiet cell is not fixed"
    if code == 13815:
        assert g == [0] and C.price([]) == C.price([0]) == C.scale * price_json(w, [0]) == 8928
        for x in range(1 << 10):                       # even levels end in a fresh scanner: never empty
            for t in range(40):
                assert level(code, x, 2 * t)[-1] in (0, 1)
    else:
        assert trim(q, g) == [] and C.price([]) == 0


def part6(code, certs):
    """What the argument certifies against what happens, on small seeds (seed 0 left out)."""
    S = SETUP[code]
    par = 1 if S["p"] else 0
    C, k = certs["Price"], certs["Price"].scale
    T = dec(code, 3)
    gap = line = None
    for x in range(1, 1 << 11):
        first = x.bit_length() + S["first"]
        if first % 2 != par:
            first += 1
        price = C.price(level(code, x, first))
        B = (price + 512 * k) // k + 1                          # trimmed length on every level from `first` on, either parity
        y, top, seen = x, x, set()
        while y not in seen:
            seen.add(y)
            top = max(top, y)
            y = step(T, 3, y)
        g = 2 * B - top.bit_length()
        gap = g if gap is None else min(gap, g)
        if x == 5:
            n = 2 * x + (5 if S["p"] else 4)                    # the level bounded_levels starts from
            lean_B = C.price(level(code, x, n)) + 512 * k + 1   # its bound: via_price does not divide by the scale
            assert all(len(trim(S["q"], level(code, x, s))) <= lean_B for s in range(n))
            line = (first, price, 2 * B, 2 * lean_B, top)
    print(f"  6. {code}: seed 5: guarantee from level {line[0]}, price {line[1]}; by the note's argument every value is below "
          f"2^{line[2]}, by the Lean term below 2^{line[3]}; the largest value on the orbit is {line[4]}. "
          f"Seeds 1 to 2047: the first bound exceeds the true largest width by at least {gap} bits")


def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else "135ce52"
    bits = int(sys.argv[2]) if len(sys.argv) > 2 else 13
    print(f"Lean tables read from commit {rev}")
    for code in (40374, 13815):
        part1(code)
        certs, w, allowed = part2_and_3(code, rev, bits)
        tables(code, certs, allowed, w)
        part4(code, certs)
        part5(code, certs, w)
        part6(code, certs)
    # the values printed by #eval on the Mac Studio, for comparison
    c13, c40 = lean_certs(rev, 13815)["Price"], lean_certs(rev, 40374)["Price"]
    print("  #eval comparison:", (level(13815, 5, 6), c13.price(level(13815, 5, 6))), (level(40374, 5, 7), c40.price(level(40374, 5, 7))))
    print("                   ", [c13.price(level(13815, 0, 2 * t)) for t in range(12)], [c40.price(level(40374, 0, 2 * t + 1)) for t in range(12)])
    print("  note's example, 13815 seed 5:", [(s, "".join(SYM[y] for y in trim(4, level(13815, 5, s))), c13.price(level(13815, 5, s)))
                                              for s in (0, 2, 4, 6, 12, 18)])
    print("all checks passed")


if __name__ == "__main__":
    main()
