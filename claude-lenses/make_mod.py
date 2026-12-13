"""Rewriting systems for 'a nonconvergent trajectory cannot avoid r mod 2^m'.

Same conventions as github.com/emreyolcu/rewriting-collatz (rules/ and
relative/): c is the leading 1, d the right end, a,b the bits 0,1 and e,f,g the
trits 0,1,2; `c x1..xk d` is the number obtained from 1 by v -> 2v+bit or
v -> 3v+trit, left to right.  `->|` strict rule at the right end, `->=` weak.

Even residue r: the system C-even-mod-2^m (one halving rule per even residue,
and `bd -> gad` for n -> 3n+1) with the rule of r deleted.
Odd residue r: the system T-odd-mod-2^m (`ad -> d`, and one rule per odd
residue for n -> (3n+1)/2) with the rule of r deleted.
For m = 3 these are the authors' relative/collatz-C-*mod8.srs and
collatz-T-*mod8.srs (checked by `make_mod.py --selftest`).

Usage: make_mod.py m outdir        writes avoid-<r>mod<2^m>.srs for every r
"""
import sys, os, random

AUX = ["ae ->= ea", "af ->= eb", "ag ->= fa", "be ->= fb", "bf ->= ga",
       "bg ->= gb", "ce ->= cb", "cf ->= caa", "cg ->= cab"]


def bits(r, width):
    return "".join("ab"[(r >> (width - 1 - i)) & 1] for i in range(width))


def even_rules(m):
    out = {}
    for r in range(0, 1 << m, 2):
        w = bits(r, m)
        out[r] = f"{w}d ->| {w[:-1]}d"
    return out


def odd_rules(m):
    out = {}
    for r in range(1, 1 << m, 2):
        s = (3 * r + 1) // 2                      # n = 2^m u + r  ->  3*2^(m-1) u + s
        t, low = divmod(s, 1 << (m - 1))
        out[r] = f"{bits(r, m)}d ->| {'efg'[t]}{bits(low, m - 1)}d"
    return out


def system(m, avoid):
    avoid = set(avoid)
    if all(r % 2 == 0 for r in avoid):
        rules = [v for r, v in even_rules(m).items() if r not in avoid] + ["bd ->| gad"]
    elif all(r % 2 == 1 for r in avoid):
        rules = ["ad ->| d"] + [v for r, v in odd_rules(m).items() if r not in avoid]
    else:
        raise ValueError("mixed parity sets are not encoded")
    return rules + AUX


def value(word):
    v = 0
    for ch in word:
        if ch == "c":
            v = 1
        elif ch in "ab":
            v = 2 * v + "ab".index(ch)
        elif ch in "efg":
            v = 3 * v + "efg".index(ch)
    return v


def check(m, trials=2000, seed=1):
    """Every rule, applied to a random prefix, does the arithmetic it should."""
    rng = random.Random(seed)
    C = lambda n: n // 2 if n % 2 == 0 else 3 * n + 1
    T = lambda n: n // 2 if n % 2 == 0 else (3 * n + 1) // 2
    for kind, table, step in (("even", even_rules(m), C), ("odd", odd_rules(m), T)):
        for r, rule in table.items():
            lhs, rhs = rule.split(" ->| ")
            for _ in range(trials):
                pre = "c" + "".join(rng.choice("ab") for _ in range(rng.randint(0, 12)))
                n = value(pre + lhs)
                assert n % (1 << m) == r, (rule, n)
                assert value(pre + rhs) == step(n), (rule, n)
    for rule in AUX + ["bd ->= gad"]:
        lhs, rhs = rule.split(" ->= ")
        for _ in range(trials):
            pre = "" if lhs[0] == "c" else "c" + "".join(rng.choice("abefg") for _ in range(rng.randint(0, 8)))
            n, n2 = value(pre + lhs), value(pre + rhs)
            assert n2 == (3 * n + 1 if rule.startswith("bd") else n), rule
    return True


def selftest(ref):
    check(3); check(4); check(5)
    pairs = [((2,), "collatz-C-2mod8"), ((4,), "collatz-C-4mod8"), ((6,), "collatz-C-6mod8"),
             ((3,), "collatz-T-3mod8"), ((1, 5), "collatz-T-1or5mod8"), ((1, 7), "collatz-T-1or7mod8")]
    for avoid, name in pairs:
        theirs = sorted(l.strip() for l in open(f"{ref}/relative/{name}.srs") if l.strip())
        assert theirs == sorted(system(3, avoid)), name
    print("selftest ok: arithmetic of all rules for m = 3, 4, 5; six mod 8 files equal the authors'")


if __name__ == "__main__":
    if sys.argv[1] == "--selftest":
        selftest(sys.argv[2])
    else:
        m, out = int(sys.argv[1]), sys.argv[2]
        os.makedirs(out, exist_ok=True)
        check(m)
        for r in range(1 << m):
            with open(f"{out}/avoid-{r}mod{1 << m}.srs", "w") as f:
                f.write("\n".join(system(m, [r])) + "\n")
        print(f"wrote {1 << m} systems to {out}")
