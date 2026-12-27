"""Position-dependent compulsory labels for 1494. Python 3.10+, no solver.

Exhaust the finite first-arrival graph, with no path length cutoff.
Compare the filter product with reachability on integers with d extra
low bits. All graph bounds here have matching clique and color witnesses.
See notes/1494-compulsory-cuts.md.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations

from compulsory_cuts import move
from symbolic_cuts import color, rainbow, raw_filter
from symbolic_lifts import image

START, END = -1, -2


def product_steps(table, dead):
    """A state is the high row paired with its unrestricted lift filter."""
    def steps(src):
        x, q = (0, 0) if src == START else src
        for b in (0, 1):
            t = 2 * (x % 2) + b
            r = table[q][t]
            if r != dead:
                y = move(x, b)
                yield str(t), y, (y, r)

    return steps


def integer_steps(d):
    """Run 1494 directly with all possible initial d-bit endings.

    Neither the filter table nor its state minimization is used here.
    Recover the projected control from the next high row.
    """
    def steps(src):
        x = 0 if src == START else src >> d
        targets = (move(x, 0), move(x, 1))
        assert targets[0] != targets[1]
        for full in range(1 << d) if src == START else (src,):
            for b in (0, 1):
                nxt = move(full, b)
                y = nxt >> d
                yield str(2 * (x % 2) + targets.index(y)), y, nxt

    return steps


def offsets(height, steps, trim):
    """Return the sets of possible labels at every universally present offset.

    The virtual start is never revisited. Trimming forbids only its first
    wait, allowing all later returns to row zero. Merging terminal states
    is sound because the first crossing ends the word.
    """
    forward, reverse = defaultdict(set), defaultdict(set)
    todo = [START]
    seen = {START, END}
    for src in todo:
        for tag, y, nxt in steps(src):
            if trim and src == START and tag == "0":
                continue
            dst = END if y >= height else nxt
            forward[src].add((tag, dst))
            reverse[dst].add((tag, src))
            if dst not in seen:
                seen.add(dst)
                todo.append(dst)

    # All constructed vertices are reachable. Keep only those from which
    # there is a successful continuation, including arbitrarily long ones.
    todo = [END]
    good = {END}
    for dst in todo:
        for _, src in reverse[dst]:
            if src not in good:
                good.add(src)
                todo.append(src)
    assert START in good, "no first arrival"

    def choices(edges, start, stop):
        pool = {start}
        out = []
        # These are exact-distance frontiers. Do not discard revisits.
        # A shortest word omits every offset after the first stop.
        while stop not in pool:
            step = {(t, dst) for src in pool for t, dst in edges[src] if dst in good}
            assert step
            out.append("".join(sorted({t for t, _ in step})))
            pool = {dst for _, dst in step}
        return out

    return choices(forward, START, END), choices(reverse, END, START)


def anchored(choices):
    """Read a common end and check for any further isolated fixed labels."""
    k = next((i for i, s in enumerate(choices) if len(s) > 1), len(choices))
    assert all(len(s) > 1 for s in choices[k:]), "additional forced offset"
    return "".join(choices[:k])


def cut_bound(words, passes):
    """Check every cut of each nonempty word, including its two ends."""
    cuts = [(s[:i], s[i:]) for s in sorted(set(words)) if s for i in range(len(s) + 1)]
    if not cuts:
        return 0
    edges = [set() for _ in cuts]
    for i, j in combinations(range(len(cuts)), 2):
        u, v = cuts[i]
        x, y = cuts[j]
        if not passes(u + y) or not passes(x + v):
            edges[i].add(j)
            edges[j].add(i)
    colors = color(edges)
    clique = rainbow(edges, colors)
    assert all(colors[i] != colors[j] for i in colors for j in edges[i])
    assert all(i in edges[j] for i, j in combinations(clique, 2))
    assert len(clique) == len(set(colors.values()))
    return len(clique)


def report(d):
    product = product_steps(*image(d))
    integer = integer_steps(d)
    run = raw_filter(d)

    @cache
    def passes(w):
        return bool(run(w)[-1])

    pooled = set()
    for exponent in range(5, 13):
        height = 2 ** exponent
        ends = []
        for trim in (False, True):
            left, right = offsets(height, product, trim)
            assert (left, right) == offsets(height, integer, trim)
            assert len(left) == len(right)
            ends.append((anchored(left), anchored(right)[::-1], len(left)))

        (raw, suffix, n), (prefix, tail, length) = ends
        assert (raw, prefix) == ("", "1") and (n, suffix) == (length, tail)
        assert suffix == ("02303", "212", "023", "02", "0" if d >= 5 else "",
                          "", "", "")[exponent - 5]
        pooled.update([prefix, suffix])
        bounds = [cut_bound(words, passes) for words in ([raw, suffix], [prefix, tail], pooled)]
        print(d, height, n, raw or "-", prefix, suffix or "-", *bounds)
        assert bounds[-1] == 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The cross-checks use assertions.")
    print("d H shortest prefix trimmed suffix literal-cut trimmed-cut pooled-cut")
    for depth in (4, 5, 6):
        report(depth)
