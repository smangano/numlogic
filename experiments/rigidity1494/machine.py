"""The 1494 cut and the exact finite closure referee. No wraparound."""

from collections import defaultdict, deque
from functools import lru_cache


def cell(q, bit):
    out = bit ^ (q != 0)
    return (q + 1) % 3 if out else 0, out


def scan(q, x):
    """Full unshifted scan, including the flush on zero bits."""
    y = i = 0
    while x or q:
        q, bit = cell(q, x & 1)
        y |= bit << i
        i += 1
        x >>= 1
    return y


def tick(x):
    return scan(0, x) >> 1


def extend(n, p, q, r, bit):
    """Consume bit n, starting with no data at all when n=0."""
    q, out = cell(q, bit)
    r = cell(r, out)[0] if n else 0
    return p | (bit << (n % 2)), q, r


def normalize(keys):
    """Number classes in order of first appearance."""
    labels = {}
    return tuple(labels.setdefault(k, len(labels)) for k in keys)


@lru_cache(None)
def low_rows(n):
    # (occupancy flags, scanner pair, shifted low output) for every L.
    if n == 0:
        return ((0, 0, 0, 0),)
    rows = []
    for bit in (0, 1):
        for p, q, r, y in low_rows(n - 1):
            a, b, c = extend(n - 1, p, q, r, bit)
            z = y | (cell(q, bit)[1] << (n - 2)) if n > 1 else 0
            rows.append((a, b, c, z))
    return tuple(rows)


class Cut:
    def __init__(self, n):
        self.n, self.size = n, 1 << n
        self.low = low_rows(n)
        self.rows = set()
        for x in range(self.size):
            while x not in self.rows:
                if x.bit_length() > 2 * n + 1:
                    raise ValueError("real overflow beyond the pilot ceiling")
                self.rows.add(x)
                x = tick(x)
        self.peak = max(self.rows).bit_length()
        self.highs = sorted({x >> n for x in self.rows})
        profiles = [set() for _ in self.low]
        for x in self.rows:
            profiles[x % self.size].add(x >> n)
        self.profiles = tuple(map(frozenset, profiles))

    def messages(self):
        p = normalize(a for a, _, _, _ in self.low)
        q = normalize((b, c) for _, b, c, _ in self.low)
        joint = normalize(zip(p, q))
        mod = max(joint) + 1
        return dict(
            empty=(0,) * self.size,
            spatial=p,
            scanner=q,
            joint=joint,
            modulo=tuple(x % mod for x in range(self.size)),
            profile=normalize(self.profiles),
        )

    def transitions(self, msg):
        """For each (message, q, incoming emission), retain one L per target label.

        F(L + 2^n H) = y(L) + 2^(n-1) S_q(H).
        H is known, so for fixed q only bit zero of S_q(H) affects the new L.
        """
        edges = defaultdict(dict)
        for l, (m, (_, q, _, y)) in enumerate(zip(msg, self.low, strict=True)):
            for e in (0, 1):
                nxt = msg[y + (e << (self.n - 1))]
                edges[m, q, e].setdefault(nxt, l)
        return edges

    def close(self, msg, ceiling):
        """BFS over all and only the existential edges. Keep a shortest false path."""
        assert len(msg) == self.size and min(msg) == 0
        count = max(msg) + 1
        assert len(set(msg)) == count
        edges = self.transitions(msg)
        parent = {(0, m): None for m in range(count)}
        queue = deque(parent)
        expanded = 0
        limit = 1 << (ceiling - self.n)
        stats = dict(messages=count)
        while queue:
            h, m = src = queue.popleft()
            expanded += 1
            for q in range(3):
                hi = scan(q, h)
                nh, e = divmod(hi, 2)
                for label, l in edges.get((m, q, e), {}).items():
                    dst = (nh, label)
                    if dst in parent:
                        continue
                    if nh >= limit:
                        path = [l + (h << self.n)]
                        while parent[src] is not None:
                            src, low = parent[src]
                            path.append(low + (src[0] << self.n))
                        path.reverse()
                        assert path[0] < self.size
                        diffs = []
                        for i, (x, y) in enumerate(zip(path, path[1:])):
                            z = tick(x)
                            assert z >> self.n == y >> self.n
                            assert msg[z % self.size] == msg[y % self.size]
                            if z != y:
                                diffs.append(i + 1)
                        assert tick(path[-1]).bit_length() > ceiling
                        return dict(
                            stats,
                            safe=False,
                            expanded=expanded,
                            inputs=path,
                            substitutions=diffs,
                            overflow=tick(path[-1]),
                        )
                    parent[dst] = (src, l)
                    queue.append(dst)
        # Check every included concrete state directly, independently of edge grouping.
        classes = defaultdict(list)
        for l, m in enumerate(msg):
            classes[m].append(l)
        rows = 0
        for h, m in parent:
            for l in classes[m]:
                z = tick(l + (h << self.n))
                assert z.bit_length() <= ceiling
                assert (z >> self.n, msg[z % self.size]) in parent
                rows += 1
        assert all((x >> self.n, msg[x % self.size]) in parent for x in self.rows)
        return dict(
            stats,
            safe=True,
            vertices=len(parent),
            highs=len({h for h, _ in parent}),
            covered=rows,
        )
