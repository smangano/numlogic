"""Independent replay of the frozen D2.9 sample and its prefix witnesses."""
from functools import lru_cache
from itertools import combinations


# The six base-six digits of 14031, least significant first. State 2
# emits only zeros on the remaining zero wires and stays in state 2.
_ROWS = [[1, 1], [2, 0], [2, 1], [2, 0], [2, 0], [0, 1]]


def _tick(x):
    q = raw = i = 0
    while x or q != 2:
        x, bit = divmod(x, 2)
        q, out = _ROWS[2*q + bit]
        raw |= out << i
        i += 1
    return raw // 2


def observations():
    """Return (last positive input, elapsed) or (3, repeat time) or (0, cap)."""
    step = lru_cache(maxsize=None)(_tick)
    result = [(0, 0)]
    for seed in range(1, 1 << 16):
        x, seen = seed, set()
        while x and x not in seen and len(seen) < 1024:
            seen.add(x)
            last, x = x, step(x)
        if not x:
            if last not in (1, 2):
                raise ValueError(f"unexpected exit from {seed} via {last}")
            status = last
        else:
            status = 3 if x in seen else 0
        result.append((status, len(seen)))
    return result


def _clique(data, n, mode, cut, proof):
    prefixes = proof["prefixes"]
    if not isinstance(prefixes, list) or not prefixes:
        raise ValueError("missing prefix witnesses")
    for prefix in prefixes:
        if not isinstance(prefix, list) or len(prefix) != 2:
            raise ValueError("expected a prefix length and value")
        k, p = prefix
        if (type(k) is not int or type(p) is not int or not 0 <= k < n
                or not 0 <= p < 1 << k or (cut is not None and k != cut)):
            raise ValueError(f"invalid prefix {prefix} for width {n}, cut {cut}")
    for (k, p), (j, q) in combinations(prefixes, 2):
        for h in range(1, 1 << (n - max(k, j))):
            a, t = data[p + (h << k)]
            b, u = data[q + (h << j)]
            if a not in (1, 2) or b not in (1, 2):
                continue
            conflict = a != b if mode == "route" else t % 3 != u % 3
            if conflict:
                break
        else:
            raise ValueError(f"no {mode} conflict at width {n} for {(k, p)}, {(j, q)}")
    return len(prefixes)


def verify(report):
    """Check every census and every claimed lower bound by concrete completions."""
    try:
        if (report["format"] != "oel.d29.routes.v1" or report["code"] != 14031
                or report["rows"] != _ROWS or report["limit"] != 1024):
            raise ValueError("unexpected D2.9 scanner or sample")
        cases = report["cases"]
        if [case["width"] for case in cases] != list(range(4, 17)):
            raise ValueError("expected every width from 4 to 16")
        data = observations()
        for n, case in enumerate(cases, 4):
            statuses = [r for r, _ in data[1:1 << n]]
            if case["counts"] != [statuses.count(i) for i in (1, 2, 3, 0)]:
                raise ValueError(f"wrong route census at width {n}")
            if [cut["k"] for cut in case["cuts"]] != list(range(n)):
                raise ValueError(f"wrong cut list at width {n}")
            for mode in ("route", "clock"):
                _clique(data, n, mode, None, case[mode])
                for k, cut in enumerate(case["cuts"]):
                    size = _clique(data, n, mode, k, cut[mode+"Proof"])
                    if cut[mode] != size:
                        raise ValueError(f"wrong {mode} bound at width {n}, cut {k}")
        return data
    except (KeyError, TypeError) as exc:
        raise ValueError("malformed D2.9 sample") from exc


def check_coloring(data, n, mode, cut, proof, colors):
    """Check a replay's color classes, indexed by first occurrence of each row.

    Reconstruct rows by striding through a byte per input. Zero is blank,
    so trailing blanks and absent high words agree across different cuts.
    """
    if (mode not in ("route", "clock") or type(n) is not int or not 4 <= n <= 16
            or (cut is not None and (type(cut) is not int or not 0 <= cut < n))):
        raise ValueError("unexpected graph parameters")
    if not isinstance(proof, dict) or any(type(proof.get(key)) is not int
                                         for key in ("profiles", "edges", "upper")):
        raise ValueError("malformed graph counts")
    labels = bytes((r if mode == "route" else 1 + (-t) % 3) if r in (1, 2) else 0
                   for r, t in data[:1 << n])
    rows = {}
    for k in range(n) if cut is None else [cut]:
        stride = 1 << k
        for p in range(stride):
            row = labels[p+stride::stride].rstrip(b"\0")
            rows.setdefault(row, len(rows))
    if len(rows) != proof["profiles"] or len(colors) != proof["upper"]:
        raise ValueError("incorrect profile or color count")
    assigned = [None] * len(rows)
    for color, mask in enumerate(colors):
        if type(mask) is not int or mask <= 0 or mask.bit_length() > len(rows):
            raise ValueError("invalid color class")
        for i in range(len(rows)):
            if mask & (1 << i):
                if assigned[i] is not None:
                    raise ValueError("profile colored twice")
                assigned[i] = color
    if None in assigned:
        raise ValueError("uncolored profile")
    edges = 0
    for (a, i), (b, j) in combinations(rows.items(), 2):
        if any(x and y and x != y for x, y in zip(a, b)):
            if assigned[i] == assigned[j]:
                raise ValueError("incompatible profiles in the same color class")
            edges += 1
    if edges != proof["edges"]:
        raise ValueError("incorrect edge count")
