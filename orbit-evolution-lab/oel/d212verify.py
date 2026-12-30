"""Independent witness and coloring checks on the frozen D2.9 observations.

A row has one byte per possible ending. A zero byte denotes missing evidence,
including a noncanonical completion. Only trailing blanks can be discarded
when comparing rows from different cuts.
"""
from itertools import combinations


_ROWS = [[1, 1], [2, 0], [2, 1], [2, 0], [2, 0], [0, 1]]
_MODES = ("route", "clock")
_POLICIES = ("full", "nonempty")
_DIRECTIONS = ("low", "high")


def _labels(data, n, mode):
    stop = 1 << n
    if not isinstance(data, (list, tuple)) or len(data) < stop:
        raise ValueError("incomplete D2.9 observations")
    result = bytearray(stop)
    for i, observation in enumerate(data[:stop]):
        if not isinstance(observation, (list, tuple)) or len(observation) != 2:
            raise ValueError("malformed D2.9 observation")
        exit_code, time = observation
        if (type(exit_code) is not int or type(time) is not int
                or not 0 <= exit_code <= 3 or not 0 <= time <= 1024):
            raise ValueError("invalid D2.9 observation")
        if exit_code in (1, 2):
            if not i or not time:
                raise ValueError("a first entrance needs positive input and time")
            result[i] = exit_code if mode == "route" else 1 + (-time) % 3
    return bytes(result)


def _row(labels, k, p, direction, policy):
    """Use suffix index h for low-first and 2**m + v for high-first."""
    full = policy == "full"
    if direction == "low":
        stride = 1 << k
        if full and k and p.bit_length() == k:
            return labels[p::stride].rstrip(b"\0")
        return (b"\0" + labels[p+stride::stride]).rstrip(b"\0")

    # Each suffix length occupies a separate block, so 0, 00, ... differ.
    # Without a prefix the suffix itself must begin with a one.
    last = len(labels) >> k
    row = bytearray(2*last)
    span = 1 if full and k else 2
    while span <= last:
        lo = 0 if k else span//2
        row[span+lo:2*span] = labels[p*span+lo:(p+1)*span]
        span *= 2
    return bytes(row).rstrip(b"\0")


def _profiles(labels, cuts, direction, policy):
    rows = {}
    for k in cuts:
        stop = 1 << k
        start = stop//2 if direction == "high" else 0
        for p in range(start, stop):
            rows.setdefault(_row(labels, k, p, direction, policy), None)
    return rows


def _conflicts(rows):
    """For each distinct row, find all incompatible earlier row indices.

    Transpose the byte rows. At a given ending, column[0] records the
    earlier rows with any label and column[c] those with label c. Removing
    the latter leaves exactly the conflicts at this ending. Union across
    endings so a pair with many witnesses is counted once.
    """
    columns = {}
    for i, row in enumerate(rows):
        bit = 1 << i
        earlier = 0
        for j, label in enumerate(row):
            if not label:
                continue
            column = columns.get(j)
            if column is None:
                column = columns[j] = [0, 0, 0, 0]
            earlier |= column[0] ^ column[label]
            column[0] |= bit
            column[label] |= bit
        yield earlier


def _counts(proof):
    if not isinstance(proof, dict) or any(type(proof.get(key)) is not int
                                         for key in ("profiles", "edges", "upper")):
        raise ValueError("malformed graph counts")
    size = proof["profiles"]
    if not 1 <= proof["upper"] <= size or not 0 <= proof["edges"] <= size*(size-1)//2:
        raise ValueError("invalid graph counts")


def check_coloring(data, n, mode, cut, proof, colors, direction, policy):
    """Check the partition and every edge count in first-occurrence order."""
    if (type(n) is not int or not 4 <= n <= 16 or mode not in _MODES
            or direction not in _DIRECTIONS or policy not in _POLICIES):
        raise ValueError("unexpected graph parameters")
    cuts = range(n+1 if policy == "full" else n)
    if cut is not None:
        if type(cut) is not int or cut not in cuts:
            raise ValueError("invalid cut")
        cuts = [cut]
    _counts(proof)
    if not isinstance(colors, (list, tuple)) or len(colors) != proof["upper"]:
        raise ValueError("incorrect color count")
    labels = _labels(data, n, mode)
    rows = _profiles(labels, cuts, direction, policy)
    if len(rows) != proof["profiles"]:
        raise ValueError("incorrect profile count")

    assigned = [0] * len(rows)
    for mask in colors:
        if type(mask) is not int or mask <= 0 or mask.bit_length() > len(rows):
            raise ValueError("invalid color class")
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            i = bit.bit_length()-1
            if assigned[i]:
                raise ValueError("profile colored twice")
            assigned[i] = mask
            remaining ^= bit
    if 0 in assigned:
        raise ValueError("uncolored profile")
    edges = 0
    for color, earlier in zip(assigned, _conflicts(rows)):
        if color & earlier:
            raise ValueError("incompatible profiles in the same color class")
        edges += earlier.bit_count()
    if edges != proof["edges"]:
        raise ValueError("incorrect edge count")


def _clique(labels, n, mode, cut, proof, direction, policy):
    _counts(proof)
    prefixes = proof["prefixes"]
    if (not isinstance(prefixes, list) or not 1 <= len(prefixes) <= proof["upper"]
            or len(prefixes)*(len(prefixes)-1)//2 > proof["edges"]
            or type(proof.get("branches")) is not int or not 0 <= proof["branches"] <= 50000):
        raise ValueError("invalid prefix witnesses or graph counts")
    limit = n if policy == "full" else n-1
    rows = {}
    for prefix in prefixes:
        if not isinstance(prefix, list) or len(prefix) != 2:
            raise ValueError("expected a prefix length and value")
        k, p = prefix
        if (type(k) is not int or type(p) is not int or not 0 <= k <= limit
                or not 0 <= p < 1 << k or (cut is not None and k != cut)
                or (direction == "high" and p.bit_length() != k)):
            raise ValueError(f"invalid {direction} prefix {prefix} at width {n}, cut {cut}")
        row = _row(labels, k, p, direction, policy)
        if row in rows:
            raise ValueError(f"duplicate {direction} {mode} profile at width {n}, cut {cut}")
        rows[row] = None
    for a, b in combinations(rows, 2):
        if not any(x and y and x != y for x, y in zip(a, b)):
            raise ValueError(f"missing {direction} {mode} conflict at width {n}, cut {cut}")
    return len(rows)


def verify(report, data):
    """Check the census and every claimed clique without running any orbits."""
    try:
        if (report["format"] != "oel.d212.directions.v1"
                or type(report["code"]) is not int or report["code"] != 14031
                or type(report["limit"]) is not int or report["limit"] != 1024
                or report["rows"] != _ROWS
                or any(type(x) is not int for row in report["rows"] for x in row)):
            raise ValueError("unexpected D2.12 scanner or sample")
        cases = report["cases"]
        if not isinstance(cases, list) or len(cases) != 13:
            raise ValueError("expected every width from 4 to 16")
        labels = {mode: _labels(data, 16, mode) for mode in _MODES}
        for n, case in enumerate(cases, 4):
            statuses = [r for r, _ in data[1:1 << n]]
            if (type(case["width"]) is not int or case["width"] != n
                    or case["counts"] != [statuses.count(i) for i in (1, 2, 3, 0)]
                    or any(type(x) is not int for x in case["counts"])):
                raise ValueError(f"wrong census or width at {n}")
            for policy in _POLICIES:
                for direction in _DIRECTIONS:
                    panel = case[policy][direction]
                    cuts = panel["cuts"]
                    if not isinstance(cuts, list) or len(cuts) != (n+1 if policy == "full" else n):
                        raise ValueError(f"wrong cut list at width {n}")
                    for mode in _MODES:
                        sample = labels[mode][:1 << n]
                        _clique(sample, n, mode, None, panel[mode], direction, policy)
                        for k, cut in enumerate(cuts):
                            if type(cut["k"]) is not int or cut["k"] != k:
                                raise ValueError(f"wrong cut at width {n}")
                            size = _clique(sample, n, mode, k, cut[mode+"Proof"], direction, policy)
                            if type(cut[mode]) is not int or cut[mode] != size:
                                raise ValueError(f"wrong {mode} bound at width {n}, cut {k}")
        return data
    except (KeyError, TypeError) as exc:
        raise ValueError("malformed D2.12 sample") from exc
