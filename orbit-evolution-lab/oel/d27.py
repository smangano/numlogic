"""D2.7 orchestration. Only post-search attribution reads a reference reader."""
from itertools import combinations

from . import d2journal, d27lean, d27program as lang, d27search, priced, scanner

FORMAT = "oel.d27.discovery.v1"
ROWS = [list(divmod(315//6**i % 6, 2)) for i in range(6)]
# A stored trace is bound to the published run. A fresh search is needed
# to reproduce proposal order and counts independently of this checksum.
PUBLISHED = "abc878828baacc00c910808c8cb6cf72f50cbc58e34b1f2a5199ecc17a59c676"


def price(reader, x):
    """The compiled reader's semantics on canonical words, including zero."""
    if type(x) is not int or x < 0:
        raise ValueError("expected a nonnegative input")
    q, value = 0, 0
    while x:
        i = 2*q+x%2
        value += reader["pay"][i]
        q = reader["next"][i]
        x //= 2
    return value+reader["end"][q]


def compare(left, right):
    """Check equality of prices, allowing different tables and pushed weights.

    Price zero separately. For every pair of memory states, store the charge
    difference on a representative low prefix. At a second arrival the
    difference must agree: either path can be completed by the same one.
    Stop only after a one. Never charge a noncanonical high zero.
    """
    for reader in (left, right):
        priced.validate(reader, max_states=lang.PRODUCT)

    def different(x):
        a, b = price(left, x), price(right, x)
        if a == b:
            raise ValueError("failed to reproduce distinguishing word")
        return dict(equal=False, seed=x, left=a, right=b)

    if left["end"][0] != right["end"][0]:
        return different(0)
    queue = [(0, 0)]
    seen = {(0, 0): (0, 0, 1)}
    for a, b in queue:
        diff, prefix, place = seen[a, b]
        for digit in (0, 1):
            i, j = 2*a+digit, 2*b+digit
            p, q = left["next"][i], right["next"][j]
            delta = diff+left["pay"][i]-right["pay"][j]
            x = prefix + digit*place
            if digit and delta+left["end"][p] != right["end"][q]:
                return different(x)
            if (p, q) not in seen:
                seen[p, q] = delta, x, 2*place
                queue.append((p, q))
            elif seen[p, q][0] != delta:
                _, y, bit = seen[p, q]
                for witness in (y+bit, x+2*place):
                    if price(left, witness) != price(right, witness):
                        return different(witness)
                raise ValueError("inconsistent prefix differences")
    return dict(equal=True, pairs=len(queue))


def _check_winner(rows, gap, winner):
    if type(winner) is not dict or set(winner) != {"program", "args", "body"}:
        raise ValueError("malformed D2.7 proof")
    program, args = winner["program"], winner["args"]
    expected = lang.compile_measure(program, gap)
    if d2journal.encode(expected) != d2journal.encode(args):
        raise ValueError("compiled reader differs from measurement")
    priced.check(rows, args, winner["body"], max_states=lang.PRODUCT)
    for x in range(512):
        if lang.measure(program, x) != price(args, x):
            raise ValueError("compiler and direct evaluation disagree")


def _proofs(report, replay, progress):
    readers = {}
    for run in report["runs"]:
        if run["winner"] is not None:
            w = run["winner"]
            _check_winner(report["rows"], report["clock"]["gap"], w)
            readers[run["method"]] = w["args"]
            if replay:
                if progress:
                    progress("Lean", run["method"])
                d27lean.replay(w["args"])
    return readers


def discover(*, progress=None, observe=None):
    """Search three times without loading any historical proof packet."""
    runs = []
    for method in d27search.POLICIES:
        run = d27search.search(ROWS, method, progress=progress,
                               observe=observe if method == "guided" else None)
        if progress:
            progress(method, run["status"], run["attempts"], run["stats"])
        runs.append(run)
    result = dict(format=FORMAT, rows=ROWS, clock=lang.clock(ROWS), runs=runs)
    _proofs(result, True, progress)
    return result


def verify(report, reference, *, replay=False, repeat=False, progress=None):
    """Bind the trace, then separately check proof, equivalence and optional rerun."""
    if d2journal.digest(report) != PUBLISHED:
        raise ValueError("expected the frozen D2.7 comparison")
    if (report["format"] != FORMAT or report["rows"] != ROWS
            or report["clock"] != lang.clock(ROWS)
            or tuple(r["method"] for r in report["runs"]) != d27search.POLICIES):
        raise ValueError("wrong scanner or search plan")
    ancestry = None
    if repeat:
        # Attribution only. Log proposal origins without drawing any random
        # numbers. Require the uninstrumented run's full transcript to match.
        records = {}
        def record(f, parents):
            records[f] = dict(attempt=len(records)+1, parents=[records[p]["attempt"] for p in parents])
        rebuilt = discover(progress=progress, observe=record)
        if d2journal.encode(report) != d2journal.encode(rebuilt):
            raise ValueError("results differ on fresh search")
        guided = next(r for r in rebuilt["runs"] if r["method"] == "guided")
        ancestry = dict(fresh=sum(not row["parents"] for row in records.values()),
                        bred=sum(bool(row["parents"]) for row in records.values()),
                        winner=records[tuple(guided["winner"]["program"]["next"])]
                        if guided["winner"] else None)
    readers = _proofs(report, replay and not repeat, progress)
    replayed = len(readers) if replay or repeat else 0
    if d2journal.digest(reference) != "d57bf7ca1c00d6da7015be8a4edfc738e9264515bae8dcf688c319923905e05f":
        raise ValueError("expected M14 reference")
    readers["M14"] = reference["candidate"]["args"]
    priced.check(ROWS, readers["M14"], reference["body"])
    if replay or repeat:
        if progress:
            progress("Lean", "price agreement")
        d27lean.agreement(readers, replay=True)
    comparisons = {a+" vs "+b: compare(readers[a], readers[b])
                   for a, b in combinations(readers, 2)}
    values = [dict(x=x, image=scanner.tick(ROWS, x),
                   price={k: price(reader, x) for k, reader in readers.items()},
                   m14_after_tick=price(readers["M14"], scanner.tick(ROWS, x)))
              for x in (0, 1, 2, 68)]
    return dict(replayed=replayed, repeated=repeat, ancestry=ancestry,
                comparisons=comparisons, examples=values)
