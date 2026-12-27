"""Check layered 1494 certificates independently of the search.

Read one JSON object per file. For c = 2*n + 1, layers[0..c-1] contain
[zero_child, one_child] pairs with IDs local to the next layer. Start at
node 0, read all c bits low first, and end at 0 (reject) or 1 (accept).
Every listed node must be reachable and distinct as a residual language.

The scanner uses the base-six encoding of lean/SmallMachineSlow.lean
(row, next, out, flush and tick), including both zero-tail wires.
"""

import argparse
import json
from pathlib import Path


TABLE = [[divmod(1494 // 6 ** (2 * q + b) % 6, 2) for b in (0, 1)] for q in range(3)]


def flush(q):
    q, first = TABLE[q][0]
    q, second = TABLE[q][0]
    if TABLE[q][0] != (q, 0):
        raise ValueError("unverified infinite zero tail")
    return first + 2 * second


def check_layers(layers, c):
    if not isinstance(layers, list) or len(layers) != c:
        raise ValueError(f"expected {c} layers")
    # Every reachable node has both edges available, even in rejected words.
    used = {0}
    widths = []
    for k, layer in enumerate(layers):
        if not isinstance(layer, list) or used != set(range(len(layer))):
            raise ValueError(f"unreachable or missing node at cut {k}")
        widths.append(len(layer))
        used.clear()
        pairs = set()
        for edge in layer:
            if (
                not isinstance(edge, list)
                or len(edge) != 2
                or any(type(j) is not int or j < 0 for j in edge)
            ):
                raise ValueError(f"invalid edge at cut {k}")
            used.update(edge)
            pairs.add(tuple(edge))
        # Distinct child pairs at all layers imply distinct suffix sets
        # by induction from the two different terminal labels.
        if len(pairs) != len(layer):
            raise ValueError(f"duplicate child pair at cut {k}")
    if not used <= {0, 1}:
        raise ValueError("invalid terminal")
    widths.append(len(used))
    return widths


def count(layers, free):
    """Count admitted inputs when only the lowest free bits vary."""
    totals = [0, 1]
    for k in reversed(range(len(layers))):
        totals = [totals[a] + (totals[b] if k < free else 0) for a, b in layers[k]]
    return totals[0]


def check_step(layers):
    # After k bits the output reader trails by one position, since tick
    # drops the first emission. Equal triples have the same continuation
    # for every suffix, so one prefix per triple suffices for witnesses.
    states = {(0, 0, 0): 0}
    for k, layer in enumerate(layers):
        following = {}
        for (src, q, dst), prefix in states.items():
            for bit, child in enumerate(layer[src]):
                r, emission = TABLE[q][bit]
                out = layers[k - 1][dst][emission] if k else dst
                following.setdefault((child, r, out), prefix | (bit << k))
        states = following

    for (accept, q, dst), x in states.items():
        if accept:
            # The first flush bit fills position c-1. Any further one
            # escapes the ceiling, even if the truncated output is admitted.
            tail = flush(q)
            if tail > 1:
                raise ValueError(f"overflow from {x}")
            if not layers[-1][dst][tail]:
                raise ValueError(f"rejected successor of {x}")


def verify(cert):
    n = cert.get("n") if isinstance(cert, dict) else None
    if type(n) is not int or n < 1:
        raise ValueError("expected positive integer n")
    c = 2 * n + 1
    layers = cert.get("layers")
    widths = check_layers(layers, c)
    if count(layers, n) != 1 << n:
        raise ValueError("missing start")
    check_step(layers)
    peak = max(widths)
    admitted = count(layers, c)
    height = next(k for k in range(n, c + 1) if count(layers, k) == admitted)
    return dict(
        n=n,
        ceiling=c,
        admitted=admitted,
        height=height,
        widths=widths,
        peak=peak,
        peak_cuts=[k for k, w in enumerate(widths) if w == peak],
        bits=(peak - 1).bit_length(),
    )


def self_test():
    def language(n, accepted):
        # Tiny truth tables, reduced from the leaves up.
        c = 2 * n + 1
        ids = [int(x in accepted) for x in range(1 << c)]
        layers = []
        for k in reversed(range(c)):
            size = 1 << k
            pairs = list(zip(ids[:size], ids[size:]))
            unique = sorted(set(pairs))
            layers.insert(0, [list(pair) for pair in unique])
            ids = [unique.index(pair) for pair in pairs]
        return dict(n=n, layers=layers)

    # All three-bit languages. The eight literal ticks include two overflows.
    successors = [0, 3, 7, 0, 14, 1, 1, 14]
    for mask in range(256):
        accepted = {x for x in range(8) if (mask >> x) & 1}
        valid = {0, 1} <= accepted and all(successors[x] in accepted for x in accepted)
        try:
            result = verify(language(1, accepted))
        except ValueError as exc:
            if valid or str(exc).split()[0] not in {"missing", "overflow", "rejected"}:
                raise AssertionError(mask) from exc
        else:
            if not valid or result["admitted"] != len(accepted):
                raise AssertionError(mask)

    # 14 -> 29 uses the first flush bit in the last available position.
    rows = {0, 1, 2, 3, 5, 7, 14, 29}
    if verify(language(2, rows))["admitted"] != len(rows):
        raise AssertionError("failed five-bit example")
    for missing in (29, 2):
        try:
            verify(language(2, rows - {missing}))
        except ValueError as exc:
            reason = "missing start" if missing == 2 else "rejected successor of 14"
            if str(exc) != reason:
                raise
        else:
            raise AssertionError(f"accepted despite missing {missing}")


def check_record(info):
    """Independently attain the claimed height, using a short integer orbit."""
    seed, ticks = {
        14: (8220, 14),
        15: (16432, 18),
        16: (33372, 44),
        17: (33372, 44),
        18: (33372, 44),
        19: (262216, 36),
        20: (524544, 43),
    }[info["n"]]
    x = seed
    for _ in range(ticks):
        q = y = i = 0
        while x or q:
            q, out = TABLE[q][x & 1]
            y |= out << i
            i += 1
            x >>= 1
        x = y >> 1
    if seed >= 1 << info["n"] or x.bit_length() != info["height"]:
        raise ValueError("orbit does not witness the certified height")
    return dict(seed=seed, ticks=ticks, value=x)


def column_agreement(layers):
    """Last consecutive cut with exactly the column-word partition.

    Carry the scanner column and the proposed node in parallel. Compare
    the two partitions by testing that their reachable pairs are bijective.
    """
    pairs = {((), 0)}
    for k, layer in enumerate(layers):
        after = set()
        for column, node in pairs:
            for b, dst in enumerate(layer[node]):
                out = b
                following = []
                for q in (*column, 0):
                    r, out = TABLE[q][out]
                    following.append(r)
                after.add((tuple(following), dst))
        if len(after) != len({w for w, _ in after}) or len(after) != len({d for _, d in after}):
            return k
        pairs = after
    return len(layers)


def unpad(cert, target):
    """Use this same closed set for smaller starts when its high bits are zero."""
    original = verify(cert)
    c = 2 * target + 1
    if not 1 <= target <= original["n"] or original["height"] > c:
        raise ValueError("cannot remove these padding bits")
    # Evaluate all the omitted edges on zero and relabel the new terminals.
    layers = cert["layers"]
    labels = [0, 1]
    for layer in reversed(layers[c:]):
        labels = [labels[zero] for zero, _ in layer]
    last = [[labels[a], labels[b]] for a, b in layers[c - 1]]
    return {"n": target, "layers": layers[: c - 1] + [last]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--pilot",
        action="store_true",
        help="check saved height witnesses and compare scanner columns",
    )
    parser.add_argument(
        "--reuse-at", type=int, help="remove always-zero padding and check a smaller width"
    )
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    if not args.files and not args.self_test:
        parser.error("supply a certificate file or --self-test")
    if args.self_test:
        self_test()
    for path in args.files:
        try:
            cert = json.loads(path.read_text())
            if args.reuse_at is not None:
                cert = unpad(cert, args.reuse_at)
            result = verify(cert)
            if args.pilot:
                result["witness"] = check_record(result)
                result["same_through_cut"] = column_agreement(cert["layers"])
        except ValueError as exc:
            parser.error(f"{path}: {exc}")
        print(json.dumps(dict(file=str(path), **result)))


if __name__ == "__main__":
    main()
