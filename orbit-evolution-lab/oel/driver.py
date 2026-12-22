"""Versioned data interface. The verifier never invokes a producer."""

from . import counter, products, weighted
from .scanner import orbit, table, tick


CLAIM = "oel.claim.v1"
PACKET = "oel.evidence.v1"


def _claim(candidate):
    if (type(candidate) is not dict or set(candidate) != {"format", "rows", "method", "args"}
            or candidate["format"] != CLAIM or type(candidate["method"]) is not str
            or not candidate["method"] or type(candidate["args"]) is not dict):
        raise ValueError("expected a v1 claim with rows, method and args")
    rows = table(candidate["rows"])
    method, args = candidate["method"], candidate["args"]
    if method == "projection":
        if set(args) != {"target"}:
            raise ValueError("expected projection target rows")
        table(args["target"])
    elif method in ("weighted", "binary", "counter"):
        {"weighted": weighted, "binary": products, "counter": counter}[method].validate(args)
    return rows, method, args


def _rank(args, x):
    q = value = 0
    for i in range(x.bit_length()):
        q, bit = args["rank"][2*q + ((x >> i) & 1)]
        value |= bit << i
    return value


def _failure(rows, method, args, x):
    """Recompute a violated premise directly on canonical natural numbers."""
    if type(x) is not int or x < 0 or x.bit_length() > products.MAX_STATES:
        raise ValueError("invalid witness")
    if method == "projection":
        image = tick(rows, x)
        target = tick(table(args["target"]), x // 2)
        if image // 2 != target:
            return [x, image], f"Projected image {image // 2} differs from target image {target}."
        return
    k = args["delay"]
    if method == "weighted":
        gap = args["gap"]
        path = orbit(rows, x, k + gap)
        before, after = weighted.score(args, path[k]), weighted.score(args, path[-1])
        if path[k] >= 2**(gap + args["extra"]) and after > before:
            return path, f"Cost rises from {before} to {after} across the proposed gap."
        return
    path = orbit(rows, x, k + args["period"])
    score = _rank if method == "binary" else counter.score
    before, after = score(args, x), score(args, path[1])
    if method == "counter":
        if before > args["floor"]:
            if after >= before:
                return path, f"Run above the floor fails to shrink ({before} to {after})."
            return
        if path[k] != path[-1]:
            return path, f"Run {before} is at or below the floor. Ticks {k} and {len(path)-1} differ."
    elif path[k] != path[-1] and after >= before:
        return path, f"Rank fails to decrease ({before} to {after}). Ticks {k} and {len(path)-1} differ."


def produce(candidate, probes=()):
    """Return one data packet. A failed search never refutes a claim."""
    def emit(kind, body):
        return {"format": PACKET, "candidate": candidate, "kind": kind, "body": body}

    try:
        rows, method, args = _claim(candidate)
    except ValueError as exc:
        return emit("invalid", str(exc))
    if method not in ("counter", "binary", "weighted", "projection"):
        return emit("unsupported", "No rule for this method.")
    try:
        for x in probes:
            if _failure(rows, method, args, x):
                return emit("witness", x)
        if method == "projection":
            proof = products.projection(rows, table(args["target"]))
        elif method == "weighted":
            proof = weighted.produce(rows, args)
        elif method == "counter":
            proof = counter.produce(rows, args)
        else:
            proof = products.produce(rows, args)
        return emit("proof", proof)
    except products.Counterexample as exc:
        return emit("witness", exc.x)
    except ValueError as exc:
        # Credit or interval inference can fail on true claims. A concrete
        # seed still suffices to reject a false one.
        for x in range(256):
            if _failure(rows, method, args, x):
                return emit("witness", x)
        return emit("unsupported", str(exc))


def _result(verdict, checker, detail, passed=(), trace=()):
    obligations = [{"name": name, "status": "passed", "detail": text} for name, text in passed]
    if verdict != "verified":
        status = "pending" if verdict in ("conditional", "unsupported") else "failed"
        name = {"invalid": "Evidence or claim", "refuted": "Proposed premise",
                "unsupported": "Proof search", "conditional": "Target proof"}[verdict]
        obligations.append({"name": name, "status": status, "detail": detail})
    return {"verdict": verdict, "checker": checker, "obligations": obligations,
            "trace": list(map(str, trace)), "detail": detail}


def _verify(candidate, packet, dependencies, seen):
    rows, method, args = _claim(candidate)
    if rows in seen:
        raise ValueError("circular proof dependency")
    if (type(packet) is not dict or set(packet) != {"format", "candidate", "kind", "body"}
            or packet["format"] != PACKET or type(packet["kind"]) is not str):
        raise ValueError("expected a v1 evidence packet")
    # Validate both sides. Python would otherwise equate True with 1.
    _claim(packet["candidate"])
    if candidate != packet["candidate"]:
        raise ValueError("wrong scanner or claim")
    body = packet["body"]
    if packet["kind"] == "unsupported" and type(body) is str and body and not dependencies:
        return _result("unsupported", "none", body)
    if method not in ("counter", "binary", "weighted", "projection"):
        raise ValueError("no checker for the submitted method")
    if packet["kind"] == "witness" and not dependencies:
        failure = _failure(rows, method, args, body)
        if failure is None:
            raise ValueError("witness does not violate the proposed premise")
        path, detail = failure
        return _result("refuted", "witness", detail, trace=path)
    if packet["kind"] != "proof" or (dependencies and method != "projection"):
        raise ValueError("expected proof with exactly the required dependencies")

    checker = "finite"
    if method == "projection":
        target = table(args["target"])
        if target in seen or target == rows:
            raise ValueError("circular projection")
        products.check_projection(rows, target, body)
        passed = [("Commutation", f"{len(body['states'])} states verify F(x) // 2 = G(x // 2)."),
                  ("Finite fibres", "Each y lifts only to 2y and 2y + 1.")]
        if not dependencies:
            return _result("conditional", checker, "Repetition still requires a proof for G.", passed)
        dep = dependencies[0]
        if type(dep) is not dict or "candidate" not in dep or _claim(dep["candidate"])[0] != target:
            raise ValueError("missing or wrong target certificate")
        result = _verify(dep["candidate"], dep, dependencies[1:], seen | {rows})
        if result["verdict"] != "verified":
            raise ValueError("target dependency is not a complete proof")
        passed.append(("Target proof", f"Rechecked by {result['checker']} using {dep['candidate']['method']}."))
    elif method == "binary":
        products.check(rows, args, body)
        passed = [("Product closure", f"{len(body['states'])} states include both bit successors."),
                  ("Return or descent", f"Ticks {args['delay']} and {args['delay']+args['period']} agree or the binary rank falls.")]
    elif method == "counter":
        counter.check(rows, args, body)
        passed = [("Run induction", f"{len(body['invariant'])} bounds cover initialization, both bits and flush."),
                  ("Terminal return", f"{len(body['terminal']['states'])} states check return at or below {args['floor']}.")]
    else:
        weighted.check(rows, args, body)
        checker = "lean"
        passed = [("Width and credit", f"{len(body['nodes'])} nodes verify bounded width with gap {args['gap']}."),
                  ("Small inputs", "Nonincrease also holds below the threshold." if body["small"]
                   else "Some small costs rise. Their images have a finite bound."),
                  ("Kernel replay", "Replayed the audited dependency closure and checked axioms.")]
    return _result("verified", checker, "Every orbit eventually repeats.", passed)


def _premise(method, args):
    if method == "projection":
        return "Delete the low bit before or after a tick."
    k = args["delay"]
    if method == "weighted":
        return f"Weighted words, delay {k}, gap {args['gap']}, extra {args['extra']}."
    if method == "counter":
        label = {(1, 0): "Longest zero run", (0, 1): "Longest one run",
                 (1, 1): "Word length", (0, 0): "Empty marking"}[tuple(args["mark"])]
        label += f", floor {args['floor']}"
    else:
        label = {((0, 1), (0, 0)): "Zero mask", ((0, 0), (0, 1)): "Identity rank"}.get(
            tuple(map(tuple, args["rank"])), "Binary rank")
    return f"{label}, delay {k}, period {args['period']}."


def check(candidate, packet, dependencies=()):
    """Never translate toolchain or resource failures into a mathematical verdict."""
    try:
        if len(dependencies) > 16:
            raise ValueError("too many projection dependencies")
        result = _verify(candidate, packet, dependencies, set())
        if result["verdict"] != "unsupported":
            result["detail"] = _premise(candidate["method"], candidate["args"]) + " " + result["detail"]
        return result
    except ValueError as exc:
        return _result("invalid", "none", str(exc))
