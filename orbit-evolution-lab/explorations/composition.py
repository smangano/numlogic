"""Small proof-composition control. Run as python3 -B -m explorations.composition."""

from itertools import product
import json

from oel import counter, driver, products
from oel.scanner import table


def reroot(rows):
    """The even inputs force G(y) = F(2y)//2. Odd inputs still need checking."""
    r = table(rows)
    start = r[0][0]
    return [[(dest - start) % 3, bit] for dest, bit in r[2*start:] + r[:2*start]]


def claim(rows, method, **args):
    return dict(format=driver.CLAIM, rows=rows, method=method, args=args)


def submit(candidate):
    packet = driver.produce(candidate)
    result = driver.check(candidate, packet)
    if result["verdict"] not in {"refuted", "unsupported", "verified", "conditional"}:
        raise RuntimeError(result)
    return packet, result


def leaf_proofs(rows, *, factor=False):
    """Compare ordinary complete claims with a reusable contraction subgoal."""
    scanner = table(rows)
    timings = list(product((0, 1), (1, 2)))
    for a, b in product((0, 1), repeat=2):
        for delay, period in timings:
            packet, result = submit(claim(rows, "binary", rank=[[0, a], [0, b]],
                                          delay=delay, period=period))
            if result["verdict"] == "verified":
                yield packet
    for bit, floor in product((0, 1), repeat=2):
        mark = [1-bit, bit]
        if factor:
            # The bound is independent of the timing. Keep it even if the
            # first return proposal fails. Inference failure proves nothing.
            bound = counter._infer(scanner, mark, floor)
            try:
                counter._verify(scanner, mark, floor, bound)
            except ValueError:
                continue
        for delay, period in timings:
            candidate = claim(rows, "counter", mark=mark, floor=floor, delay=delay, period=period)
            if not factor:
                packet, result = submit(candidate)
                if result["verdict"] == "verified":
                    yield packet
                continue
            try:
                terminal = products.terminal(scanner, **candidate["args"])
            except products.Counterexample:
                continue
            packet = dict(format=driver.PACKET, candidate=candidate, kind="proof",
                          body=dict(invariant=bound, terminal=terminal))
            if driver.check(candidate, packet)["verdict"] != "verified":
                raise RuntimeError("composed counter proof failed replay")
            yield packet


def plan(sources):
    """Derive conditional edges before looking up or generating any partner proof."""
    pending = []
    for source in sources:
        target = reroot(source)
        if source == target:
            raise ValueError("self-link outside this control")
        edge, status = submit(claim(source, "projection", target=target))
        pending.append((edge, status))

    # Diagnostic control: also solve the proposed target of a refuted edge.
    # Index on exact rows, never a label, a sample or the position in a list.
    bank = {}
    for edge, _ in reversed(pending):
        target = edge["candidate"]["args"]["target"]
        key = table(target)
        if key not in bank:
            bank[key] = list(leaf_proofs(target, factor=True))
    for edge, status in pending:
        target = edge["candidate"]["args"]["target"]
        partners = bank[table(target)]
        chains = []
        if status["verdict"] == "conditional":
            for partner in partners:
                result = driver.check(edge["candidate"], edge, [partner])
                if result["verdict"] != "verified":
                    raise RuntimeError("dependency failed fresh replay")
                chains.append(partner)
        yield edge, status, partners, chains


def code(rows):
    return sum((2*q+b)*6**i for i, (q,b) in enumerate(table(rows)))


def public_examples():
    # Only the evaluator knows the historical IDs. No recorded proof is loaded.
    from run_controls import scan
    sources = [scan.transitions(c) for c in (28922, 13377, 13173, 20918)]
    for edge, status, partners, chains in plan(sources):
        root = edge["candidate"]["rows"]
        target = edge["candidate"]["args"]["target"]
        direct = list(leaf_proofs(root))
        yield dict(source=code(root), target=code(target), link=status["verdict"],
                   witness=status["trace"], target_proofs=len(partners),
                   composed=len(chains), direct=len(direct),
                   additional=bool(chains and not direct))


if __name__ == "__main__":
    print(json.dumps(list(public_examples()), indent=2))
