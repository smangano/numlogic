"""Hand-authored fixtures for exercising the D2.3 archive, with live Lean checks."""
from . import d2journal, d2memory, d2response
from .__main__ import read


def build(path, examples, fixtures):
    d2journal.initialize(path)
    law = read(examples / "law.json")["law"]
    double = law["defs"].pop(0)
    zero = dict(name="zero", params=[["u", "int"], ["b", "bool"]],
                body=["call", "double", ["var", "u"]])
    triple = dict(zero, name="triple", body=["mul", ["int", 3], ["var", "u"]])
    origin = "D2.3 fixture"

    def expect(event, status):
        if event["status"] != status:
            raise RuntimeError(f"{event['title']}: expected {status}, got {event['status']}. "
                               + event["reason"])

    with d2memory.Memory(path) as m:
        def attempt(claim, title, status, **opts):
            expect(m.attempt(claim, title=title, origin=origin, **opts), status)

        program = dict(defs=[double], body=["call", "double", ["length", ["input"]]])
        expect(m.save(program, title="Twice the length", origin=origin), "saved")
        expect(m.review("protect", 1, "double", origin=origin,
                        reason="Keep doubling available before it earns a proof.",
                        partner="Digit accumulation"), "protected")

        def compare(defs, relation, left, right):
            def fold(name):
                return ["fold", ["input"], ["int", 0], name]
            return {"law": dict(defs=defs, body=[relation, fold(left), fold(right)])}

        attempt(compare([zero, triple], "eq", "zero", "triple"),
                "Doubling and tripling from zero", "open", use=(1, "double", "double"))
        defs = [zero, *law["defs"]]
        attempt(compare(defs, "eq", "append", "fill"), "Does every digit act like one?",
                "refuted", use=(3, "double", "double"))
        attempt(compare(defs, "le", "zero", "append"), "Accumulation stays nonnegative",
                "proved", use=(4, "double", "double"))
        # Select the relation from the failure before asking the proof producer.
        relation = d2response.suggest(m.get(4))["law"]["body"][0]
        attempt(compare(defs, relation, "append", "fill"), "Replace equality with an upper bound",
                "proved", parents=[4], use=(3, "double", "double"), responds_to=4)
        expect(m.compose(5, 6, title="Combine both bounds", origin=origin), "proved")
        unused = dict(name="parity", params=[["u", "int"]],
                      body=["mod", ["var", "u"], ["int", 2]])
        expect(m.save(dict(defs=[unused], body=["length", ["input"]]),
                      title="An unused parity helper", origin=origin), "saved")

        claim = read(examples / "claim.json")
        for key, label, rows in fixtures():
            attempt(dict(claim, rows=rows), label, "proved" if key == "original" else "refuted",
                    parents=[] if key == "original" else [9])
        bad = read(examples / "evidence.json")
        bad["potential"][1] = 0
        attempt(claim, "Alter one price in a valid proof", "rejected", parents=[9], evidence=bad)
        # This alternative fixes the same witness as #6 but fails on the empty word.
        strict = m.get(4)["claim"]
        strict["law"]["body"][0] = "lt"
        attempt(strict, "Try a strict upper bound", "refuted", parents=[4], responds_to=4)
        return m.snapshot()
