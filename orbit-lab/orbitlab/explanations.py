"""Source-visible replay of the witnesses retained by the M05 development audit."""

from decimal import Decimal
from pathlib import Path

from .analysis import Repetition, analyze
from .historical_evidence import CAP, HORIZON, growth_argument
from .historical_sample import DEADLINE, LARGE
from .historical_sweep import misses
from .manifest import digest, read_json
from .pairs import _matches, describe_pair, replay_edit
from .rules import Rule


FORMAT = "orbit-lab.witness.v1"
HISTORY = Path(__file__).resolve().parents[1] / "wolfram" / "historical.json"
# Pin only the original inputs. Neither the outcomes nor the prose is an input
# to the sweep or trajectory. A missing citation must leave both reproducible.
INPUTS_SHA256 = "9a1e954c1f4893f729cdb8bb16783d3873816b9e3a7214a4efa48733456611ed"


def _case(number):
    if type(number) is not int or not 1 <= number <= 20000:
        raise ValueError("expected an M05 historical pair number from 1 through 20000")
    try:
        rows = read_json(HISTORY.read_text(encoding="utf-8"))["rows"]
        inputs = [[r["number"], r["proposal"], r["comparison"]["pair"]] for r in rows]
    except (KeyError, TypeError) as exc:
        raise ValueError("expected the M05 historical comparisons") from exc
    if digest(inputs) != INPUTS_SHA256:
        raise ValueError("the original M05 pairs or proposal numbers have changed")
    for row in rows:
        if row["number"] == number:
            return row
    raise ValueError(f"pair {number} is outside the 82 retained M05 comparisons")


def _proof(number, rule, seed, citation):
    """Withhold the claim unless the M05 reference and its scope both match."""
    if not citation or not _matches(growth_argument(number, rule, seed), citation):
        return None
    if number == 3729:
        return {
            "kind": "checked_doubling", "source": citation["source"],
            "checker": "orbitlab.historical_evidence.certifies_3729_doubling",
            "hypotheses": [
                "Use the exact 3729 A tree on nonnegative integers without truncation.",
                "Start at s = 504 (111111000 in binary). For k ≥ 0 let x be s shifted left by k bits.",
            ],
            "argument": [
                "The left XOR gives 2x since x XOR x is zero. Adding 7 to x sets only the three low zeros.",
                "The blocks s and 64s occupy disjoint bits 3–8 and 9–14, counting from bit zero. "
                "Their union covers bits 4–9 of 2s.",
                "A common shift by k preserves both facts. The XOR of 64x and x + 7 thus covers "
                "every bit of 2x. The final AND returns 2x, which is s shifted left by k+1 bits. "
                "Induction gives unbounded doubling from this seed.",
            ],
        }
    if number == 3533:
        return {
            "kind": "checked_blocks", "source": citation["source"],
            "checker": "orbitlab.historical_evidence.certifies_3533_blocks",
            "hypotheses": [
                "Use the exact 3533 A tree with seed 1225 and no truncation.",
                "P(m) has prefix 10011001, then m ones, then suffix 001. It stays odd.",
            ],
            "argument": [
                "The checker verifies P(m) goes to P(m+4) at m = 0, 4 and 8 through 12.",
                "Output bit i uses only positions i−4 through i+7. At m = 12, bit 7 sees "
                "only ones in input positions 3 through 14 and zeros in the constant 6.",
                "Each extra one leaves the low end fixed and shifts the high end left. "
                "The new middle positions each see the same window as bit 7. "
                "Thus the block grows by four at every step from this seed.",
            ],
        }
    return None


def _trace(side, rule, seed, proof):
    run = analyze(rule.step, seed, DEADLINE, horizon=HORIZON, max_bits=CAP)
    cycle = None
    if isinstance(run.witness, Repetition):
        cycle = {"entry_tick": run.witness.entry_tick, "period": run.witness.period}
    # Full growth traces would repeat thousands of ever wider strings. Keep
    # the start, both early deadlines and the final edge. Replay every tick.
    ticks = (range(run.ticks + 1) if run.ticks <= 128 else
             (*range(9), DEADLINE, 64, run.ticks - 1, run.ticks))
    states = [{"tick": t, "value": str(Decimal(run.states[t])), "binary": format(run.states[t], "b")}
              for t in ticks]
    return {
        "side": side, "seed": seed, "deadline": run.deadline, "horizon": run.horizon,
        "max_bits": run.max_bits, "answer": run.answer, "stop_reason": run.stop_reason,
        "ticks": run.ticks, "cycle": cycle, "states": states, "proof": proof,
    }


def explain(number: int, *, include_proof: bool = True) -> dict:
    """Rebuild the edit and find the least counterexample to each bounded test."""
    if type(include_proof) is not bool:
        raise ValueError("include_proof must be boolean")
    row = _case(number)
    pair = row["comparison"]["pair"]
    parent = Rule(pair["parent"]["name"], pair["parent"]["expr"])
    child = replay_edit(parent, pair["edit"], pair["child"]["name"])
    if not _matches(describe_pair(parent, child), pair):
        raise ValueError("the original edit does not reproduce the M05 pair")
    rules = {"parent": parent, "child": child}
    # This bounded calculation is independent of the 4,000-bit display cap.
    # In particular 3533 reaches that cap *before* the 1,000-tick decision.
    sweeps = []
    seeds = set()
    for deadline in (DEADLINE, 64, 1000):
        minima = {side: next(misses(rule.expr, range(2, LARGE), deadline), None)
                  for side, rule in rules.items()}
        sweeps.append({"deadline": deadline, **minima})
        seeds.update(seed for seed in minima.values() if seed is not None)

    history = row.get("followup")
    citation = history.get("growth_argument") if include_proof and isinstance(history, dict) else None
    traces = [_trace(side, rule, seed, _proof(number, rule, seed, citation))
              for seed in sorted(seeds) for side, rule in rules.items()]
    replay = f"python3 -B -m orbitlab explain --pair {number}"
    if not include_proof or (number in (3533, 3729) and not any(t["proof"] for t in traces)):
        replay += " --no-proof"
    return {"format": FORMAT, "number": number, "proposal": row["proposal"], "pair": pair,
            "cutoff": LARGE, "sweeps": sweeps, "traces": traces, "replay": replay}


def verify(document: dict) -> bool:
    """Regenerate from trusted inputs. Never run the supplied command or trees."""
    if type(document) is not dict or document.get("format") != FORMAT:
        raise ValueError(f"expected {FORMAT}")
    command = document.get("replay")
    if type(command) is not str:
        raise ValueError("expected a replay command")
    expected = explain(document.get("number"), include_proof=not command.endswith(" --no-proof"))
    for key in expected:
        if key not in document or not _matches(expected[key], document[key]):
            raise ValueError(f"witness replay disagrees at {key}")
    if document.keys() != expected.keys():
        raise ValueError("unexpected witness fields")
    return True
