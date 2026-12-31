"""Closed Lean terms for a host-authored D216Task. No proposer Lean syntax.

Binder indices are zero-based, innermost first. Universes, types and all
implicit arguments are explicit. E.g. ["app", ["const","Eq.refl",[1]],
["const","Nat",[]], ["nat",0]] proves equality of the natural zero to itself.
"""

import json
from pathlib import Path
import re

from .d214apply import _audit


_GATE = Path(__file__).resolve().parents[1] / "lean" / "D216Gate.lean"
_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
_MAX_NODES = 2048
_MAX_HEIGHT = 128
_MAX_BYTES = 65536
# Lean 4.29 Init/Core.lean. A kernel reduction of these helpers may invoke
# the interpreter before a post-check axiom audit could reject the proof.
_NATIVE = frozenset({"Lean.reduceBool", "Lean.reduceNat", "Lean.ofReduceBool",
                     "Lean.ofReduceNat", "Lean.trustCompiler"})


class ResourceLimit(RuntimeError):
    """Lean identified a resource limit while checking a candidate declaration."""


def constant(name, *levels):
    return ["const", name, list(levels)]


def _natural(value, limit):
    if type(value) is not int or not 0 <= value < limit:
        raise ValueError("out-of-range term integer")
    return value


def validate(term):
    """Check and reconstruct data. Bounds include flattened application spines."""
    nodes = 0

    def visit(t, depth, height):
        nonlocal nodes
        nodes += 1
        if nodes > _MAX_NODES or height > _MAX_HEIGHT:
            raise ValueError("proof term exceeds structural budget")
        if type(t) is not list or not t or type(t[0]) is not str:
            raise ValueError("expected a tagged proof term")
        tag = t[0]
        if tag == "const" and len(t) == 3:
            _, name, levels = t
            if (type(name) is not str or len(name) > 192 or not _NAME.fullmatch(name)
                    or name == "sorryAx"):
                raise ValueError("invalid constant name")
            if name in _NATIVE:
                raise ValueError("native reduction is outside the proof language")
            if type(levels) is not list or len(levels) > 16:
                raise ValueError("invalid level list")
            return [tag, name, [_natural(i, 17) for i in levels]]
        if tag in ("nat", "var", "sort") and len(t) == 2:
            limit = {"nat": 2**256, "var": depth, "sort": 17}[tag]
            return [tag, _natural(t[1], limit)]
        if tag == "app" and 3 <= len(t) <= 34:
            # The packed spine expands to len(t)-2 kernel application nodes.
            nodes += len(t) - 3
            return [tag, *(visit(item, depth, height + len(t) - 2) for item in t[1:])]
        if ((tag in ("lam", "forall") and len(t) == 3)
                or (tag == "let" and len(t) == 4)):
            return [tag, *(visit(item, depth, height + 1) for item in t[1:-1]),
                    visit(t[-1], depth+1, height+1)]
        raise ValueError("unknown proof constructor or arity")

    clean = visit(term, 0, 1)
    if len(_encode(clean)) > _MAX_BYTES:
        raise ValueError("proof term exceeds byte budget")
    return clean


def _encode(clean):
    return json.dumps(clean, ensure_ascii=True, separators=(",", ":"))


def verify(compile_module, check_modules, term):
    """Caller supplies a fresh pinned workspace with audited D216Task imports.

    ValueError rejects a term. ResourceLimit signals a candidate-side kernel
    budget. A worker timeout, tool fault or failed audit still invalidates the run.
    """
    clean = validate(term)
    # Only ASCII identifiers, tags, punctuation and decimal digits are possible.
    # Wrap this JSON in a single quoted Lean string. The trusted command decodes
    # it directly into kernel expressions without invoking Lean's term parser.
    payload = json.dumps(_encode(clean))
    source = f"import D216Gate\nrun_elab (D216Gate.check {payload})\n"
    compile_module("D216Gate", _GATE.read_bytes())
    try:
        compile_module("D216Proof", source.encode("ascii"))
    except RuntimeError as exc:
        # Only an explicit marker from the trusted decoder on this one
        # declaration can turn a compiler error into a submission outcome.
        errors = [s for s in str(exc).splitlines() if "error:" in s]
        if len(errors) == 1:
            report = re.search(r"D216Proof\.lean:2:\d+: error: D216_(REJECT|RESOURCE): (.+)$",
                               errors[0])
            if report:
                if report[1] == "RESOURCE":
                    raise ResourceLimit(report[2]) from exc
                raise ValueError(report[2]) from exc
        raise
    compile_module("D216Verified", b"import D216Proof\n"
                   b"theorem D216.checked : D216.Target := D216.accepted\n")
    check_modules(["D216Gate", "D216Proof", "D216Verified"])
    _audit(compile_module, "D216Verified", ["D216.accepted", "D216.checked"])
