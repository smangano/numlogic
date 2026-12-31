"""Host-owned obligations for one checked proof, including later answers.

The host constructs the types from the original program. IDs select tasks;
a returned verdict, a theorem name or a prior JSON report cannot close one.
"""

import ast
from hashlib import sha256
from subprocess import TimeoutExpired

from . import d214apply, d216, d216gate, d217lang, d217lean


def _hash(value):
    return sha256(d216._encode(value)).hexdigest()


def _children(node):
    # Only syntactic top-level conjunctions are split. In particular do not
    # move a quantifier, split an implication or strengthen a disjunction.
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitAnd):
        return node.left, node.right
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == "And" and len(node.args) == 2):
        return node.args
    return None


def obligations(task, parent, evidence):
    """After the parent has checked, reconstruct every leaf with its exact context."""
    if "assuming" not in parent:
        return []
    compiler = d217lang._environment(parent, task["goal"] != "clock", True)
    for decl in parent["defs"] + parent["lemmas"]:
        d217lang._bind(compiler.env, decl["name"])
    text = parent["assuming"]
    context = _hash(["oel.d219.v1", task, d217lean.target(task), parent, evidence])
    leaves = []

    def walk(node, path):
        parts = _children(node)
        if parts is None:
            term = compiler.node(compiler.env, node, 1)
            leaves.append(dict(id=_hash([context, path, term]), path=path, term=term,
                               claim=ast.get_source_segment(text, node), status="open"))
        else:
            walk(parts[0], path+"L")
            walk(parts[1], path+"R")

    walk(ast.parse(text, mode="eval").body, "")
    return leaves


def _projection(path):
    value = "h"
    for side in path:
        value = ("(And.left " if side == "L" else "(And.right ") + value + ")"
    return value


def _tree(terms, prefix=""):
    if prefix in terms:
        return terms[prefix]
    return "⟨" + _tree(terms, prefix+"L") + ", " + _tree(terms, prefix+"R") + "⟩"


def _targets(leaves, compile_module, replay):
    # The two directions are checked *before* looking at any answer. In
    # particular, a decomposed goal cannot silently differ from 'pending'.
    lines = ["import D217Proof", "namespace Proposal"]
    names = []
    for i, leaf in enumerate(leaves):
        lines.append(f"def due{i} : Prop := {leaf['term']}")
        lines.append(f"theorem project{i} (h : pending) : due{i} := {_projection(leaf['path'])}")
        names.append(f"Proposal.project{i}")
    params = " ".join(f"(p{i} : due{i})" for i in range(len(leaves)))
    tree = _tree({leaf["path"]: f"p{i}" for i, leaf in enumerate(leaves)})
    lines += [f"theorem collect {params} : pending := {tree}", "end Proposal", ""]
    compile_module("D219Goals", "\n".join(lines).encode())
    replay(["D219Goals"])
    d214apply._audit(compile_module, "D219Goals", [*names, "Proposal.collect"])


def shortcut(leaves, compile_module, replay):
    """Test for a direct projection or contradiction. A miss is inconclusive."""
    for kind in ("direct", "contradiction"):
        # Include the entire premise too, even if it was a conjunction.
        lines = ["import D219Goals", "theorem probe (h : Proposal.pending) : D216.Target := by",
                 "  first"]
        for path in dict.fromkeys(["", *(leaf["path"] for leaf in leaves)]):
            term = _projection(path)
            lines.append("  | exact " + (term if kind == "direct" else "False.elim " + term))
        lines.extend(['  | fail "D219_NO_PROJECTION"', ""])
        name = "D219Probe" + kind
        try:
            compile_module(name, "\n".join(lines).encode())
        except RuntimeError as exc:
            if "error: D219_NO_PROJECTION" in str(exc):
                continue
            limits = ("maximum number of heartbeats", "maximum recursion depth", "deterministic timeout")
            if isinstance(exc.__cause__, TimeoutExpired) or any(reason in str(exc) for reason in limits):
                return "resource"
            raise
        replay([name])
        d214apply._audit(compile_module, name, ["probe"])
        return kind
    return "miss"


def _answer(i, task, parent, proof, compile_module, replay):
    if type(proof) is not dict or set(proof) != {"kind", "defs", "lemmas", "proof"}:
        raise ValueError("answer with an unconditional proof and no new plan")
    inherited = [d["name"] for d in parent["defs"] + parent["lemmas"]]
    if "using" in parent:
        proof = dict(proof, using=parent["using"])
    trace = d217lang.compile_proof(proof, scanner=task["goal"] != "clock",
                                   credit=True, inherited=inherited)
    # Siblings cannot name one another. Neither pending nor the conditional
    # proof is in the input language. No answer can specify its own type.
    namespace = f"Answer{i}"
    module = f"D219Answer{i}"
    trace[-1]["statement"] = f"theorem accepted : Proposal.due{i} := by"
    source, mapping = d217lean._module(trace, ["import D219Goals"], namespace)
    try:
        compile_module(module, source.encode())
    except RuntimeError as exc:
        d217lean._diagnose(exc, mapping, module)
    replay([module])
    names = [namespace + ".u_" + d["name"] for d in trace[:-1]]
    d214apply._audit(compile_module, module, [*names, namespace + ".accepted"])


def _complete(n, compile_module, replay):
    refs = " ".join(f"Answer{i}.accepted" for i in range(n))
    lines = [*(f"import D219Answer{i}" for i in range(n)),
             f"theorem discharged : Proposal.pending := Proposal.collect {refs}",
             "theorem completeTarget : D216.Target := Proposal.accepted discharged", ""]
    compile_module("D219Complete", "\n".join(lines).encode())
    replay(["D219Complete"])
    d214apply._audit(compile_module, "D219Complete", ["discharged", "completeTarget"])


def match_answers(leaves, answers):
    if type(answers) is not list or len(d216._encode(answers)) > 131072:
        raise ValueError("expected a list of answers within 128 KiB")
    ids = {leaf["id"] for leaf in leaves}
    proposals = {}
    for row in answers:
        if (type(row) is not dict or set(row) != {"id", "proposal"} or type(row["id"]) is not str
                or row["id"] not in ids or row["id"] in proposals):
            raise ValueError("expected one proposal per selected obligation of this submission")
        proposals[row["id"]] = row["proposal"]
    return proposals


def check(task, parent, leaves, answers, compile_module, replay):
    """Keep failed answers open. Close the parent only by kernel composition."""
    proposals = match_answers(leaves, answers)
    if not leaves:
        return "none", True
    _targets(leaves, compile_module, replay)
    probe = shortcut(leaves, compile_module, replay)
    for i, leaf in enumerate(leaves):
        # Even a second check of the same records must replay every answer.
        leaf["status"] = "open"
        for field in ("answer_sha256", "attempt", "reason"):
            leaf.pop(field, None)
        if leaf["id"] not in proposals:
            continue
        proof = proposals[leaf["id"]]
        leaf["answer_sha256"] = _hash(proof)
        try:
            _answer(i, task, parent, proof, compile_module, replay)
        except d216gate.ResourceLimit:
            leaf["attempt"] = "resource"
        except ValueError as exc:
            leaf.update(attempt="rejected", reason=str(exc).splitlines()[0])
        else:
            leaf.update(attempt="proved", status="closed")
    complete = all(leaf["status"] == "closed" for leaf in leaves)
    if complete:
        _complete(len(leaves), compile_module, replay)
    return probe, complete
