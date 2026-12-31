"""Compile data to a small, fixed subset of Lean. No proposer text is pasted.

Expressions borrow Python notation solely for its parser and precedence.
Every emitted token is a fixed operator, a bounded numeral or a checked,
prefixed identifier. The list of known facts is deliberately easy to audit.
"""

import ast
import keyword
import re
import warnings

from . import d216


# Only generic facts. Never add a task's desired lemma to this dictionary.
FACTS = {n: n for n in (
    "Nat", "Prop", "True", "False", "And", "Or", "Not", "Nat.succ", "Nat.zero",
    "Nat.le_refl", "Nat.le_trans", "Nat.lt_trans", "Nat.lt_of_le_of_lt",
    "Nat.lt_of_lt_of_le", "Nat.le_of_lt", "Nat.ne_of_lt", "Nat.succ_le_of_lt",
    "Nat.add_assoc", "Nat.add_comm", "Nat.add_left_cancel", "Nat.mul_comm",
    "Nat.mul_assoc", "Nat.zero_add", "Nat.add_zero", "Nat.add_mod", "Nat.add_mul",
    "Nat.mod_eq_of_lt", "Nat.mod_add_mod", "Nat.mod_add_div", "Nat.mod_lt",
    "Nat.div_le_self", "Nat.zero_div", "Nat.max_le", "Nat.le_max_left",
    "Nat.le_max_right", "Nat.mul_div_cancel_left", "Nat.mul_div_cancel",
    "Nat.mul_le_mul_left", "Nat.add_le_add_left", "Nat.lt_succ_self",
    "Nat.mul_add", "Nat.succ_eq_add_one", "Nat.pow_succ", "Nat.pow_zero", "Nat.pow_le_pow_right",
    "Eq.refl", "Eq.symm", "Eq.trans", "congrArg", "And.intro", "And.left",
    "And.right", "Exists.intro", "Or.inl", "Or.inr", "False.elim", "Fin.val", "Fin.ext", "Nat.le_succ",
    "max", "min", "rfl", "trivial",
)}
FOLDS = {name: "D218." + name for name in ("fold", "foldZero", "foldStep")}
SCANNER = {n: "SmallMachineSlow." + n for n in (
    "State", "Bit", "row", "next", "out", "low", "flush", "Flushes", "scan",
    "tick", "run", "scan_zero", "scan_step", "tick_step", "NoRepeat",
    "NoRepeat.escapes", "Escapes",
)}
SCANNER.update(code="D216.code", valid="D216.valid", Cycles="SmallMachineBound.Cycles",
               repeat_of_bounded="SmallMachineBound.repeat_of_bounded",
               finite_max="SmallMachineBound.finite_max")
_OP = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "/", ast.Mod: "%",
       ast.Pow: "^", ast.Eq: "=", ast.NotEq: "≠", ast.Lt: "<", ast.LtE: "≤",
       ast.Gt: ">", ast.GtE: "≥", ast.BitAnd: "∧", ast.BitOr: "∨"}
_BINARY = {"fn": "→", "implies": "→", "divides": "∣", "iff": "↔"}
_BIND = {"allN": "∀", "someN": "∃", "funN": "fun", "allState": "∀", "allBit": "∀"}
_SPECIAL = {"pair", "auto", "infer", "target", "accepted", *_BINARY, *_BIND}


def _name(x, env):
    if (type(x) is not str or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,39}", x)
            or keyword.iskeyword(x) or x in _SPECIAL or x in env):
        raise ValueError("invalid, reserved or repeated name")
    return "u_" + x


def _bind(env, name):
    token = _name(name, env)
    env[name] = token
    return token


class _Compiler:
    def __init__(self, scanner):
        self.env = {**FACTS, **(SCANNER if scanner else {}), "target": "D216.Target"}
        self.budget = 4096
        self.trace = []
        self.uses = set()

    def spend(self, depth):
        self.budget -= 1
        if depth > 32 or self.budget < 0:
            raise ValueError("program exceeds structural budget")

    def ref(self, env, name):
        if type(name) is not str or name not in env:
            raise ValueError(f"unknown name {str(name)[:64]!r}")
        if name in self.env and self.env[name].startswith("u_"):
            self.uses.add(name)
        return env[name]

    def expr(self, env, s):
        if (type(s) is not str or len(s) > 1024 or
                not re.fullmatch(r"[A-Za-z0-9_.,: +*/%()<>!=&|-]+", s)):
            raise ValueError("expected a bounded expression")
        try:
            # Python can warn about malformed literals before producing an
            # AST. Keep those warnings on the candidate side of the boundary.
            with warnings.catch_warnings():
                warnings.simplefilter("error", SyntaxWarning)
                parsed = ast.parse(s, mode="eval")
        except (SyntaxError, SyntaxWarning, ValueError, RecursionError) as exc:
            raise ValueError("invalid expression") from exc
        return self.node(env, parsed.body, 1)

    def node(self, env, t, depth):
        self.spend(depth)
        def sub(c):
            return self.node(env, c, depth + 1)

        if isinstance(t, ast.Constant) and type(t.value) is bool:
            return "True" if t.value else "False"
        if isinstance(t, ast.Constant) and type(t.value) is int and 0 <= t.value < 2**64:
            return str(t.value)
        if isinstance(t, ast.Name):
            if t.id in ("infer", "auto"):
                return "_" if t.id == "infer" else "(by omega)"
            return self.ref(env, t.id)
        if (isinstance(t, ast.Attribute) and isinstance(t.value, ast.Constant)
                and t.value.value is False and t.attr == "elim"):
            return self.ref(env, "False.elim")
        if isinstance(t, ast.Attribute) and isinstance(t.value, ast.Name):
            return self.ref(env, t.value.id + "." + t.attr)
        if isinstance(t, ast.BinOp) and type(t.op) in _OP:
            return f"({sub(t.left)} {_OP[type(t.op)]} {sub(t.right)})"
        if isinstance(t, ast.Compare) and len(t.ops) == 1 and type(t.ops[0]) in _OP:
            return f"({sub(t.left)} {_OP[type(t.ops[0])]} {sub(t.comparators[0])})"
        if isinstance(t, ast.Call) and not t.keywords and 1 <= len(t.args) <= 16:
            tag = t.func.id if isinstance(t.func, ast.Name) else None
            if tag in _BINARY and len(t.args) == 2:
                return f"({sub(t.args[0])} {_BINARY[tag]} {sub(t.args[1])})"
            if tag == "pair" and len(t.args) >= 2:
                return "⟨" + ", ".join(sub(x) for x in t.args) + "⟩"
            if tag in _BIND and len(t.args) == 1 and isinstance(t.args[0], ast.Lambda):
                lam = t.args[0]
                a = lam.args
                if (len(a.args) != 1 or a.defaults or a.vararg or a.kwarg or a.posonlyargs
                        or a.kwonlyargs):
                    raise ValueError("expected one bound variable")
                local = dict(env)
                x = _bind(local, a.args[0].arg)
                ty = self.ref(env, {"allState": "State", "allBit": "Bit"}.get(tag, "Nat"))
                sep = " =>" if tag == "funN" else ","
                body = self.node(local, lam.body, depth + 1)
                return f"({_BIND[tag]} ({x} : {ty}){sep} {body})"
            return "(" + " ".join([sub(t.func), *(sub(x) for x in t.args)]) + ")"
        raise ValueError("unsupported expression")

    def block(self, env, steps, indent=2):
        if type(steps) is not list or not 1 <= len(steps) <= 96:
            raise ValueError("expected a nonempty proof block")
        lines = []
        for i, step in enumerate(steps, 1):
            self.spend(indent // 2)
            try:
                if type(step) is not list or not step or type(step[0]) is not str:
                    raise ValueError("expected a proof operation")
                lines.extend(self.step(env, step[0], step[1:], indent))
            except ValueError as exc:
                raise ValueError(f"step {i}: {exc}") from exc
        return lines

    def step(self, env, op, args, indent):
        pad = " " * indent
        def expr(x):
            return self.expr(env, x)
        def ref(x):
            return self.ref(env, x)

        if op in ("omega", "rfl", "constructor", "assumption", "symm", "left", "right") and not args:
            return [pad + op]
        if op == "decide" and not args:
            return [pad + "decide +kernel"]
        if op in ("exact", "apply", "change") and len(args) == 1:
            return [pad + op + " " + expr(args[0])]
        if op == "intro" and args:
            return [pad + "intro " + " ".join(_bind(env, x) for x in args)]
        if op == "split" and len(args) == 4:
            term, name, left, right = args
            local = dict(env)
            hyp = _bind(local, name)
            return [pad + "rcases " + expr(term) + " with " + hyp + " | " + hyp,
                    pad + "·", *self.block(dict(local), left, indent + 2),
                    pad + "·", *self.block(local, right, indent + 2)]
        if op == "obtain" and len(args) == 2:
            names, term = args
            if type(names) is not list or not 2 <= len(names) <= 16:
                raise ValueError("expected a list of names to unpack")
            value = expr(term)
            return [pad + "obtain ⟨" + ", ".join(_bind(env, x) for x in names) + "⟩ := " + value]
        if op == "have" and len(args) == 2:
            value = expr(args[1])
            return [pad + "have " + _bind(env, args[0]) + " := " + value]
        if op == "have" and len(args) == 3:
            ty = expr(args[1])
            body = self.block(dict(env), args[2], indent + 2)
            return [pad + "have " + _bind(env, args[0]) + " : " + ty + " := by", *body]
        if op in ("rw", "rw_at", "unfold", "unfold_at", "simp", "simp_at") and args:
            at = op.endswith("_at")
            tail = " at " + ref(args[0]) if at else ""
            rules = args[int(at):]
            if not rules:
                raise ValueError("expected rewrite rules")
            if op.startswith("unfold"):
                return [pad + "unfold " + " ".join(ref(s) for s in rules) + tail]
            def rule(s):
                return "← " + expr(s[1:]) if type(s) is str and s.startswith("-") else expr(s)
            tac = "simp only" if op.startswith("simp") else "rw"
            return [pad + tac + " [" + ", ".join(rule(s) for s in rules) + "]" + tail]
        if op in ("induct", "strong") and len(args) == 5:
            var, new, hyp, base, step = args
            local = dict(env)
            binder = _bind(local, new) + " " + _bind(local, hyp)
            if op == "strong":
                if base is not None:
                    raise ValueError("strong induction takes one branch")
                return [pad + "induction " + ref(var) + " using Nat.strongRecOn with",
                        pad + "| ind " + binder + " =>", *self.block(local, step, indent + 2)]
            return [pad + "induction " + ref(var) + " with",
                    pad + "| zero =>", *self.block(dict(env), base, indent + 2),
                    pad + "| succ " + binder + " =>", *self.block(local, step, indent + 2)]
        if op == "cases" and len(args) == 4:
            h, claim, yes, no = args
            local = dict(env)
            name = _bind(local, h)
            return [pad + "by_cases " + name + " : " + expr(claim),
                    pad + "·", *self.block(dict(local), yes, indent + 2),
                    pad + "·", *self.block(local, no, indent + 2)]
        raise ValueError("unsupported proof operation or arity")

    def declaration(self, kind, data):
        self.uses = set()
        if kind == "goal":
            name, statement = "accepted", "theorem accepted : D216.Target := by"
            lines = self.block(dict(self.env), data)
        else:
            field = "value" if kind == "def" else "proof"
            if type(data) is not dict or set(data) != {"name", "params", "type", field}:
                raise ValueError("unexpected declaration fields")
            name = data["name"]
            token = _name(name, self.env)
            env = dict(self.env)
            if type(data["params"]) is not list or len(data["params"]) > 24:
                raise ValueError("expected a parameter list")
            params = []
            for p in data["params"]:
                if type(p) is not list or len(p) != 2:
                    raise ValueError("expected a typed parameter")
                ty = self.expr(env, p[1])
                params.append(f" ({_bind(env, p[0])} : {ty})")
            ty = self.expr(env, data["type"])
            statement = ("def" if kind == "def" else "theorem") + " " + token + "".join(params)
            statement += " : " + ty + (" :=" if kind == "def" else " := by")
            lines = (["  " + self.expr(env, data[field])] if kind == "def"
                     else self.block(env, data[field]))
            self.env[name] = token
        self.trace.append(dict(kind=kind, name=name, statement=statement, lines=lines,
                               uses=sorted(self.uses)))


def _environment(proposal, scanner, credit):
    comp = _Compiler(scanner)
    if credit:
        comp.env.update(FOLDS)
    if "using" in proposal:
        if not scanner:
            raise ValueError("a clock cannot request scanner evidence")
        plan = proposal["using"]
        if type(plan) is not dict or plan.get("kind") not in ("sketch", "lock", "window", "block", "counter"):
            raise ValueError("proof support requires a sketch, window, lock, block or counter plan")
        if plan["kind"] in ("block", "counter"):
            from . import d220lean
            comp.env.update({n: "D220." + n for n in d220lean.names(plan["kind"])})
        elif plan["kind"] == "window":
            comp.env.update(windowBound="D217.windowBound")
        elif plan["kind"] == "lock":
            comp.env.update(locked="D217.locked")
        else:
            comp.env.update(cost="D217.cost", dropCost="D217.dropCost", fitsCost="D217.fitsCost")
    return comp


def compile_proof(proposal, *, scanner, credit=False, inherited=()):
    """Return the rendered declarations and syntactic references in order."""
    required = {"kind", "defs", "lemmas", "proof"}
    optional = {"using", "assuming"} if credit else {"using"}
    if (type(proposal) is not dict or not required <= set(proposal) <= required | optional
            or proposal["kind"] != "proof"):
        raise ValueError("proof requires definitions, lemmas and a final proof")
    if len(d216._encode(proposal)) > 65536:
        raise ValueError("proof exceeds 64 KiB")
    comp = _environment(proposal, scanner, credit)
    for name in inherited:
        comp.env[name] = "Proposal." + _name(name, comp.env)
    for key, kind in (("defs", "def"), ("lemmas", "lemma")):
        if type(proposal[key]) is not list or (not credit and len(proposal[key]) > 24):
            raise ValueError("expected a declaration list" if credit else "expected at most 24 declarations per group")
        for i, entry in enumerate(proposal[key], 1):
            try:
                if credit and type(entry) is dict and entry.get("name") == "pending":
                    raise ValueError("reserved declaration name")
                comp.declaration(kind, entry)
            except ValueError as exc:
                raise ValueError(f"{kind} {i}: {exc}") from exc
    if "assuming" in proposal:
        # A named open proposition is checked as a premise, never asserted.
        comp.uses = set()
        term = comp.expr(comp.env, proposal["assuming"])
        comp.trace.append(dict(kind="premise", name="pending", statement="def pending : Prop :=",
                               lines=["  " + term], uses=sorted(comp.uses)))
    try:
        comp.declaration("goal", proposal["proof"])
        if "assuming" in proposal:
            comp.trace[-1]["statement"] = "theorem accepted : pending → D216.Target := by"
    except ValueError as exc:
        raise ValueError(f"goal: {exc}") from exc
    return comp.trace
