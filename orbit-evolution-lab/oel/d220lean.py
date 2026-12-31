"""Compile search results to local, universally quantified Lean facts.

Only the plan's bounded integers cross the trust boundary. Recompute the
witness, then prove the actual identities against D216.code, including
all unexamined higher bits. Never import a table-specific proof.
"""

from . import d214apply, d216, d216lean, d220search, scanner, weighted_kernel


BLOCK = ("onBlock", "stepClosed", "insertA", "insideA", "commuteA")
COUNTER = ("insertB", "insideB", "commuteB", "countBits", "countDrop", "chargeA", "ignoreB")


def names(kind):
    return BLOCK + (COUNTER if kind == "counter" else ())


def _lookup(expression, entries, default):
    return "".join(f"if {expression} = {key} then {value} else " for key, value in entries) + default


def _cases(domain, size, goal, body, *, digit=False):
    """Cover all permitted endings, optionally exposing one more input bit."""
    lines = [f"theorem {goal} := by", "  unfold onBlock at hx",
             "  rcases hx with " + " | ".join("h" for _ in domain)]
    for r in domain:
        lines += [f"  · obtain ⟨y, hy⟩ : ∃ y, x = {size}*y+{r} := ⟨x/{size}, by omega⟩",
                  "    subst x"]
        if digit:
            lines.append("    obtain ⟨z, rfl | rfl⟩ : ∃ z, y = 2*z+0 ∨ y = 2*z+1 := ⟨y/2, by omega⟩")
            for b in (0, 1):
                lines.append("    · " + "\n      ".join(body(r, b)))
        else:
            lines.extend("    " + line for line in body(r))
    return lines


def _tick(width, value, state, output):
    return f"tick_pack D216.valid {width} {value} {state} {output} z (by decide +kernel)"


def _insert(tag, block, width, domain, base):
    size, length = 1 << width, block["length"]
    n = size << length
    name, image = "insert"+tag, dict(block["map"])
    lookup = _lookup("x % "+str(size), image.items(), "0")
    lines = [f"def {name} (x : Nat) := {n} * (x/{size}) + ({lookup})"]
    for r, a in image.items():
        lines.extend([
            f"private theorem put{tag}{r} (y : Nat) : {name} ({size}*y+{r}) = {n}*y+{a} := by",
            f"  unfold {name}",
            f"  rw [show ({size}*y+{r})/{size} = y by omega, show ({size}*y+{r})%{size} = {r} by omega] <;> rfl"])

    def inside(r):
        return [f"rw [put{tag}{r}]", "unfold onBlock", "omega"]

    def commute(r, b):
        q, s = base[r, b]
        a = image[r] + n*b
        return [f"rw [put{tag}{r}, tick{r}_{b}, put{tag}{s}]",
                f"rw [show {n}*(2*z+{b})+{image[r]} = {2*n}*z+{a} by omega]",
                "exact " + _tick(width+length, a, q, image[s])]

    hyp = "(x : Nat) (hx : onBlock x) : "
    lines += _cases(domain, size, f"inside{tag} {hyp}onBlock ({name} x)", inside)
    lines += _cases(domain, size, f"commute{tag} {hyp}tick D216.code ({name} x) = "
                    f"{name} (tick D216.code x)", commute, digit=True)
    return lines


def _reader(d):
    def edges(key):
        return _lookup("2*i.val + b.val", enumerate(d[key]), "0")
    credits = [(4*q+2*i+j, p) for q, i, j, p in d["credits"]]
    key = "4*q.val + 2*i.val + j.val"
    return [
        "def reader : Counter where",
        "  step i b := " + edges("step"),
        "  pay i b := " + edges("pay"),
        f"  stop i := if i.val = 0 then {d['stop'][0]} else {d['stop'][1]}",
        "private def active : Reach := fun q i j => " +
        _lookup(key, [(a, "true") for a, _ in credits], "false"),
        "private def extra : Potential := fun q i j => " + _lookup(key, credits, "0"),
        "private theorem checked : Valid D216.code reader active extra := by decide +kernel"]


def _measure(args, domain, base):
    width, d = args["width"], args["counter"]
    size = 1 << width
    prices = {(q, i, j): p for q, i, j, p in d["credits"]}
    lines = _reader(d)
    lines.append(f"def countBits (x : Nat) := score reader (low x) (x/{size})")
    for r in domain:
        lines.extend([
            f"private theorem read{r} (y : Nat) : countBits ({size}*y+{r}) = score reader {r%2} y := by",
            "  unfold countBits",
            f"  have e : low ({size}*y+{r}) = {r%2} := by",
            f"    apply Fin.ext; change ({size}*y+{r})%2 = {r%2}; omega",
            f"  rw [e, show ({size}*y+{r})/{size} = y by omega]"])

    def drop(r, b):
        q, s = base[r, b]
        k, i = r % 2, s % 2
        j, pay = (d[key][2*k+b] for key in ("step", "pay"))
        cap = prices[q, i, j]
        # z = 0 needs canonical digits. For z > 0 peeling b is always legal.
        return [f"rw [tick{r}_{b}, read{s}, read{r}]",
                "by_cases hz : 0 < z",
                f"· have lim : score reader {i} (scan D216.code {q} z) ≤ score reader {j} z + {cap} :=",
                f"    score_scan D216.valid checked {q} {i} {j} z (by decide +kernel)",
                f"  have pay : score reader {k} (2*z+{b}) = score reader {j} z + {pay} :=",
                f"    score_pack reader {k} 1 {b} {j} {pay} z hz (by decide +kernel)",
                "  omega", "· have e : z = 0 := by omega", "  subst z", "  decide +kernel"]

    hyp = "(x : Nat) (hx : onBlock x) : "
    lines += _cases(domain, size, f"countDrop {hyp}countBits (tick D216.code x) ≤ countBits x",
                    drop, digit=True)

    for tag, block, law, gain in zip("AB", args["blocks"], ("chargeA", "ignoreB"), (1, 0)):
        def effect(r):
            a, length = dict(block["map"])[r], block["length"]
            s, word = a % size, a // size
            return [f"rw [put{tag}{r}, read{r}, show {size << length}*y+{a} = "
                    f"{size}*({1 << length}*y+{word})+{s} by omega, read{s}]",
                    "by_cases hy : 0 < y",
                    f"· exact score_pack reader {s%2} {length} {word} {r%2} {gain} y hy (by decide +kernel)",
                    "· have e : y = 0 := by omega", "  subst y", "  decide +kernel"]
        lines += _cases(domain, size, f"{law} {hyp}countBits (insert{tag} x) = countBits x + {gain}", effect)
    return lines


def source(task, plan, evidence):
    if task["goal"] != "cycles":
        raise ValueError("block plans require a repetition target")
    args = d220search.search(task["rows"], plan)["args"]
    if args is None or d216._encode(args) != d216._encode(evidence):
        raise ValueError("changed or missing search witness")
    table = scanner.table(task["rows"])
    width, blocks = args["width"], args["blocks"]
    size = 1 << width
    domain = [r for r, _ in blocks[0]["map"]]
    predicate = " ∨ ".join(f"x % {size} = {r}" for r in domain)
    lines = ["import D216Task", "import D220Block"]
    if "counter" in args:
        lines.append("import D220Counter")
    lines += ["namespace D220", "open SmallMachineSlow",
              "def onBlock (x : Nat) : Prop := " + predicate]
    base = {}
    for r in domain:
        for b in (0, 1):
            p = r + size*b
            q, s = base[r, b] = d220search.prefix(table, width, p)
            lines += [f"private theorem tick{r}_{b} (z : Nat) : tick D216.code ({size}*(2*z+{b})+{r}) = "
                      f"{size} * scan D216.code {q} z + {s} := by",
                      f"  rw [show {size}*(2*z+{b})+{r} = {2*size}*z+{p} by omega]",
                      "  exact " + _tick(width, p, q, s)]
    lines += _cases(domain, size, "stepClosed (x : Nat) (hx : onBlock x) : onBlock (tick D216.code x)",
                    lambda r, b: [f"rw [tick{r}_{b}]", "unfold onBlock", "omega"], digit=True)
    for tag, block in zip("AB", blocks):
        lines += _insert(tag, block, width, domain, base)
    if "counter" in args:
        lines += _measure(args, domain, base)
    return "\n".join([*lines, "end D220", ""]).encode()


def compile_support(task, plan, evidence, compile_module, replay, *, fold_ready):
    text = source(task, plan, evidence)
    modules = ["D220Block"]
    if plan["kind"] == "counter":
        if not fold_ready:
            modules.append("D218Fold")
        modules.append("D220Counter")
    for name in modules:
        compile_module(name, (d216lean._LEAN / (name+".lean")).read_bytes())
    compile_module("D217Facts", text)
    replay([*modules, "D217Facts"])
    d214apply._audit(compile_module, "D217Facts", ["D220."+key for key in names(plan["kind"])])


def verify(task, plan, evidence):
    from . import d217lean
    with weighted_kernel._workspace() as (_, compile_module, replay):
        d217lean.prepare(task, None, None, compile_module, replay, credit=False)
        compile_support(task, plan, evidence, compile_module, replay, fold_ready=False)
