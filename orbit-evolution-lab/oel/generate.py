"""Typed draws and edits. The generator sees syntax and feedback only."""

from collections import defaultdict
from copy import deepcopy
from hashlib import sha256
import json

from .language import BY_TYPE, MAX_COST, SPEC, describe
from .shapes import history, num, pairwise


def canonical(tree):
    return json.dumps(tree, separators=(",", ":"), sort_keys=True)


def identity(tree):
    return sha256(canonical(tree).encode()).hexdigest()


def normalize(node):
    # This representation is for comparison only. Keep and check the original.
    out = [normalize(x) if type(x) is list else x for x in node]
    if out[0] in {"add", "max", "mul", "eq", "eqb", "xor", "both"}:
        out[1:] = sorted(out[1:], key=canonical)
    return out


def subtree(tree, path):
    for i in path:
        tree = tree[i]
    return tree


def replace(tree, path, replacement):
    # Each occurrence has its own cost and edit location. deepcopy alone
    # preserves aliasing when a constructor reuses the same list twice.
    result = deepcopy(replacement)
    ancestors = []
    for i in path:
        ancestors.append((tree, i))
        tree = tree[i]
    for parent, index in reversed(ancestors):
        result = [deepcopy(child) if i != index else result
                  for i, child in enumerate(parent)]
    return result


def _expand(rng, sort, depth, available):
    rules = BY_TYPE[sort]
    if depth >= SPEC["generation"]["max_depth"] and rng.randrange(4) < 3:
        rules = [r for r in rules if not r[2]] or rules
    _, head, children, price = rng.choice(rules)
    available[0] -= price
    if available[0] < 0:
        raise OverflowError
    return [*head, *(_expand(rng, child, depth+1, available) for child in children)]


def expand(rng, sort, budget=MAX_COST):
    if not 1 <= budget <= MAX_COST:
        raise ValueError("invalid subtree cost allowance")
    # A mutation site always has at least its previous derivation in budget.
    for _ in range(64):
        try:
            return _expand(rng, sort, 0, [budget])
        except (RecursionError, OverflowError):
            continue
    return None


def fresh(rng):
    while True:
        branch = rng.randrange(8)
        delay, period = num(rng.randrange(3)), num(rng.randint(1, 3))
        if branch < 4:
            digit = expand(rng, "digit")
            if digit is None:
                continue
            stmt = ["return", ["num", ["map", digit]], delay, period]
        elif branch < 6:
            tree = expand(rng, "claim")
            if tree is None:
                continue
            return tree
        elif branch == 6:
            ops = ("add", "sub", "mul", "mod", "max")
            score = pairwise(rng.randrange(2), rng.choice(ops), rng.randrange(3), rng.choice(ops))
            stmt = ["split", score, delay, period, num(rng.randrange(3))]
        else:
            m = 1 << rng.randrange(5)
            weights = [rng.randint(1, 8) for _ in range(m)]
            first = [rng.randrange(5) for _ in range(m)] if m > 1 and rng.randrange(2) else []
            last = [rng.randrange(5) for _ in range(m)] if rng.randrange(2) else []
            stmt = ["bound", history(weights, first, last), delay, period, num(rng.randrange(2))]
        tree = ["main", stmt]
        try:
            describe(tree)
        except ValueError:
            continue
        return tree


def fragment(sort, node):
    return {"type": sort, "tree": node, "version": identity([SPEC["version"], sort, node])}


def parts(tree):
    for path, sort, _, _ in describe(tree)[1]:
        if path:
            yield fragment(sort, subtree(tree, path))


def proposal(tree, edit="fresh", parents=(), dependencies=(), path=()):
    cost, _ = describe(tree)
    return dict(tree=tree, normalized=normalize(tree), cost=cost, version=identity(tree),
                parents=list(parents), dependencies=list(dependencies), edit=edit, path=list(path))


def edit(rng, parent, donor=None, library=()):
    cost, steps = describe(parent)
    path, sort, *_ = rng.choice(steps)
    available = MAX_COST - cost + describe(subtree(parent, path), sort)[0]
    choices = []
    if donor is not None:
        for site, name, *_ in describe(donor)[1]:
            if name == sort:
                choices.append((subtree(donor, site), [identity(donor)], []))
        for item in library:
            if item["type"] == sort:
                choices.append((item["tree"], [], [item["version"]]))
    if choices:
        node, other, deps = rng.choice(choices)
        if describe(node, sort)[0] <= available:
            return proposal(replace(parent, path, node), "exchange", [identity(parent), *other], deps, path)
    node = expand(rng, sort, available)
    if node is None:
        return proposal(fresh(rng))
    return proposal(replace(parent, path, node), "mutate", [identity(parent)], path=path)


def directed(rng, library):
    """Sort replacements by cost without materializing every full program."""
    while True:
        pool = [fresh(rng) for _ in range(8)]
        donors = defaultdict(dict)
        for tree in pool:
            for item in parts(tree):
                donors[item["type"]][item["version"]] = (item, identity(tree))
        for item in library:
            donors[item["type"]][item["version"]] = (item, None)
        by_cost = defaultdict(list)
        for tree in pool:
            cost, steps = describe(tree)
            by_cost[cost].append((tree, None, None, None))
            for site, sort, *_ in steps[1:]:
                old = subtree(tree, site)
                rest = cost - describe(old, sort)[0]
                for item, source in donors[sort].values():
                    if old == item["tree"]:
                        continue
                    total = rest + describe(item["tree"], sort)[0]
                    if total <= MAX_COST:
                        by_cost[total].append((tree, site, item, source))
        for total in sorted(by_cost):
            for tree, site, item, source in by_cost[total]:
                if site is None:
                    yield proposal(tree)
                else:
                    parents = [identity(tree)] + ([source] if source else [])
                    yield proposal(replace(tree, site, item["tree"]), "compose", parents,
                                   [] if source else [item["version"]], site)


class Search:
    """A bounded parent population and a separate bank of typed subtrees."""

    def __init__(self, method, rng, library=()):
        if method not in {"Random", "Directed", "Reset", "Inherit"}:
            raise ValueError("unknown search")
        self.method, self.rng = method, rng
        self.population, self.observed, self.library = [], set(), []
        if method in {"Inherit", "Directed"}:
            if len(library) > SPEC["generation"]["library"]:
                raise ValueError("overfull library")
            for item in library:
                describe(item["tree"], item["type"])
                if item != fragment(item["type"], item["tree"]):
                    raise ValueError("stale fragment version")
                self.library.append(item)
        self.stream = directed(rng, self.library)

    def _parent(self):
        if self.rng.randrange(4) == 0:
            return self.rng.choice(self.population)[1]
        options = self.rng.sample(self.population, min(3, len(self.population)))
        return max(options, key=lambda p: p[0])[1]

    def draw(self):
        if self.method == "Directed":
            return next(self.stream)
        if self.method == "Random" or not self.population:
            return proposal(fresh(self.rng))
        choice = self.rng.randrange(4)
        if choice == 0:
            return proposal(fresh(self.rng))
        return edit(self.rng, self._parent(), self._parent() if choice == 1 else None, self.library)

    def feedback(self, item):
        if self.method == "Random":
            return
        signature = tuple(item["signature"])
        novelty = int(signature not in self.observed)
        self.observed.add(signature)
        quality = (int(item["verdict"] == "verified"), item["survived"], novelty, -item["cost"])
        if self.method != "Directed":
            self.population.append((quality, item["tree"]))
            self.population.sort(key=lambda x: x[0], reverse=True)
            del self.population[SPEC["generation"]["population"]:]
        # Do not merge by observations. Even a refuted parent contributes.
        choices = list(parts(item["tree"]))
        if choices:
            selected = self.rng.choice(choices)
            if selected not in self.library:
                self.library.append(selected)
                del self.library[:-SPEC["generation"]["library"]]
