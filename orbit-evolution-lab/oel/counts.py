"""Cost-indexed counts and a separate lazy enumerator for typed syntax."""

from collections import Counter
from copy import deepcopy


def _grammar(rules, limit):
    if type(limit) is not int or limit < 0:
        raise ValueError("expected a nonnegative cost limit")
    grammar = {}
    seen = set()
    for result, head, children, price in rules:
        if type(price) is not int or price < 1:
            raise ValueError("each production must have a positive integer cost")
        if (not isinstance(head, (tuple, list)) or not head or
                not isinstance(children, (tuple, list)) or
                any(type(t) is not str or not t for t in (result, *children))):
            raise ValueError("invalid head or types")
        key = result, tuple(head), len(children)
        if key in seen:
            raise ValueError("ambiguous production head for this result type")
        seen.add(key)
        grammar.setdefault(result, []).append((tuple(head), tuple(children), price))
        for child in children:
            grammar.setdefault(child, [])
    return grammar


def counts(rules, through):
    """Return exact counts by result type, indexed by cost 0 through 'through'.

    Each rule is (result, head, child_types, local_cost). Distinct productions
    must give unambiguous syntax. The empty child list has one expansion at
    cost zero. An individual expression always has positive cost.
    """
    grammar = _grammar(rules, through)
    totals = {t: [0] * (through + 1) for t in grammar}
    series = {(t,): row for t, row in totals.items()}
    series[()] = [1] + [0] * through
    products, additions = [], []
    for typ, cases in grammar.items():
        # Products commute for counting only. A repeated child type still
        # contributes an independent choice in each ordered position.
        terms = Counter((tuple(sorted(children)), price) for _, children, price in cases)
        for (children, price), multiplicity in terms.items():
            for i in range(len(children) - 2, -1, -1):
                group = children[i:]
                if group not in series:
                    series[group] = [0] * (through + 1)
                    products.append((series[group], totals[group[0]], series[group[1:]]))
            additions.append((totals[typ], series[children], price, multiplicity))

    for n in range(1, through + 1):
        # All right-hand sides refer to strictly lower costs.
        for row, inputs, price, mult in additions:
            if price <= n:
                row[n] += mult * inputs[n - price]
        for row, left, right in products:
            row[n] = sum(left[i] * right[n-i] for i in range(1, n))
    return totals


def enumerate_small(rules, typ, cost):
    """Yield fresh trees at exactly 'cost' in grammar order, without counts."""
    grammar = _grammar(rules, cost)

    def terms(result, budget):
        for head, children, price in grammar[result]:
            if price + len(children) <= budget:
                for args in arguments(children, budget - price):
                    yield [*head, *args]

    def arguments(children, budget):
        if not children:
            if budget == 0:
                yield []
        elif len(children) == 1:
            for last in terms(children[0], budget):
                yield [last]
        else:
            for i in range(1, budget - len(children) + 2):
                for first in terms(children[0], i):
                    for rest in arguments(children[1:], budget - i):
                        yield [first, *rest]

    if typ not in grammar:
        raise ValueError("unknown result type")
    for tree in terms(typ, cost):
        # Some argument prefixes are reused by the generator. Returning a
        # copy lets the caller edit an earlier program during enumeration.
        yield deepcopy(tree)
