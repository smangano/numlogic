"""Portable, unpriced stream definitions for D2.13.

A program denotes the joint state of its component machines after reading a
prefix. The final output wire is discarded. All six operations are public.
No oracle, code number, stride, coefficient or target proof enters a term.
"""
from itertools import product

from . import scanner

OPS = ("lag", "parity", "seen", "invert", "skip", "scan")
DEPTH = 3
STATES = 8


def _language():
    for depth in range(DEPTH + 1):
        for ops in product(OPS, repeat=depth):
            name = "bit"
            for op in ops:
                name = f"{op}({name})"
            yield name, ops


TERMS = dict(_language())


def _step(table, ops, memory, b):
    state = list(memory)
    for i, op in enumerate(ops):
        old = memory[i]
        if op == "lag":
            state[i], b = b, old
        elif op == "parity":
            state[i] = b = old ^ b
        elif op == "seen":
            state[i] = b = old | b
        elif op == "invert":
            b ^= 1
        elif op == "skip":
            if not old:
                state[i] = 1
                break  # No digit this time. All downstream states wait.
        elif op == "scan":
            state[i], b = table[2*old + b]
        else:
            raise ValueError("unknown stream operation")
    return tuple(state)


def compile_term(rows, name):
    """Return canonical reachable transitions, or None for a large instance."""
    table = scanner.table(rows)
    if type(name) is not str or name not in TERMS:
        raise ValueError("expected a D2.13 expression without prices or timing")
    ops = TERMS[name]
    todo = [(0,) * len(ops)]
    ids = {todo[0]: 0}
    shape = []
    for memory in todo:
        for b in (0, 1):
            dest = _step(table, ops, memory, b)
            if dest not in ids:
                if len(todo) >= STATES:
                    return None
                ids[dest] = len(todo)
                todo.append(dest)
            shape.append(ids[dest])
    return tuple(shape)


def catalog(rows):
    """First shortest syntax for each *entire* rooted transition table."""
    names = {}
    for name in TERMS:
        shape = compile_term(rows, name)
        if shape is not None:
            names.setdefault(shape, name)
    return names
