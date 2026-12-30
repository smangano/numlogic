"""D2.6 finite witnesses against *every* conjunction in the D2.4 search grammar.

For a fixed helper, each atom of an inductive proof must hold after every
word of length at most four. If all such atoms admit one point with a
goal-breaking continuation, even their conjunction cannot be inductive.
The point need not be reachable. Visible proofs are included for any helper.
"""
from itertools import product

from . import d24lang as lang, d24search as grammar, d25bmin, d25c


def obstruction(task):
    """Pick the first common bad point per helper. None means inconclusive."""
    words = {(s, l, r): w for s, l, r, w in d25bmin.bad_states(task)}
    if not words or any(l > r for _, l, r, _ in d25bmin._prefixes(task, lang.ZERO)):
        return None
    bad = sum(7 << (3*d25bmin._INDEX[p]) for p in words)
    cert = []
    for aux in grammar.AUX:
        common = bad
        for mask in d25bmin._masks(d25bmin._prefixes(task, aux), bad):
            common &= mask
            if not common:
                return None
        p = d25bmin._POINTS[(common & -common).bit_length()-1]
        cert.append(dict(aux=list(aux), point=list(p), word=words[p[:3]][:]))
    return cert


def verify(task, cert):
    """Replay the implication for all 1,650 raw atoms without mask reductions."""
    lang.validate_task(task)
    if type(cert) is not list or len(cert) != len(grammar.AUX):
        raise ValueError("expected one obstruction per helper")
    for aux, row in zip(grammar.AUX, cert):
        if (type(row) is not dict or set(row) != {"aux", "point", "word"}
                or not lang._ints(row["aux"], 3, 1) or tuple(row["aux"]) != aux
                or not lang._ints(row["point"], 4, 6)):
            raise ValueError("malformed helper or witness point")
        p, word = row["point"], row["word"]
        s, l, r, h = p
        lang.validate_word(word)
        if (s not in (0, 1) or not -4 <= l <= r <= 6 or abs(h) > 1
                or len(word) not in (1, 2)):
            raise ValueError("expected a grid point and one or two bits")
        q = p
        for bit in word:
            q = lang.advance(task, aux, q, bit)
        if q[1] <= q[2]:
            raise ValueError("continuation does not violate the goal")

        points = [lang.trace(task, list(w), aux)[-1] for n in range(5)
                  for w in product((0, 1), repeat=n)]
        if any(l > r for _, l, r, _ in points):
            raise ValueError("goal fails on a required prefix")
        for atom in d25c.atoms(True):
            if not d25c._atom(atom, p) and all(d25c._atom(atom, x) for x in points):
                raise ValueError("base atom separates witness from required prefixes")
