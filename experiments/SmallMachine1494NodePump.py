"""Small complete DFA obstruction for classes of 1494 record nodes.

Run with python3 -B experiments/SmallMachine1494NodePump.py.

Any nonempty child-closed class recognized by a q-state complete DFA
contains a word at every length >= q-2. Indeed the language is prefix-free,
so a shortest accepting path leaves a separate dead state and has at most
q-2 edges. A child adds exactly one letter.

If q <= n+1, the n proper prefixes of a length-n member cannot have distinct
states. None is accepting or dead. Repeating the loop yields a b^k c in
the class for every k >= 0, with b and c nonempty. For large k, both final
heights at k and k+1 exceed 2*(len(b)+len(c)). The two suffixes c and bc
after the common prefix a b^k therefore stay positive (a scan gains at
most two bits). Width changes by -1 modulo three per scan on positive
inputs, while the two final heights differ by len(b). Hence 3 divides len(b).

This computation concerns languages of complete nodes. It places no bound
on a DFA used as an extra filter after a separate Node test.
"""
from SmallMachine1494RecordTree import normalized, reachable

DEPTH = 23
POWERS = (0, 2, 3)


def exact_levels(depth=DEPTH):
    # Prefix projection is exact. Feeding any input word through a stack
    # gives the same first k states as feeding it through just k scanners.
    levels = {depth: reachable(depth)}
    for k in range(depth, 0, -1):
        levels[k-1] = {w[:-1] for w in levels[k]}
    return levels


def possible_factors(word, levels):
    # A contiguous part of a reachable stack is reachable from As, fed
    # the bits emitted by the preceding scanners. Checking the longest
    # available windows also checks every shorter factor by containment.
    # Beyond DEPTH this is only a necessary condition.
    n = min(len(word), DEPTH)
    return all(word[i:i+n] in levels[n] for i in range(len(word)-n+1))


def count(splits):
    return len({a+b+c for a, b, c in splits}), len(splits)


def check(n, levels):
    nodes = [w for w in levels[n] if normalized(w)]
    splits = {(w[:i], w[i:j], w[j:]) for w in nodes
              for j in range(1, n) for i in range(j)}
    print(f'\nDepth {n}, {len(levels[n])} reachable')
    print('  (distinct nodes, decompositions)')
    print('  all:', count(splits))
    splits = {p for p in splits if len(p[1]) % 3 == 0}
    print('  period divisible by three:', count(splits))
    # Keep the two tests separate, so the first needs no additional
    # reachability information about the pumped words.
    possible = splits
    result = []
    for k in POWERS:
        splits = {(a, b, c) for a, b, c in splits if normalized(a+b*k+c)}
        possible = {(a, b, c) for a, b, c in possible & splits
                    if possible_factors(a+b*k+c, levels)}
        row = count(splits), count(possible)
        print(f'  through power {k}, heights {row[0]}, with factors {row[1]}')
        result.append(row)
    if splits:
        raise ValueError('a loop survived all height checks')
    return result


if __name__ == '__main__':
    levels = exact_levels()
    if check(20, levels) != [
            ((94, 218), (61, 101)), ((2, 2), (1, 1)), ((0, 0), (0, 0))]:
        raise ValueError('unexpected depth-20 counts')
    if check(23, levels) != [
            ((254, 906), (176, 417)), ((8, 22), (5, 11)), ((0, 0), (0, 0))]:
        raise ValueError('unexpected depth-23 counts')
    print(f'\nA complete DFA recognizing such a class needs at least {DEPTH+2} states.')
