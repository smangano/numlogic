"""Fixed refinement experiment. See notes/fast-15-refinement.md.

Use Python with the z3-solver package. Only the selected machines have the
flush behavior and nonnegative edge costs used in the independent checker.
"""

from heapq import heappush, heappop
import signal
import time

import z3

from SmallMachineRefinementAudit import REVIEW, WITNESSES, require, scan, verify

TARGET = 10134
CONTROL = 40590
FLUSH = ((), (1, 1), (1,))
BITS = (0, 1)


def wire(code, q, a):
    return divmod(code // 6**(2*q+a) % 6, 2)


def check_conventions(code, prices):
    # A final 1 either emits a high 1 or has nonempty flush ending in
    # 1. A one-letter input loses that emission, but has nonempty flush.
    require(code in (CONTROL, TARGET), code)
    require(wire(code, 0, 0) == (0, 0) and FLUSH[wire(code, 0, 1)[0]], code)
    for q, tail in enumerate(FLUSH):
        s = q
        for bit in tail:
            s, out = wire(code, s, 0)
            require(out == bit, (code, q))
        require(s == 0 and (not tail or tail[-1]), (code, q))
        s, out = wire(code, q, 1)
        require(out or FLUSH[s], (code, q))
        for a in BITS:
            require(prices[a] >= prices[wire(code, q, a)[1]], (code, q, a))


def check(code, prices, update, charge):
    """Return (bad input or None, number of settled product vertices).

    A path carries letter cost of input minus that of the output so far.
    All internal costs are nonnegative. At a fixed vertex the cheapest
    prefix dominates every extension, so settle that vertex only once.
    Test stopping on each incoming 1 *before* merging prefixes.
    """
    check_conventions(code, prices)
    queue = []
    done = set()

    def read(state, a):
        q, b = state
        return wire(code, q, a)[0], update[q, b, a]

    def extend(i, j, credit, x, length, drop):
        for a in BITS:
            out = wire(code, i[0], a)[1]
            u = read(i, a)
            v = j if drop else read(j, out)
            cost = credit + prices[a] - (0 if drop else prices[out])
            prefix = x + (a << length)
            if a:
                end = v
                balance = cost + charge[u]
                for t in FLUSH[u[0]]:
                    end = read(end, t)
                    balance -= prices[t]
                if balance < charge[end]:
                    return prefix
            heappush(queue, (cost, length+1, prefix, u, v))

    bad = extend((0, 0), (0, 0), 0, 0, 0, True)
    while queue and bad is None:
        credit, length, x, i, j = heappop(queue)
        if (i, j) not in done:
            done.add((i, j))
            bad = extend(i, j, credit, x, length, False)
    return bad, len(done)


def score(code, x, prices, update, charge):
    q = b = cost = 0
    for a in map(int, reversed(format(x, 'b'))):
        cost += prices[a]
        b = update[q, b, a]
        q = wire(code, q, a)[0]
    return cost + charge[q, b]


def control():
    # Replay the known one-bit update, relabelled to start at 0.
    update = {(q, b, a): int(b or (q != 0 and a == 0))
              for q in range(3) for b in BITS for a in BITS}
    prices = (7, 1)
    charge = {(q, b): int(q == 1) + 3*(1-b) for q in range(3) for b in BITS}
    require(scan(CONTROL, 19) == (1, 57) and scan(CONTROL, 57)[0] == 1, 19)
    result = check(CONTROL, prices, update, charge)
    require(result[0] is None and result[1] > 0, result)
    print("40590 known control verified, reachable pairs", result[1])
    broken = {(q, b): int(q == 1) for q, b in charge}
    x, _ = check(CONTROL, prices, update, broken)
    require(x is not None, "negative control passed")
    y = scan(CONTROL, x)[1]
    require(score(CONTROL, x, prices, update, broken) <
            score(CONTROL, y, prices, update, broken), (x, y))
    print("40590 without the bit fails on", x, "->", y)


# A state is 4*q+b. The first two arguments of each transition
# determine the scanner successor. Only the auxiliary update is free.
STATES = range(12)
LABELS = range(4)


def options(i, a):
    q = wire(TARGET, i//4, a)[0]
    return range(4*q, 4*q+4)


class Fit:
    def __init__(self):
        self.solver = z3.SolverFor("QF_BV")
        self.choice = {}
        self.r = [z3.BitVec(f"r{i}", 5) for i in STATES]
        for i in STATES:
            # Signed 5-bit comparisons include the full range -1..12.
            self.solver.add(self.r[i] >= 0, self.r[i] <= 11)
            if i in (5, 6, 7):
                self.solver.add(self.r[i-1] < self.r[i])
            if i in (9, 10, 11):
                self.solver.add(self.r[i-1] <= self.r[i])
            for a in BITS:
                row = [z3.Bool(f"d{i}_{a}_{k}") for k in options(i, a)]
                self.solver.add(z3.PbEq([(d, 1) for d in row], 1))
                for k, d in zip(options(i, a), row):
                    self.choice[i, a, k] = d
        self.words = {(): (0, z3.BitVecVal(0, 2))}
        self.examples = set()

    def word(self, x):
        bits = tuple(map(int, reversed(format(x, 'b'))))
        for n, a in enumerate(bits):
            if bits[:n+1] in self.words:
                continue
            q, b = self.words[bits[:n]]
            c = z3.BitVec(f"b{len(self.words)}", 2)
            for h in LABELS:
                i = 4*q+h
                for k in options(i, a):
                    self.solver.add(z3.Implies(z3.And(b == h, self.choice[i, a, k]),
                                               c == k % 4))
            self.words[bits[:n+1]] = wire(TARGET, q, a)[0], c
        q, b = self.words[bits]
        return [4*q+h for h in LABELS], b

    def example(self, x):
        if x in self.examples:
            return
        self.examples.add(x)
        require(len(self.examples) <= 32, "example cap")
        q, y = scan(TARGET, x)
        ins, b = self.word(x)
        outs, c = self.word(y)
        require(q == ins[0]//4, x)
        for i in ins:
            for j in outs:
                self.solver.add(z3.Implies(z3.And(b == i % 4, c == j % 4),
                    self.r[i] >= self.r[j] + (y.bit_length()-x.bit_length())))

    def traces(self):
        # Inherit the original zero-bit failure and the four-charge
        # witnesses. Include each intervening one-tick obligation.
        for seed, q, times in WITNESSES[TARGET] + REVIEW[TARGET]:
            x = seed
            for t in range(times[-1]+1):
                if len(times) == 4 and t in times:
                    require(q == scan(TARGET, x)[0] == 1, x)
                    self.solver.add(self.word(x)[1] == 3-times.index(t))
                if t < times[-1]:
                    self.example(x)
                    x = scan(TARGET, x)[1]

    def closure(self):
        """Generalize a failed fit to closure under both possible next bits."""
        s, d = self.solver, self.choice

        def predicate(name):
            return {(i, j): z3.Bool(f"{name}{i}_{j}") for i in STATES for j in STATES}

        reach = predicate("reachable")
        stop = predicate("last1")
        for a in BITS:
            for k in options(0, a):
                # First scanner emission discarded. Output scan still initial.
                s.add(z3.Implies(d[0, a, k], reach[k, 0]))
                if a:
                    s.add(z3.Implies(d[0, a, k], stop[k, 0]))
        for (i, j), here in reach.items():
            for a in BITS:
                out = wire(TARGET, i//4, a)[1]
                for k in options(i, a):
                    for h in options(j, out):
                        step = z3.And(here, d[i, a, k], d[j, out, h])
                        s.add(z3.Implies(step, reach[k, h]))
                        if a:
                            s.add(z3.Implies(step, stop[k, h]))

        # Propagate terminal obligations through the output flush only.
        for q, tail in enumerate(FLUSH):
            cur = stop
            for n, a in enumerate(tail):
                nxt = predicate(f"flush{q}_{n}_")
                for i in range(4*q, 4*q+4):
                    for j in STATES:
                        for h in options(j, a):
                            s.add(z3.Implies(z3.And(cur[i, j], d[j, a, h]), nxt[i, h]))
                cur = nxt
            for i in range(4*q, 4*q+4):
                for j in STATES:
                    s.add(z3.Implies(cur[i, j], self.r[i] >= self.r[j] + (len(tail)-1)))

    def candidate(self):
        model = self.solver.model()
        update, charge = {}, {}
        for i in STATES:
            q, b = divmod(i, 4)
            charge[q, b] = model.eval(self.r[i]).as_long()
            for a in BITS:
                k, = [k for k in options(i, a) if z3.is_true(model.eval(self.choice[i, a, k]))]
                update[q, b, a] = k % 4
        return update, charge


def experiment():
    prices = (1, 1)
    check_conventions(TARGET, prices)
    for bit, witness in zip("01", REVIEW[TARGET]):
        require(verify(TARGET, bit, witness, 65535, 96) == 4, witness)
    fit = Fit()
    fit.traces()
    for phase in ("traces", "closure"):
        if phase == "closure":
            fit.closure()
        result = fit.solver.check()
        print(phase, len(fit.examples), "distinct input examples,", result, flush=True)
        if result == z3.unsat:
            return "excluded by " + phase
        if result != z3.sat:
            return "inconclusive"
        update, charge = fit.candidate()

        def value(x):
            return score(TARGET, x, prices, update, charge)

        for x in fit.examples:
            require(value(x) >= value(scan(TARGET, x)[1]), x)
        x, pairs = check(TARGET, prices, update, charge)
        if x is None:
            print("reachable pairs", pairs, "update", update, "charge", charge)
            return "verified"
        y = scan(TARGET, x)[1]
        require(value(x) < value(y) and x not in fit.examples, (x, y))
        print("failed comparison", x, "->", y, flush=True)
        require(phase == "traces", "symbolic and concrete checks disagree")
        if len(fit.examples) == 32:
            return "inconclusive"
        fit.example(x)


def main():
    control()
    # Reserve 10 seconds of the 60 for the prior replay and startup.
    # ITIMER_PROF includes CPU inside Z3. Default disposition stops this
    # process at the cap, even if native code has not returned to Python.
    start = time.process_time()
    print("10134 Z3", z3.get_version_string(), "CPU cap 50s, expiration = inconclusive",
          flush=True)
    signal.signal(signal.SIGPROF, signal.SIG_DFL)
    signal.setitimer(signal.ITIMER_PROF, 50)
    result = experiment()
    signal.setitimer(signal.ITIMER_PROF, 0)
    print("10134", result, "CPU seconds", round(time.process_time()-start, 3))


if __name__ == "__main__":
    main()
