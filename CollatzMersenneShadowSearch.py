"""Find exact mergers after the forced halvings in an odd Mersenne shell."""

from fractions import Fraction
from sys import argv

from CollatzParityWords import forcing_word


def scaled_step(numerator, denominator):
    if numerator % 2:
        return (3 * numerator + denominator) // 2
    return numerator // 2


def reference_state(gap, depth):
    """Trace 3**(-gap-1)-1 with its odd denominator held fixed."""
    denominator = 3 ** (gap + 1)
    numerator = 1 - denominator
    odds = 0
    for _ in range(depth):
        odds += numerator % 2
        numerator = scaled_step(numerator, denominator)
    return numerator, denominator, odds


def affine_trace(value, offset, odds, denominator, steps):
    """Yield the exponent and offset of each affine iterate in Q."""
    for step in range(steps):
        if value % 2:
            value = (3 * value + 1) // 2
            offset = 3 * offset + (denominator << step)
            odds += 1
        else:
            value //= 2
        yield odds, offset


def normalized_mergers(valuation, steps):
    """Map odd Q residues to their earliest (extra steps, even gap) merger.

    Here valuation is v2(r+1) and Q=(3**(r+1)-1)/2**(valuation+2).
    At depth valuation+2 after each peak, the larger orbit is at Q and
    the smaller is at (3**odds*Q+numerator)/denominator. The reference
    supplies the numerator and the odd count because it agrees with
    the smaller peak modulo that initial power of two.
    """
    if valuation < 1 or steps < 1:
        raise ValueError("The valuation and the extra step budget must be positive")

    depth = valuation + 2
    modulus = 1 << steps
    larger = {
        q: list(affine_trace(q, 0, 0, 1, steps))
        for q in range(1, modulus, 2)
    }
    mergers = {}
    # Any matching word must make up the gap with additional odd steps.
    # Keep the smaller exponent positive even at the first shell member.
    max_gap = min(depth + steps, (1 << valuation) - 2)
    for gap in range(2, max_gap + 1, 2):
        numerator, denominator, odds = reference_state(gap, depth)
        excess = odds - gap - 1
        if abs(excess) > steps:
            continue
        inverse = pow(denominator, -1, modulus)
        slope_numerator = 3 ** odds
        for q, upper_trace in larger.items():
            lower_residue = ((slope_numerator * q + numerator) * inverse) % modulus
            lower_trace = affine_trace(lower_residue, numerator, excess, denominator, steps)
            for extra, (upper, lower) in enumerate(zip(upper_trace, lower_trace), 1):
                upper_odds, upper_offset = upper
                lower_odds, lower_offset = lower
                if upper_odds == lower_odds and denominator * upper_offset == lower_offset:
                    certificate = (extra, gap)
                    if q not in mergers or certificate < mergers[q]:
                        mergers[q] = certificate
                    break
    return mergers


def minus_one_outcomes(valuation, extra_evens, max_steps):
    """Trace each relevant gap until its budget fails or it reaches -1.

    At Q=-1 the upper reference has exactly depth-1 even steps and then
    remains odd forever. Allowing extra_evens more even steps in the
    upper orbit raises the largest possible gap to depth-1+extra_evens.
    """
    depth = valuation + 2
    upper_evens = depth - 1
    outcomes = {}
    for gap in range(1, upper_evens + extra_evens + 1):
        denominator = 3 ** (gap + 1)
        numerator = 1 - (1 << depth) - denominator
        evens = 0
        for step in range(max_steps + 1):
            deficit = gap + evens - upper_evens
            if deficit > extra_evens or numerator == -denominator:
                outcomes[gap] = (step, deficit)
                break
            evens += 1 - numerator % 2
            numerator = scaled_step(numerator, denominator)
    return outcomes


def exponent_for_quotient(valuation, residue, bits):
    """Lift the odd coefficient in r+1=2**valuation*b one bit at a time."""
    depth = valuation + 2
    coefficient = 1
    for width in range(2, bits + 1):
        modulus = 1 << (depth + width)
        power = pow(3, coefficient << valuation, modulus)
        quotient = (power - 1) >> depth
        if (quotient - residue) % (1 << width):
            coefficient += 1 << (width - 1)
    return (coefficient << valuation) - 1, 1 << (valuation + bits)


def check_minus_one_guards(valuation, extra_steps):
    """Cross-check the rational guard search with actual modular crests."""
    depth = valuation + 2
    guards = {
        gap: step
        for gap, (step, deficit) in minus_one_outcomes(valuation, 0, depth + extra_steps).items()
        if deficit > 0
    }
    if len(guards) != depth - 1:
        raise ValueError("The given budget does not certify every candidate gap")
    probe = max(depth + 1, max(guards.values()))
    modulus = 1 << probe
    exponent, period = exponent_for_quotient(valuation, -1, probe - depth)
    assert pow(3, period, modulus) == 1
    upper = pow(3, exponent, modulus) - 1
    upper_odds, _ = list(affine_trace(upper, 0, 0, 1, probe))[-1]
    assert probe - upper_odds == depth - 1
    for gap in guards:
        lower = pow(3, exponent - gap, modulus) - 1
        lower_odds, _ = list(affine_trace(lower, 0, 0, 1, probe))[-1]
        assert gap + (probe - lower_odds) > depth - 1
    return probe, len(guards)


def audit_secondary(valuation, steps, max_probe):
    """Count all affine mergers once L is beyond the reference traces.

    At H+L, where H=valuation+2 and L=v2(Q+1), the upper state is A-1
    with A=3**L*P. A surviving lower reference has already reached -1.
    Its state at H+L is then A/3**deficit-1, where the deficit follows
    from the two odd counts. We test all residues of A and all such pairs.
    """
    if valuation < 1 or steps < 1:
        raise ValueError("The valuation and the suffix budget must be positive")
    depth = valuation + 2
    outcomes = minus_one_outcomes(valuation, steps, max_probe)
    if len(outcomes) != depth - 1 + steps:
        raise ValueError("The probe budget does not classify every candidate gap")
    minimum_l = max(1, max(step for step, _ in outcomes.values()) - depth)
    retained = {
        gap: deficit for gap, (_, deficit) in outcomes.items() if deficit <= steps
    }
    modulus = 1 << steps
    inverses = {d: pow(3, -d, modulus) for d in set(retained.values())}
    mergers = []
    balance_only = 0
    for a in range(1, modulus, 2):
        upper = list(affine_trace(a - 1, -1, 0, 1, steps))
        balanced = merged = False
        for deficit, inverse in inverses.items():
            b = a * inverse % modulus
            lower = affine_trace(b - 1, -1, -deficit, 1, steps)
            for (upper_odds, upper_offset), (lower_odds, lower_offset) in zip(upper, lower):
                if upper_odds == lower_odds:
                    balanced = True
                    if upper_offset == lower_offset:
                        merged = True
                        break
            if merged:
                break
        if merged:
            mergers.append(a)
        elif balanced:
            balance_only += 1
    return minimum_l, retained, mergers, balance_only


def nested_merger(valuation, odd_run, halving_run, prefix=1, bits=1):
    """Find a merger in an exact N,L,J shell, preserving a prefix of W."""
    comparisons = {54: (16, 4, 11), 92: (46, 14, 38)}
    if valuation not in comparisons:
        raise ValueError("Only shells N=54 and N=92 have calibrated comparisons")
    gap, deficit, minimum_l = comparisons[valuation]
    if (odd_run < minimum_l or halving_run < 1 or bits < 1 or
            not 0 < prefix < (1 << bits) or prefix % 2 == 0):
        raise ValueError("Expected a valid L,J and an odd dyadic prefix for W")

    # After the odd run the pair is A-1,A/3**deficit-1. The larger
    # trajectory then halves J times to W=(A-1)/2**J. Trace the smaller
    # reference at A=1 first, then lift by 2**J * W / 3**deficit.
    numerator, denominator, odds = reference_state(deficit - 1, halving_run)
    if odds >= deficit:
        assert numerator % denominator == 0
        word = forcing_word(odds - deficit, numerator // denominator, prefix, bits)
        w_residue = word.residue
    else:
        # Here the smaller coefficient belongs to the original smaller
        # Mersenne trajectory, so use that trajectory as the base.
        assert numerator % (3**odds) == 0
        offset = -(numerator // (3**odds))
        scale = 3 ** (deficit - odds)
        base_prefix = (prefix-offset) * pow(scale, -1, 1 << bits) % (1 << bits)
        word = forcing_word(deficit - odds, offset, base_prefix, bits)
        w_residue = (scale * word.residue + offset) % word.modulus

    a = 1 + (w_residue << halving_run)
    p_modulus = 1 << (halving_run + word.steps)
    p = a * pow(3, -odd_run, p_modulus) % p_modulus
    q = (p << odd_run) - 1
    q_bits = odd_run + halving_run + word.steps
    exponent, period = exponent_for_quotient(valuation, q, q_bits)
    depth = valuation + 2 + q_bits
    modulus = 1 << depth
    assert ((pow(3, exponent + 1, modulus)-1) >> (valuation+2)) == q
    assert pow(3, period, modulus) == 1
    base = pow(3, exponent - gap, modulus)
    upper = list(affine_trace(3**gap * base - 1, -1, gap, 1, depth))[-1]
    lower = list(affine_trace(base - 1, -1, 0, 1, depth))[-1]
    assert upper == lower
    return word, w_residue, exponent, period, depth, gap


def expanding_return_progression(repeats):
    """Use exactly this many eleven-step expanding returns, then the exit."""
    if repeats < 0:
        raise ValueError("The number of returns must be nonnegative")
    bits = 11 * repeats + 5
    modulus = 1 << bits
    # At the exit b = 23 mod 32, so 139*b+1931 = 8 mod 32.
    value = (1 << (bits - 2)) * pow(2187, -repeats, modulus)
    prefix = (value - 1931) * pow(139, -1, modulus) % modulus
    word, _, r, period, depth, gap = nested_merger(54, 11, 15, prefix, bits)
    assert word.steps == bits and depth == 87 + 11 * repeats and gap == 16
    return r, period, depth


def mixed_expanding_progression(blocks):
    """Prescribe eleven- and twelve-step returns before the same exit."""
    maps = {11: (2187, 1931), 12: (6561, 6049)}
    prefix = 23
    bits = 5
    for block in reversed(blocks):
        if block not in maps:
            raise ValueError("Expanding block lengths must be 11 or 12")
        scale, offset = maps[block]
        bits += block
        modulus = 1 << bits
        prefix = ((prefix << block) - offset) * pow(scale, -1, modulus) % modulus
    word, _, exponent, period, depth, gap = nested_merger(54, 11, 15, prefix, bits)
    assert word.steps == bits and depth == 82 + bits and gap == 16
    return exponent, period, depth


def rational_step(value):
    return (3 * value + 1) / 2 if value.numerator % 2 else value / 2


def audit_expanding_reference():
    """Exclude every smaller gap at the repeated-block reference.

    For large gaps the lower reference starts in (-10/9,-1) and its
    first step is even. From then on it stays above -1. The comparison
    for the finitely many smaller gaps ends at a nonnegative value or
    at a repeated pair of lower state and upper phase.
    """
    depth, cycle = 82, 22
    w = Fraction(-1931, 139)
    z = 1 + 2**56 * (Fraction(2**11, 3**11) * (1 + 2**15*w) - 1)
    upper = [z / 3 - 1]
    for _ in range(depth + cycle):
        upper.append(rational_step(upper[-1]))
    assert upper[depth] == w == upper[-1]
    assert max(upper) < Fraction(-10, 9)
    assert z < 0 and z.numerator % 2 == 1
    first_large_gap = 1
    while -9*z >= 3**(first_large_gap + 1):
        first_large_gap += 1

    nonnegative = separate_cycle = last_step = 0
    for gap in range(1, first_large_gap):
        lower = z / 3**(gap + 1) - 1
        seen = set()
        for step in range(348):
            phase = step if step < depth else depth+(step-depth) % cycle
            assert lower != upper[phase], (gap, step)
            if lower >= 0:
                nonnegative += 1
                break
            state = phase, lower
            if state in seen:
                separate_cycle += 1
                break
            seen.add(state)
            lower = rational_step(lower)
        else:
            raise ValueError(f"Reference audit did not close gap {gap}")
        last_step = max(last_step, step)
    return first_large_gap, nonnegative, separate_cycle, last_step


if __name__ == "__main__":
    if len(argv) == 4 and argv[1] == "--anchor":
        n, budget = map(int, argv[2:])
        probe, gaps = check_minus_one_guards(n, budget)
        print(f"N={n}, Q=-1 anchor, counted {gaps} gaps through post-peak step {probe}")
    elif len(argv) == 5 and argv[1] == "--secondary":
        n, budget, probe = map(int, argv[2:])
        l, gaps, mergers, balanced = audit_secondary(n, budget, probe)
        total = 1 << (budget - 1)
        print(f"N={n}, L≥{l}, retained gaps and deficits: {gaps}")
        print(f"{len(mergers)} merged, {balanced} balanced only, "
              f"{total - len(mergers) - balanced} never balanced")
        print(f"A residues modulo {1 << budget}: {mergers}")
    elif len(argv) in (5, 7) and argv[1] == "--nested":
        word, w, r, period, depth, gap = nested_merger(*map(int, argv[2:]))
        print(f"W = {w} mod 2^{word.steps}; suffix words {word.left}, {word.right}")
        print(f"r = {r} mod {period}; gap={gap}, steps after each peak={depth}")
    elif len(argv) == 3 and argv[1] == "--expanding-return":
        r, period, depth = expanding_return_progression(int(argv[2]))
        print(f"r = {r} mod {period}; gap=16, steps after each peak={depth}")
    elif len(argv) >= 3 and argv[1] == "--mixed-expanding":
        r, period, depth = mixed_expanding_progression(list(map(int, argv[2:])))
        print(f"r = {r} mod {period}; gap=16, steps after each peak={depth}")
    elif argv[1:] == ["--expanding-shadow"]:
        cutoff, positive, cycle, steps = audit_expanding_reference()
        print(f"Gaps at least {cutoff} are excluded by sign and size.")
        print(f"Of the smaller gaps, {positive} turn nonnegative and {cycle} "
              f"repeat without meeting. Last check at step {steps}.")
    elif len(argv) == 3:
        n, budget = map(int, argv[1:])
        result = normalized_mergers(n, budget)
        print(f"N={n}, extra steps={budget}, covered {len(result)} of {1 << (budget - 1)}")
        certificates = sorted({
            (extra, gap, residue % (1 << extra)) for residue, (extra, gap) in result.items()
        })
        for extra, gap, residue in certificates:
            print(f"Q={residue} mod {1 << extra}, gap={gap}, steps after each peak={n+2+extra}")
    else:
        raise SystemExit(
            f"Usage: {argv[0]} [--anchor] VALUATION EXTRA_STEPS\n"
            f"       {argv[0]} --secondary VALUATION EXTRA_STEPS MAX_PROBE\n"
            f"       {argv[0]} --nested VALUATION L J [W_PREFIX W_BITS]\n"
            f"       {argv[0]} --expanding-return REPEATS\n"
            f"       {argv[0]} --mixed-expanding BLOCK_LENGTH ...\n"
            f"       {argv[0]} --expanding-shadow"
        )
