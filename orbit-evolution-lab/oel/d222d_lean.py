"""Rebuild Lean examples from the public certificates, outside the search."""
from . import d214apply, d222d, weighted_kernel

CORE = ('SmallMachineSlow', 'SmallMachineBound', 'SmallMachinePump', 'SmallMachineGrowth')
SUPPORT = ('OELPrice', 'D222dWindow')
LAB = d222d.HERE.parents[2]


def _nat(x):
    if type(x) is not int or x < 0:
        raise ValueError('unexpected Lean numeral')
    return str(x)


def _rows(samples, links):
    def row(pair, block):
        x, t = pair
        groups = ['['+', '.join('('+_nat(k)+', '+_nat(a)+')' for k, a in mix)+']'
                  for mix in block]
        return f"({_nat(x)}, {_nat(t)}, [{', '.join(groups)}])"
    return '[\n    '+',\n    '.join(row(*p) for p in zip(samples, links, strict=True))+']'


def sources(report):
    for case in report['cases']:
        c = _nat(case['code'])
        name = 'D222dTable'+c
        body = ['-- Generated from the public report. Width, explicit count covers and singleton direct failures.',
                'import D222dWindow', 'open D222d SmallMachineSlow', 'namespace '+name,
                'set_option maxHeartbeats 0', 'set_option maxRecDepth 8192', '']
        # Check the capacity floor in the old width-only comparison independently.
        x, t = case['width']
        v = d222d.trace(d222d.scanner.table(case['rows']), [x, t])
        n = max(8, max(v[:-1]).bit_length())
        body.extend(['theorem widthExit :',
                     f'    (∀ j : Fin 8, run {c} {_nat(x)} j.val < 2^{n}) ∧',
                     f'    2^{n} ≤ run {c} {_nat(x)} {_nat(t)} := by decide +kernel', ''])
        targets = [name+'.widthExit']
        for j, r in enumerate(case['readers']):
            dest = '['+', '.join(map(_nat, r['next']))+']'
            if r['status'] == 'open':
                # A common singleton from the last direct control. It
                # compares the last and first prices, never the full window.
                ctl = next(k for k in r['controls'] if k['direct'] and k['m'] == 8)
                x, = map(_nat, ctl['xs'])
                body.extend([f'theorem noDirectEight{j} (pay fees : List Nat)',
                             '    (hp : ∀ k ∈ pay, 0 < k) :',
                             f'    ¬ Direct {c} 8 ⟨{dest}, pay, fees⟩ := by',
                             '  intro h',
                             f'  have link : Link {dest} {x} [(run {c} {x} 8, 1)] := by decide +kernel',
                             f'  have lt := Link.strict (r := ⟨{dest}, pay, fees⟩) link hp',
                             '  simp only [mass, total, Nat.one_mul, Nat.add_zero] at lt',
                             f'  exact Nat.not_lt_of_ge (h.2 {x}) lt', ''])
                targets.append(f'{name}.noDirectEight{j}')
                continue
            if r['status'] != 'cover':
                continue
            rows = _rows(r['samples'], r['links'])
            body.extend([f'theorem noWindow{j} {{m : Nat}} (pay fees : List Nat)',
                         '    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :',
                         f'    ¬ Window {c} m ⟨{dest}, pay, fees⟩ :=',
                         f'  impossible (show Witness {c} 8 {dest} {rows}',
                         '    from by decide +kernel) hp hm', ''])
            targets.append(f'{name}.noWindow{j}')
        body.extend(['end '+name, ''])
        yield name, '\n'.join(body), targets


def replay(report):
    count = 0
    with weighted_kernel._workspace() as (_, build, check):
        for name in CORE:
            build(name, weighted_kernel._core(name))
        for name in SUPPORT:
            build(name, (LAB / 'lean' / (name+'.lean')).read_bytes())
        d214apply._audit(build, 'D222dWindow', [
            'D222d.Direct.window', 'D222d.Window.earlier', 'D222d.Window.ceiling',
            'D222d.Window.cycles', 'D222d.impossible'])
        for name, source, claims in sources(report):
            if (d222d.HERE / (name+'.lean')).read_text() != source:
                raise ValueError('generated proof does not match the report')
            build(name, source.encode(), candidate=True)
            d214apply._audit(build, name, claims)
            check([name])
            count += len(claims)
        check([*CORE, *SUPPORT])
    return count
