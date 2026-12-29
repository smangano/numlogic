# D2.2 · Constructing and checking proofs

[Project](../README.md) · [D2.1 language](D2-language.md) · [Run the notebook](../wolfram/D2Countdown.nb) · [Generated proofs](../examples/d2/Proof.lean) · [Generic Lean rules](../../lean/OELCountdown.lean) · [Prior art](../experiments/countdown/PRIOR-ART.md)

**The original scanner reaches zero in exactly as many ticks as there are ones in the input.** The lab generated and checked a proof from the transition rows and a selected D2.1 program. In all three altered tables, input 1 stays at 1. Lean checked each counterexample. This is a regression test of proof construction on a [known result](../../notes/countdown-block-probe.md).

The reusable part is the route from a typed program to evidence. One rule proves relations between two measurements on arbitrary finite words. Another uses a state potential to prove a deadline for a scanner. The interpreter can execute more programs than the current proof rules can handle. An unsuccessful proof attempt can remain open.

## Run it

From `orbit-evolution-lab/` with Python 3 and the repository's Lean toolchain, run

~~~sh
python3 -B d2.py regress
python3 -B d2.py eval examples/d2/claim.json 7
python3 -B d2.py check examples/d2/claim.json examples/d2/evidence.json
python3 -B -m unittest discover -s tests -p 'test_d2*.py' -v
~~~

The first command regenerates the four proofs, checks them in a fresh directory and compares the results byte for byte with the [saved files](../examples/d2/). Use `regress --write` only when deliberately updating them. The second command shows a fold, the operation that carries a running value from one digit to the next. On 7 it visits 1, 2, 3. The third command checks the separate evidence against the specified claim. No Python packages outside the standard library are needed.

Open [D2Countdown.nb](../wolfram/D2Countdown.nb) in Wolfram Desktop and choose **Evaluation → Evaluate Notebook**. Start with 7, then switch to 1 and compare the original and reset cases in **Bit scan**. The notebook displays the saved decisions and recomputes examples offline. It never executes imported text or runs the prover. [Guide and kernel smoke test](../wolfram/README.md#available-now).

## Propose a law of your own

[The example](../examples/d2/law.json) defines a shared doubling function and two ways of accumulating digits. From an initial zero, the first fold appends the next bit as $u \mapsto 2u+b$. The second always appends one. The resulting inequality holds even on words with redundant high zeros.

~~~sh
python3 -B d2.py eval examples/d2/law.json --word 1010
work=$(mktemp -d)
python3 -B d2.py propose examples/d2/law.json > "$work/evidence.json"
python3 -B d2.py check examples/d2/law.json "$work/evidence.json"
~~~

Change the comparison in a copy from `le` to `eq`. The one-bit word `0` refutes equality. Replacing it with `lt` instead produces the empty word as a counterexample. In `eval`, an integer argument gives its shortest low-first bits. Use `--word 0` for one false bit and `--word ""` for the empty word. A raw D2.1 program also works with `eval`.

A word claim has one field, `law`, containing a Boolean D2.1 program. The initial proof rule supports equality and weak or strict order between integer folds over the whole input, with literal starting values. It inlines calls and splits on the two possible digits. On each branch it attempts to normalize the update to $a u + b$ with integer coefficients. It accepts integer literals, the register, addition, subtraction, multiplication when one factor is constant, and digit tests or conversion on the bit or a Boolean literal. Other forms can produce an open result.

The proposer checks the base comparison and asks whether the same relation survives either next bit for **all** integer register pairs satisfying it. Lean independently checks the two translated update expressions and applies induction over the word. A failed closure check can involve unreachable register pairs. For instance, doubling and tripling from zero always give the same answer, yet equality of two arbitrary registers does not survive the step. If closure fails, try all words through length six and require an actual violation before claiming a refutation. Otherwise record the gap.

## Countdown regression

A scanner claim has `rows`, `start` and `program`. Each pair in the table gives a destination and an emitted bit. Rows for state $q$ are at indices $2q$ and $2q+1$. At most 64 states are supported. Two zeros after the word must suffice for every possible state. The scanner discards its first emission and trims high zeros. The precise requested result is zero **at** the input width, on every canonical word. Zero stays zero on the four controls.

1. **Select a program.** [The adapter](../oel/d2screen.py) translates the 132 small M12 update trees used in the [earlier diagnostic](../experiments/countdown/README.md) into D2.1. It tests six comparisons with the remaining time on 0 through 7. These are 792 syntactic attempts, including duplicates after translation. On the original scanner 36 survive start and expiry, and two equivalent additions survive the steps. Freeze the first surviving weak upper bound before processing any control. For a custom table, `python3 -B d2.py screen table.json` takes just `rows` and `start` and returns the sample survivors. A hit earns no proof status.
2. **Generate evidence.** For a [claim](../examples/d2/claim.json) with a zero-initialized integer fold, [the producer](../oel/d2proof.py) checks that the two symbolic updates reduce to $u$ and $u+1$. It assigns potential zero to the start and propagates $H(r)=H(q)+b-e$ along each transition from $q$ on $b$ to $r$ emitting $e$. It detects inconsistent or negative potentials, checks the first emission, rules out return to the start after a one, and requires unit final potential after both flush digits on live states. This sufficient rule may fail on machines that meet the deadline. In that case, try seeds 0 through 255 for a concrete deadline violation.
3. **Check the evidence.** [The generator](../oel/d2lean.py) emits typed Lean data and proofs. For the positive result, Lean verifies the row obligations and proves the selected fold computes the count on every word. The invariant is that the word is canonical and its fold is at most the ticks left. The generated proof establishes initialization, closure and expiry under the generic countdown induction. A second theorem gives the exact hitting time. Each negative result checks the actual input and tick computation with the kernel.
4. **Replay.** The checker matches the evidence to a separately supplied claim, compiles the generic module and newly generated proof with the pinned Lean version in an isolated directory, replays both via `leanchecker` and audits theorem axioms. It accepts only the standard project allowlist of `propext`, `Classical.choice` and `Quot.sound`. It takes no Lean source or compiled objects from the submitter. The older countdown proof is absent from this dependency chain.

| Table | Derived state potentials in A, B, C, P, Q order | Decisive observation | Checked deadline |
|---|---|---|---|
| Original | 0, 1, 1, 2, 2 | Every positive word leaves one unit in the final state | Proved |
| One changed emission | Inconsistent | Two paths demand different potentials at C | Refuted by 1 |
| Both B emissions changed | 0, 1, 0, 1, 1 | C has potential zero | Refuted by 1 |
| B on 0 returns to A emitting 1 | 0, 1, 1, 2, 2 | All local balances survive. The scan of 1 finishes in A. | Refuted by 1 |

In the last case the original potential still satisfies every local equation. [Tests](../tests/test_d2proof.py) force submission of that vector against the reset table and require Lean to reject it. They also corrupt one state weight and a witness, permute states including the start, and check that a rejected proof never counts as a counterexample.

## Scope and trust

`propose` emits untrusted data. A packet with kind `open` describes an unclosed obligation. Only a successful `check` returns `proved` or `refuted`. Malformed data, unsupported evidence and toolchain failures give a nonzero exit status. The mathematical expressions use unbounded integers. Evaluation budgets limit concrete runs only. Python parsing, function expansion and translation into Lean are part of the trusted interface. Lean checks the resulting mathematical statements, not a verified implementation of the JSON interpreter.

The regression supplies the scanner convention, the fold and clock format, a normalized additive proof rule, and induction rules. The program search supplies an update, and the producer derives the state weights or a witness. The result measures the ability to assemble and check a proof within these rules. It gives no evidence that evolution invented a technique. The [independent review](https://github.com/smangano/numlogic/commit/bd15272) is why the test stops here. No search for 315 or evolutionary policy trial is included.
