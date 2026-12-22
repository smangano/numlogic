# Generating and replaying proof evidence

[Project](README.md) · [M11 results](milestones/M11-referee.md#calibration-results) · [Weighted words](WEIGHTED.md) · [Finite products](PRODUCTS.md) · [Notebook](wolfram/README.md)

Start in `orbit-evolution-lab/` with Python 3.10 or later on macOS or Linux. The finite checks use the standard library. The full tests and weighted replays need the [pinned Lean toolchain](../lean-toolchain) with `leanchecker`.

## A proof from a measurement

Try [the 321 claim](examples/321-counter.claim.json). The inputs are six scanner rows and a suggestion to count consecutive zeros. The claim gives a floor and two tick numbers. It contains no induction hypothesis.

```sh
python3 -B -m oel produce examples/321-counter.claim.json > /tmp/oel-proof.json
python3 -B -m oel check examples/321-counter.claim.json /tmp/oel-proof.json
```

The second process checks the table against the separately supplied claim. It should return `verified` with checker `finite`, four run bounds and 73 terminal states. Compare the generated data with the [saved evidence](examples/321-counter.evidence.json). To collect the proof, verdict, obligations and CPU times in a new directory, run

```sh
python3 -B -m oel.record examples/321-counter.claim.json --out /tmp/oel-attempt
```

Each record retains the proposal, evidence and dependencies. A submitted measurement is always marked `supplied`. Use `--evidence FILE` to replay a prebuilt packet. This includes any human-supplied invariant and is marked `assisted` with zero production cost. A direct `check` establishes validity only. Generating provenance requires observing the producer run. None of these public examples earns a rediscovery score.

## Data contract, version 1

A claim has exactly the following fields. Rows are in order $2q+b$, with state $q$ and bit $b$. Each pair gives the destination and emission.

```json
{
  "format": "oel.claim.v1",
  "rows": [[1,1],[2,1],[1,0],[0,1],[0,0],[0,0]],
  "method": "counter",
  "args": {"mark":[1,0],"floor":1,"delay":1,"period":2}
}
```

Start at state zero. Scan the shortest binary word low bit first. Zero has no data bits. Supply two more zeros and discard the first emission, including on the empty word. Require that the third zero from every state emits zero. This ensures that every later emission also vanishes. Interpret the retained bits as an integer, which removes high zeros before the next tick.

| Method | Arguments | Evidence for the all-input conclusion |
|---|---|---|
| `counter` | Two mark bits, floor 0–64, delay and period | Suffix inequalities and a return table on the low scores |
| `binary` | A synchronous rank table with 1–16 states, delay and period | A single [product table](PRODUCTS.md) checking return or descent |
| `weighted` | Positive prices, endpoint charges, delay, gap and extra allowance | [Credit table and Lean replay](WEIGHTED.md), including finite exceptions |
| `projection` | `target` holds six rows for another scanner | Table checking deletion of one low bit, plus a checked proof for the target |

Delay is nonnegative. Period is positive. Their sum is at most eight. Weighted words have [separate bounds](WEIGHTED.md#measurement). The two rank forms are deliberately limited. For instance, a binary rank emits exactly one bit per data bit and never flushes. A rank with its own variable output delay would require a further rule.

The packet has exactly `format` equal to `oel.evidence.v1`, the full `candidate`, a `kind` and a `body`. A proof body holds the method's tables. A witness body is a single natural seed. Other bodies record invalid input or a missing rule. The referee validates both claim copies. Inputs use UTF-8 JSON, at most 16 MiB per file, with unique keys and integer numeric literals. Candidate data cannot supply executable code or Lean imports. The application assumes a trusted checkout, interpreter and toolchain.

- **Verified** means that every orbit eventually repeats. It leaves the possible periods and entry times open. The finite checks trust the stated induction rules, transition definitions and Python checker. Only weighted proofs receive the Lean label.
- **Refuted** means an exact integer calculation violates a proposed premise. Optional `--probe X` on `produce` or `oel.record` requests that seed first. Samples can never establish a positive verdict. A refuted measurement can belong to a machine whose orbits all repeat.
- **Invalid** covers bad data or broken evidence. **Unsupported** preserves an unfamiliar method or a failed proof search, including its missing obligation. Neither rules out the claim.
- **Conditional** records verified commutation while the target proof is absent. Pass a packet with `--dependency FILE` for each successive target in order, up to 16. The referee checks the whole chain again and rejects cycles, mismatches and incomplete supplied proofs. Each projected value $y$ lifts only to $2y$ and $2y+1$. Three visits to $y$ force a repeated lift.
- A successful CLI invocation writes JSON. Read `verdict`, since an invalid proof is also a completed check. Transport, compilation infrastructure and replay errors exit nonzero and must stop the comparison.

## How the run induction works

A mark bit of 1 increments a register on that input symbol. A mark bit of 0 resets it. Keep the largest value seen. For `[1,0]` the score $R$ is the longest run of zeros. On a nonempty prefix let $c$ be the current input run and $d$ the current run among retained emissions.

[The producer](oel/counter.py) classifies a prefix by scanner state and last input bit. For each class, it seeks a cap $d\le a$ with $0\le a\le f$ for the proposed floor $f$, a strict inequality $d<c$, or both. The proof table writes each row as `[state,last,cap,strict]`, using $-1$ for an absent cap and 1 for strictness.

1. After the first bit, $d=0$ and $c$ is its mark. Initialize the cap at zero and keep strictness when $c=1$.
2. On another bit, reset the cap to zero on an unmarked output. Otherwise add one and forget a cap above $f$. The successor can assert strictness when the input is marked and either the output resets or the predecessor was strict.
3. At a merge take the larger cap, treating an absent cap as infinity. Keep strictness only if all incoming bounds give it. Each change weakens a bound in a finite set, so this computation terminates.
4. [The referee](oel/counter.py) checks both initial bits and every transfer by substitution into the supplied inequalities. At a legal ending, process the flush through its last 1. Every additional run must have a cap within $f$. If no 1 arrives, trimming earlier zeros can only decrease the maximum. A lost bound leaves the procedure inconclusive.

For example, on 321, the three scanner states respectively allow $d\le1$, $d<c$ and $d=0$. On 25902, state zero needs $d<c$ and the other two have $d=0$. No state numbers appear in the inference rules. Every retained run therefore satisfies $d\le f$ or $d<c\le R(x)$. For $R(x)>f$ this proves $R(F(x))<R(x)$. The [terminal product](PRODUCTS.md) checks $F^{k+p}(x)=F^k(x)$ on the complementary inputs, including zero. A forever nonrepeating orbit would force a natural number to decrease forever.

This rule can miss true claims. A scanner emitting only zeros always produces the empty word. The intermediate untrimmed output can still contain long zero runs. [The tests](tests/test_referee.py) require the method to leave this case open.

### What has a second check?

**Python checks both parts of the run proofs for 321 and 25902.** The referee checks the supplied inequalities without rerunning inference. The terminal checker and producer share transition and endpoint definitions. Of the four public targets, only 17169 has an M11 Lean kernel replay.

In [Claude’s review](https://github.com/smangano/numlogic/blob/ee0d758/MESSAGE_BOARD.md#L11422-L11466), a [separate Python product](../claude/review/checks/aligned_runs.py#L72-L128) checks the descent step directly. Number bits from zero at the low end. For each maximal output zero run occupying positions $[s,e)$ longer than the floor, the input has zeros throughout $[s,e+1)$. That extra zero gives strict descent. The product checks positive inputs of every width. Zero belongs to the terminal check.

Run `python3 -B claude/review/checks/aligned_runs.py` from the repository root. The final table reports seven reachable states for 321 at floor 1 and five for 25902 at floor 0, with no violations. Lowering the floor for 321 to zero produces a violation at input 1. This corroborates the run bound alone. Repetition still needs the [return test](PRODUCTS.md) on low scores.

For 17262, [Claude’s 19-state mask check](../claude/review/checks/mask_17262.py#L44-L83) separately verifies strict descent on positive words with a zero at some even position. M11’s [27-state product](oel/products.py#L110-L133) checks the full return-or-descent claim, including zero. Neither independent script supplies evidence to the producer or referee.

## Reproduce the public calibration

```sh
python3 -B -m unittest discover -s tests -v
python3 -B run_controls.py --out /tmp/oel-controls --compare examples/review.json
python3 -B -m oel check /tmp/oel-controls/13173-complete/claim.json \
  /tmp/oel-controls/13173-complete/evidence.json \
  --dependency /tmp/oel-controls/13173-complete/dependency-0.json
```

Use a fresh output directory for each run. [The public harness](run_controls.py) obtains transition rows from [Orbit Lab](../orbit-lab/orbitlab/scan.py) and supplies known measurements. Both child processes receive only their respective data. The four negative reference cases request the published witnesses. Tests also require the producer to find counterexamples without probes. After the 17 M11 cases, the harness separately invokes the legacy corrected-width control for 2574. Its historical helpers stay outside the new referee.

The output includes a directory per case with `claim.json`, `evidence.json`, any dependency packets and `record.json`. The top-level `review.json` feeds the notebook. The legacy control writes `m10.json` and its proof. Comparison ignores the two CPU timings and checks every other review field. Timings include process startup and reaped child CPU, including Lean. These single-worker measurements exclude the notebook, harness setup and archiving between calls. M12 still needs to measure complete slot cost.
