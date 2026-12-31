# D2.16 · What did the submission prove?

[Interactive notebook](../wolfram/D216Gate.nb) · [Notebook walkthrough](../wolfram/README.md) · [Public controls](../examples/d2/d216/report.json) · [Review that motivated the design](https://github.com/smangano/numlogic/commit/71f17063)

**The lab can now take a suggestion about what to measure, do the arithmetic and check the result against a question it fixed in advance.** The person or program making the suggestion can also give a direct proof. Both routes have to establish exactly the same requested theorem.

This is an offline regression test. We wrote the proposals ourselves, using known examples. There were no model calls, no charges and no access to the reserve. These controls earn no discovery credit.

## Try two ideas on the same machine

From `orbit-evolution-lab`, with Python 3, Z3 and the repository's Lean 4.29 toolchain installed, run

```sh
p=examples/d2/d216-inputs
python3 -B -S d2.py gate --task "$p/315.json" --proposal "$p/conflict.json"
python3 -B -S d2.py gate --task "$p/315.json" --proposal "$p/memory.json"
```

The host gives six scanner rows and asks for repetition from **every** starting value. In the first proposal the price of a binary word is the sum of a positive charge for each digit, plus a fixed fee. One tick of 315 takes 1 to 2. The binary words are `1` and `10`. The second price has to exceed the first by the price of one zero. The trace gives this obstruction immediately.

The second proposal supplies only the [known M14 reader](../oel/priced.py) transitions and a two-tick comparison.

```json
{"kind":"price","reader":[1,2,3,0,4,4,1,0,3,2],"gap":2}
```

The reader starts in state 0. Each row below gives its next states on 0 and 1, the two charges the solver fitted and a fee if the word ends in that state. It reads the low bit first.

| State | Next on 0, 1 | Charge on 0, 1 | End fee |
| ---: | :---: | :---: | ---: |
| 0 | 1, 2 | 1, 1 | 0 |
| 1 | 3, 0 | 2, 3 | 0 |
| 2 | 4, 4 | 1, 1 | 1 |
| 3 | 1, 0 | 2, 1 | 0 |
| 4 | 3, 2 | 1, 3 | 0 |

Lean checks that this price never rises after two ticks for **any** input. Every digit costs at least one, so the prices at ticks 0 and 1 bound the widths at all even and odd ticks respectively. Only finitely many integers fit. Some value must repeat. The solver supplied the charges. We supplied the reader and the stride.

## Why the host insists on one claim

Write `R(x,t)` for the value at tick `t` starting from `x`. The host validates each row, checks that zeros eventually produce silent output after the two flush bits and chooses one goal. All variables range over natural numbers, including zero.

| Host goal | Exact requirement |
| --- | --- |
| `cycles` | The scanner flushes correctly and for every x there exist i < j with R(x,i) = R(x,j). The cycle can depend on x. |
| `escape` | There exists **one** x such that for every bound B there is a time t with R(x,s) > B for all s ≥ t. |

A proof of “cycles or escape” is too easy. If some orbit never repeats then it can visit each of the finitely many values at most B only once. Eventually it leaves them all behind. Consequently the disjunction holds for **every** valid scanner. [D216Either.lean](../lean/D216Either.lean) checks this elementary consequence of [NoRepeat.escapes](../../lean/SmallMachineSlow.lean#L66-L90) separately. It stays outside the public proof library. The `either` control wraps a genuine escape proof in this weaker claim and gets rejected.

For the known successor 21566 try

```sh
python3 -B -S d2.py gate --task "$p/21566.json" --proposal "$p/strict.json"
python3 -B -S d2.py gate --task "$p/21566.json" --proposal "$p/direct.json"
```

The strict increase search finds credits (2, 1, 0) on its second try. They certify that the scanner before dropping the low bit outputs at least twice the input plus the starting credit. Dropping that bit still leaves an increase of at least one. Zero is a witness for escape. The second submission supplies its own proof with a local fact and runs no solver. Both use the [existing generic increase theorem](../../lean/SmallMachineSlow.lean#L92-L139). The checker cuts off the source before the table-specific answer.

## The shared interface

The [driver](../oel/d216.py) takes separate JSON files for the task and proposal. Host rows are ordered by state then input bit. Each pair is the next state and emitted bit. A task contains just `rows` and `goal`. The control panel admits the six D2.13 tables, 14247, 13814, 40338 and the additional successor control. There is no corpus scan. Pricing is restricted to the nine practice tables.

| Proposal | What the lab does |
| --- | --- |
| `{"kind":"price","reader":"parity(bit)","gap":1}` | Compile a [D2.13 expression](../oel/d213lang.py) or take explicit transitions. Try this one reader with stride 1 or 2. At most eight states. |
| `{"kind":"price","ordered":4}` | Try up to four reader shapes in the existing size order, each at strides 1 then 2, stopping at the first candidate. The limit may be 1 through 16. |
| `{"kind":"increase"}` | Enumerate all natural credit triples for the strict increase test. Each credit is bounded by its two-bit flush. The first must be at least two, so there are at most 32 triples. |
| `{"kind":"term","term":...}` | Check a closed proof term directly. See the [example](../examples/d2/d216-inputs/direct.json) and [builder](../oel/d216controls.py). |

The [plan evaluator](../oel/d216plans.py) checks small inputs 0 through 63 for a concrete price obstruction, then calls the [same fitter](../oel/d213fit.py) for every surviving reader. It minimizes the total of positive charges 1 through 8 and end fees 0 through 8, breaking ties lexicographically. A solver report of infeasibility concerns only that bounded search. A fitted table must match the requested reader, stride and coefficient box. A solver candidate that fails independent verification invalidates the run.

The [direct route](../oel/d216gate.py) admits tagged JSON arrays. Types, universes and implicit arguments are explicit. `["const","D216.code",[]]` refers to the supplied scanner without requiring its numerical ID. A constant must come from the task or its imported modules. Local definitions can introduce a measurement or a lemma. For example, the identity on natural numbers has the representation `["lam",["const","Nat",[]],["var",0]]`.

| Form | Meaning |
| --- | --- |
| `["const",name,levels]`, `["sort",level]`, `["nat",n]` | A constant with numerical universe arguments, a sort or a natural literal below 2²⁵⁶ |
| `["var",i]` | A bound variable, counting from zero at the innermost binder |
| `["app",f,a,...]` | Function application with 1 to 32 arguments |
| `["lam",type,body]`, `["forall",type,body]` | A function or dependent function type |
| `["let",type,value,body]` | A typed local definition |

The proof term has a 64 KiB JSON limit, a 2,048-node limit and a conservative depth limit of 128 including applications. The combined normalized task and proposal have a 128 KiB limit. Each submission runs in a fresh worker with a 120-second wall limit. A timeout or tool failure stops the run.

The [trusted generator](../oel/d216lean.py) packs the rows into six base-six digits. Lean checks every digit and the flush condition before the proof is admitted. The [decoder](../lean/D216Gate.lean) constructs kernel expressions from data and asks Lean to check a declaration of type `D216.Target`. No submitted Lean source, imports, tactics or scripts execute. Fresh module replay and an axiom audit allow only `propext`, `Classical.choice` and `Quot.sound`. The task and proposal hashes identify what was checked. Replay provides the verification.

This deliberately restricts direct proofs. It is possible to submit a local derivation outside either fitter, but writing explicit kernel terms is demanding. Accepting arbitrary Lean files would require a separate isolation and export design. See [Lean’s proof validation guidance](https://lean-lang.org/doc/reference/4.29.0/ValidatingProofs/).

## What passed and where to stop

| Result | Controls | Interpretation |
| --- | --- | --- |
| Proved (5) | half, ordered, memory, strict, direct | Three distinct scanners, with two routes each for halving and successor |
| Miss (1) | conflict | A witness defeats the requested one-state pricing |
| Rejected (5) | weak, either, swap, opposite, change | Flush alone, a bare disjunction, another table, another goal or an attempted goal override |
| Unsupported (2) | free, limit | Raw Lean source or a compiled reader beyond the state cap |

To rerun the checks from the lab directory use

```sh
python3 -B -S d2.py gate --check examples/d2/d216
python3 -B -S -m unittest discover -s tests -p 'test_d216*.py' -v
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D216GateTest.wls"
```

The notebook works from saved evidence and recomputes illustrative checks. The first command rebuilds the full report and compares it byte for byte. Use `--write` with a new directory to save another run.

**Stop after the controls.** All future comparison arms should have the same search tools and generic facts. The future experiment would ask whether selecting and reusing ideas helps beyond independent retries and proof feedback alone. This milestone has no model integration, trial scheduler, spending authority or sampler. Additional solver families such as window and lock searches would need their own checked interfaces. A practice trial requires a separate decision. The reserve remains sealed.
