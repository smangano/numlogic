# M12 · Programs, edits and evidence

[Calibration report](milestones/M12-programs.md#results-on-the-studio) · [Frozen specification](protocol/LANGUAGE.md) · [Proof rules](REFEREE.md) · [Wolfram views](wolfram/README.md#read-the-m12-results)

A candidate is a tree whose leaves supply small constants and variables. Its outer operation proposes a claim. The referee can check only some shapes of claim. An unfamiliar proposal survives in the record even when the referee cannot prove it.

## Change one leaf

Open [OrbitEvolutionLab.nb](wolfram/OrbitEvolutionLab.nb), evaluate the notebook, and select **Before** and **After** in the program trace. The input is 86. Read its bits from the low end, one at a time.

![A single bit in the arithmetic update selects which runs to measure](wolfram/trace.png)

The first register counts consecutive matches. The second keeps the greatest count so far. With a 1 at the highlighted leaf, the longest run for both 86 and its successor 171 is two. Above floor one the claim requires a strict decrease. This input refutes it.

Replace the 1 by 0. Now the longest zero run of 86 is one. At or below the floor the claim instead compares the values after one and three ticks. Both equal 171. The [M11 referee](REFEREE.md#how-the-run-induction-works) also verifies the edited claim **for every input**. A person chose this teaching example and the edit.

Run the same example in Python from this directory.

~~~sh
python3 -B - <<'PY'
from calibrate import demonstrate, references
_, _, program = next(references())
demo = demonstrate(program)
for name in ("before", "after"):
    case = demo[name]
    print(name, case["cost"], case["trace"], case["verdict"])
PY
~~~

## Where does a proposal come from?

- [The grammar](oel/language.py) checks types and lexical scope. A preorder sequence of production heads reconstructs the complete tree. Each reference has a [saved derivation](examples/references.json). [Exact counts](COUNTS.md) use the same productions, including statement parameters. Syntax counts do not measure semantic diversity.
- [The generator](oel/generate.py) can draw a full tree from the grammar. It also favors three constructions we chose after studying the problems. Half the draws map a small bit expression over a word. One quarter use unconstrained typed expansion within budget. One eighth use two arithmetic registers and one eighth use sliding histories with random charges. The [distribution](protocol/LANGUAGE.md#bias-and-generation) deliberately gives the known families a chance. Each experiment should disclose this advantage.
- [The interpreter](oel/interpreter.py) runs checked data with bounded operations, allocation, word length and helper depth. Integers are exact within the limits. An exhausted evaluator reports a resource limit. The all-input proof concerns the mathematical expression, independently of how far a sample interpreter can run.
- [The translator](oel/shapes.py) can check all possible inputs of a one-bit expression. For run and history claims it extracts the proposed constants and requires the **entire** expression to match the corresponding recurrence. A recognizer for a promising but differently written program is future work. Agreement on examples alone never justifies translation.
- [The worker](oel/engine.py) tests the original program on the frozen probes, keeping the first failure and the output signature. Supported candidates go through M11. A [new process](oel/replay.py) receives the scanner rows, original program and proof packet. It repeats translation before checking. The finite checks and the weighted Lean checks have [different trust assumptions](REFEREE.md#what-has-a-second-check). A disagreement stops calibration.

## How selection works

The [fixed baseline](FIXED.md) searches a separate proof grid. Random draws and both evolutionary variants start with the same distribution. Directed composition sorts all single type-compatible substitutions within each finite pool by cost. It may reuse a subtree more than once. This order is local to the pool.

During evolution, rank parents lexicographically by a checked success, number of consecutive probes survived, whether the signature was new when first seen, then smaller size. An unsupported measurement may survive every probe. This is a fitness signal only. Keep the best 16 parents, retaining older entries on ties. A random tournament usually selects the best of three. A quarter of parent choices are uniform. The [protocol](protocol/initial.json) sets the probabilities of an edit, exchange or fresh start.

Select one random non-root occurrence from each completed candidate for a separate library. Keep at most 12 distinct fragments in insertion order. A fragment carries its context type and a digest of the language version, type and syntax. Failed proposals remain eligible. Reset and Inherit both use the library locally. Reset discards it at a task boundary. Directed and Inherit can export it. **Every M12 slot starts empty.** Testing a contribution across tasks belongs to M13 and M14.

## Replay and records

Run these commands with Python 3.10 or later on macOS or Linux and the repository's [Lean toolchain](../lean-toolchain). The standard library suffices for Python. Use fresh output paths.

~~~sh
python3 -B protocol/freeze.py
python3 -B -m unittest discover -s tests -v
python3 -B audit_calibration.py --proofs
python3 -B calibrate.py --out /tmp/oel-m12
python3 -B audit_calibration.py --directory /tmp/oel-m12 --proofs
python3 -B background.py --out /tmp/oel-background
~~~

The first audit checks the saved run. The later commands create and audit new measurements. Timing, counts completed and even the deadline decision may vary. Reproducing the exact pseudorandom stream also depends on the Python implementation.

| Record | What to inspect |
|---|---|
| [Protocol hashes](protocol/hashes.json) | Original language, language with the disabled extra pass, and calibration settings |
| [References](examples/references.json) and [counts](examples/counts.json) | Derivations, measurement costs and exact counts by type and cost, indexed from zero |
| [Slot summaries](examples/slots.json) | Every method and control, completions by cost and verdict, CPU phases and overruns |
| [Attempt archive](examples/m12/) | One gzip-compressed JSON file per slot or reference. Original and normalized trees, edits and parent hashes, helper versions, first failed probe when available, raw packets, checker results and deadline decisions |
| [Notebook snapshot](examples/calibration.json) | Public demonstration, cumulative counts and method totals |
| [Separate random-table sample](BACKGROUND.md) | Successes and partial results by producer and width stratum |

The [audit](audit_calibration.py) reconstructs typed draws and edits from each slot seed and the saved feedback, checks the empty-library pairing and rebuilds the summaries. With `--proofs` it repeats the positive checks, including any results too late to score. It cannot reconstruct elapsed CPU from a historical claim. The original times include reaped child CPU. The worker charges generation, translation and probing, production, checking and library maintenance. The overall report also includes setup, serialization and archiving. A running operation may overrun the allowance. Its evidence is retained with a timeout and earns no credit.
