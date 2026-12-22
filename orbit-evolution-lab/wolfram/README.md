# Orbit Evolution Lab in Mathematica

[Project](../README.md) · [Rediscovery protocol and sources](../REDISCOVERY.md#reference-cases-for-the-referee) · [Roadmap](../ROADMAP.md)

## Available now

Keep [OrbitEvolutionLab.nb](OrbitEvolutionLab.nb) and [OrbitEvolutionLab.wl](OrbitEvolutionLab.wl) together, with [review.json](../examples/review.json) in the adjacent `examples` directory. Open the notebook in Mathematica or Wolfram Desktop and choose **Evaluation → Evaluate Notebook**. You can browse the calibration results offline without running Python or Lean.

1. **Try to break a claim.** Switch between the four machines. Use **Previous** and **Next** to move the highlight. Check **Reveal reference** for the measurement, counterexample and proposed proof procedure. For 321 and 25902, compare ticks 4 and 5. For 17169, compare ticks 0 and 2. For 17262, watch the zero mask stay positive on a cycle.
2. **Inspect the evidence.** Select a machine and a case. The highlighted row gives the saved verdict, checker, number of obligations passed and build and check times in milliseconds. Compare the measurement and the individual obligations below the table. On a refutation, step through the recorded counterexample.
3. **Browse the roadmap.** Select M11 through M18 to see a question, acceptance condition and status. The [milestone briefs](../milestones/) describe the work.
4. **Plan the trial.** Switch between orders A–F and choose which zero-run machine counts toward the primary score. Its partner always appears last. The budget below covers all 12 schedules for five methods. One pass at 30 CPU seconds per slot gives 180 primary and 60 transfer slots. Change the number of passes or the allowance to estimate a different cost. The controls cannot launch work or modify a run.

![The planning notebook highlights tick four on machine 321](preview.png)

These are existing public examples. The checkbox is a teaching aid. The answer data are in the local package, so never give it to a search or use it for blind review.

## Read the M11 results

![The accepted and refuted claims for machine 321. The counterexample starts at 86.](review.png)

- **321** illustrates why the return test needs a delay. The altered premise compares ticks 0 and 2. Step twice from 86 through 171 to 254. At the same seed the accepted premise compares ticks 1 and 3, both 171. The proof for all inputs comes from the counter invariant and the finite return check.
- **17169** shows the weighted method and its Lean kernel replay. **Exact finite** identifies the separately checked finite certificates. Read the obligations to see what each check covered.
- **17262** separates a refuted premise from damaged evidence. Invalid evidence proves nothing about the truth of the submitted claim.
- **13173** compares a conditional reduction with the same reduction after the target proof has been checked. A pending obligation stays visible.

Choose **Reload snapshot** after replacing the file. The panel reads the file again and replaces the display with an error on a failed load. To inspect a different local file or use its data in your own notebook after loading the package, evaluate

~~~wl
path = FileNameJoin[{NotebookDirectory[], "..", "examples", "review.json"}];
ProofReview[path]
review = ReadProofReview[path];
If[FailureQ[review], review, Counts[Lookup[review["cases"], "verdict"]]]
~~~

The reader checks the `oel.review.v1` layout, unique IDs, verdict consistency and every recorded transition, starting at tick zero. It accepts up to 2 MiB, 256 cases, 256 obligations and 256 trace entries per case, and 1024 decimal digits per trace value. A snapshot is a summary. To verify certificates or establish where a summary came from, use the [driver and replay instructions](../README.md). The notebook does not authenticate the file or rerun proofs.

## Planned integration

The notebook reads saved records. Each view can be delivered independently of the milestone's mathematical checks. A display problem never changes a verdict or prevents the command-line experiment from proceeding.

| Deliver with | Mathematica interaction | Independent check |
|---|---|---|
| M12 | Trace a program and compare legal expression counts with measured capacity. | Match the interpreter trace and the calibration report. |
| M13 | Filter a trial by target, order, method and seed, then inspect a proof. | Recalculate primary and transfer costs and scores separately. |
| M14 | Review anonymous helpers, export nominations and later inspect replay lineages. | Physically separate nomination inputs from later outcomes. |
| M15 | Compare the four combinations of language version and inheritance. | Use identical task keys and flag missing partners. |
| M16 | Inspect the released family split and gain over baseline. | Display only published groups. Never query a sealed store. |
| M17 | Follow one failed prediction into a new feature and a checked result. | Relate every score to the precise model and training split. |
| M18 | Refresh a local campaign snapshot and open a lineage report. | Show snapshot age, run identity, missing work and audit status. |

![The first three tasks earn the primary score. The fourth measures transfer within the zero-run family.](trial.png)

## Exchange rules for implementation

- Follow the [earlier trace conventions](../../orbit-lab/wolfram/README.md#trace-format). Use versioned JSON and explicit field allowlists. Encode arbitrary-precision integers as canonical decimal strings. Validate digits before conversion. Represent signed values unambiguously. Keep structural counts and indices bounded. Tick zero is the initial state.
- Distinguish absent data, timeout, unsupported claim, refutation, unverified observation and checked result. Refuse malformed records, unknown versions, mismatched run IDs and incomplete snapshots. Display a clear error without leaving stale results on screen.
- Use separate read-only snapshots for public examples, development results, nomination inputs and released outcomes. An anonymous input contains no outcomes, absolute paths or source identifiers. Export a nomination as a new record. Never overwrite a frozen run.
- Keep submitted code inert. Do not evaluate program text or imported expressions in the kernel. Use an argument list, explicit working directory and checked exit status for any future driver integration. Long jobs run outside the front end. The notebook can reload local snapshots without an SSH connection.
- Every view needs a portable example and headless regression tests. The existing [Orbit Lab CI](../../.github/workflows/orbit-lab.yml) covers the sibling project. Add independent automation for this project with M11 and record local Wolfram tests separately.

## Rebuild and test

From this directory on the Mac Studio run

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script build.wls
"$kernel" -noinit -noprompt -script test.wls
"$kernel" -noinit -noprompt -script test.wls --frontend
~~~

[build.wls](build.wls) generates the notebook. [test.wls](test.wls) loads the saved input cells, exercises the example navigation buttons, independently decodes the six base-six digits of each table and checks the reference traces and measurements. It checks the bundled review, every displayed case, malformed inputs, the projection example, all 12 schedules and three budgets. The optional front-end check renders five views. Adding `--review-preview` to `--frontend` regenerates `review.png`. Adding `--preview` writes numbered previews beside the script. Images 1 and 4 supply `preview.png` and `trial.png`.

Verified with Wolfram 15.0.1 on Apple silicon, including a rebuild from a path containing spaces. Rendering and programmatic control checks do not exercise live mouse interaction.
