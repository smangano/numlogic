# Orbit Evolution Lab in Mathematica

[Project](../README.md) · [Rediscovery protocol and sources](../REDISCOVERY.md#reference-cases-for-the-referee) · [Roadmap](../ROADMAP.md)

## Available now

Keep [OrbitEvolutionLab.nb](OrbitEvolutionLab.nb) and [OrbitEvolutionLab.wl](OrbitEvolutionLab.wl) together. Open the notebook in Mathematica or Wolfram Desktop and choose **Evaluation → Evaluate Notebook**. No Python, Lean, database, network connection or paid service is needed.

1. **Try to break a claim.** Switch between the four machines. Use **Previous** and **Next** to move the highlight. Check **Reveal reference** for the measurement, counterexample and proposed proof procedure. For 321 and 25902, compare ticks 4 and 5. For 17169, compare ticks 0 and 2. For 17262, watch the zero mask stay positive on a cycle.
2. **Browse the roadmap.** Select M11 through M18 to see a question, acceptance condition and status. The [milestone briefs](../milestones/) describe the proposed work.
3. **Plan the trial.** Switch between orders A–F and choose which zero-run machine counts toward the primary score. Its partner always appears last. The budget below covers all 12 schedules for five methods. One pass at 30 CPU seconds per slot gives 180 primary and 60 transfer slots. Change the number of passes or the allowance to estimate a different cost. The controls cannot launch work or modify a run.

![The planning notebook highlights tick four on machine 321](preview.png)

![The first three tasks earn the primary score. The fourth measures transfer within the zero-run family.](trial.png)

These are existing public examples. The checkbox is a teaching aid. The answer data are in the local package, so never give it to a search or use it for blind review.

## Planned integration

The notebook reads saved records. Each view can be delivered independently of the milestone's mathematical checks. A display problem never changes a verdict or prevents the command-line experiment from proceeding.

| Deliver with | Mathematica interaction | Independent check |
|---|---|---|
| M11 | Follow a proposal through proof generation and independent replay. | Match the saved evidence and verdicts, including failed controls. |
| M12 | Trace a program and compare legal expression counts with measured capacity. | Match the interpreter trace and the calibration report. |
| M13 | Filter a trial by target, order, method and seed, then inspect a proof. | Recalculate primary and transfer costs and scores separately. |
| M14 | Review anonymous helpers, export nominations and later inspect replay lineages. | Physically separate nomination inputs from later outcomes. |
| M15 | Compare the four combinations of language version and inheritance. | Use identical task keys and flag missing partners. |
| M16 | Inspect the released family split and gain over baseline. | Display only published groups. Never query a sealed store. |
| M17 | Follow one failed prediction into a new feature and a checked result. | Relate every score to the precise model and training split. |
| M18 | Refresh a local campaign snapshot and open a lineage report. | Show snapshot age, run identity, missing work and audit status. |

## Exchange rules for implementation

- Follow the [earlier trace conventions](../../orbit-lab/wolfram/README.md#trace-format). Use versioned JSON and explicit field allowlists. Encode arbitrary-precision integers as canonical decimal strings. Validate digits before conversion. Represent signed values unambiguously. Keep structural counts and indices bounded. Tick zero is the initial state.
- Distinguish absent data, timeout, unsupported claim, refutation, unverified observation and checked result. Refuse malformed records, unknown versions, mismatched run IDs and incomplete snapshots. Display a clear error without leaving stale results on screen.
- Use separate read-only snapshots for public examples, development results, nomination inputs and released outcomes. An anonymous input contains no outcomes, absolute paths or source identifiers. Export a nomination as a new record. Never overwrite a frozen run.
- Keep submitted code inert. Do not evaluate program text or imported expressions in the kernel. When a driver command is introduced, use an argument list, explicit working directory and checked exit status. Long jobs run outside the front end. The notebook can reload local snapshots without an SSH connection.
- Every view needs a portable example and headless regression tests. The existing [Orbit Lab CI](../../.github/workflows/orbit-lab.yml) covers the sibling project. Add independent automation for this project with M11 and record local Wolfram tests separately.

## Rebuild and test

From this directory on the Mac Studio run

~~~sh
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script build.wls
"$kernel" -noinit -noprompt -script test.wls
"$kernel" -noinit -noprompt -script test.wls --frontend
~~~

[build.wls](build.wls) generates the notebook. [test.wls](test.wls) loads the saved input cells, exercises both navigation buttons, independently decodes the six base-six digits of each table and checks all reference traces and measurements. It also checks the four altered claims, each milestone, the projection example, all 12 schedules and three budgets. The optional front-end check renders four views. Adding `--preview` to `--frontend` writes numbered previews beside the script. Images 1 and 3 supply `preview.png` and `trial.png`.

Verified with Wolfram 15.0.1 on Apple silicon, including a rebuild from a path containing spaces. Rendering and programmatic control checks do not exercise live mouse interaction.
