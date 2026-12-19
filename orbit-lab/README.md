# Orbit Lab

**Which small edits to an arithmetic rule change the behavior of its orbits as we allow longer inputs?**

Orbit Lab is the planned experiment driver for this question. A researcher should be able to change one operator, watch the two orbits side by side, find the first seed where a guarantee fails, and hand someone else a command to reproduce the finding.

[Roadmap and progress](ROADMAP.md) · [First milestone](milestones/M01-trace.md) · [Reference cases](CONTROLS.md) · [Research background](../notes/orbit-feedback-design.md)

## Start in Wolfram

Open [OrbitLab.nb](wolfram/OrbitLab.nb) in Wolfram Desktop or Mathematica and choose **Evaluation → Evaluate Notebook**. Keep the [package](wolfram/OrbitLab.wl) and [sample trace](wolfram/3729-a.trace.json) beside it. Choose a rule and seed, move through the orbit, and inspect the bit-length chart and binary rows together. The notebook also accepts your own Wolfram functions and saved traces.

Wolfram Notebooks are the primary visualization interface. The [notebook guide](wolfram/README.md) describes what works today and the format shared with the planned Python driver. These examples run locally without Python or a database.

## The first demonstration

Take two expressions that differ by just one operator. Here `^` means bitwise XOR.

~~~text
A(x) = ((x+x) ^ (x^x)) & ((x<<6) ^ (x+7))
B(x) = ((x+x) ^ (x+x)) & ((x<<6) ^ (x+7))
~~~

From 504, A produces 1,008, 2,016, 4,032 and so on. B returns zero immediately. Both pass a 32-step descent check on every start from 2 through 255. The first failing start for A is 504. The [six consecutive ones in its binary representation](../notes/orbit-feedback-design.md#why-504-doubles-forever) explain the doubling.

This example defines a useful first release. A program can find the witness and replay it. A separate argument explains why the pattern continues.

## Working one milestone at a time

The [roadmap](ROADMAP.md) is the status record. Each linked brief gives one assignment, its dependencies, exclusions and acceptance checks. To start an AI session, use a request like this.

> Implement Orbit Lab M01 only. Read the repository AGENTS.md, orbit-lab/README.md, the roadmap and the M01 brief. Run its acceptance checks. Update the milestone row and record the commands, results and remaining risks. Stop at the milestone boundary.

A milestone is complete when a fresh checkout can reproduce its acceptance evidence. If a check fails, record the failing input and leave the milestone open. Keep each change reviewable on its own. A research result may be negative and still satisfy every software check.

### Handoff to the next session

When finishing a milestone, append a dated entry to its brief and link it from the roadmap. Include the following information.

- What changed and which files or interfaces the next session should read.
- Exact commands, working directory, versions, configuration and observed results.
- Any skipped checks, decisions that changed the plan, and the smallest remaining failure.
- The next eligible milestone or the reason work should pause.

## Project boundaries

The planned Python package, command line, tests, examples and configuration live under this directory. Generated databases, caches and large reports stay local. Existing [experiment scripts](../experiments/README.md) stay in place as reference implementations. The commands in the briefs are **proposed acceptance examples** until their milestone is complete.

The [repository research rules](../AGENTS.md) apply throughout. Reproducing existing controls is ordinary engineering. New research and potentially novel findings require source checks, independent criticism from Claude and a recorded decision. The original [learning trial](../notes/orbit-feedback-design.md#what-survived-the-checks) stopped before training. Building this driver does not reopen it.
