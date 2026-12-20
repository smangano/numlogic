# What the existing three-state records can tell us

**20 December 2026 · Feasibility audit, M9.** The archive contains 89 one-field edits for which both machines eventually cycle on every finite input and exactly one has a particular bounded width proof. A direct test using seven ticks flags 85 of the 89, with zero false positives among the other 218 eligible pairs on the historical 12-bit inputs. These are retrospective counts on a selected set. No evolutionary search or training was run.

## Which machines and which proof?

Use the [three-state scanning machines](../notes/small-machines.md#2-tools). One tick reads bits from the low end, includes the trailing zeros, and drops the first emitted bit. Starts are nonnegative integers, including zero. The question is whether **every** orbit eventually repeats. Different starts may enter different cycles.

Let $w(0)=0$ and let $w(x)$ otherwise count binary digits. The [archived checker](../claude/machines/prove.py) tests a certificate $W(j,k,b)$ with a delay $j$, gap $k$ and floor $b$.

$$
\forall x\ge 0,\quad w(F^{j+k}(x))\le\max(w(F^j(x)),b).
$$

For any start, the $k$ subsequences beginning at ticks $j$ through $j+k-1$ then have bounded width by induction. Only finitely many values fit, so an orbit repeats. The original [p3 run](../notes/small-machines.md#reproduce) used $0\le j\le3$, $1\le k\le4$ and floors 0, 3, 6. Allowing all integer floors through 6 gives exactly the same class.

**A short check for exclusion.** Increasing the floor preserves a certificate. Increasing the delay also preserves it by substituting a later start for $x$. Repeating a valid inequality gives it for every positive multiple of its gap. Thus this entire class is equivalent to

$$
W(3,3,6)\quad\text{or}\quad W(3,4,6).
$$

Gaps 1 and 2 divide 4. Both displayed alternatives are allowed. To refute the class it suffices to find a violation of each alternative, possibly on different starts. A trace that fails to reveal a violation establishes no positive certificate.

## Evidence in the archive

The [first census](../claude/machines/z3.txt) has 4,176 tables. Take only the 207 that cycled on the original finite screen but were left over by its initial width checker. It used a different certificate condition on nonzero inputs. This selection already depends on the old sample.

| Source | Tables | All-input conclusion |
|---|---:|---|
| [p3](../claude/machines/p3.txt) with a successful certificate | 106 | Eventually cycle within the chosen proof class |
| [p3b](../claude/machines/p3b.txt), table 21164 with $(4,1,2)$ | 1 | Eventually cycles using a longer delay |
| [SmallMachineCycling.handoff](../lean/SmallMachineCycling.lean) | 66 | Eventually cycle by other proofs |
| [SmallMachineGray.cycles](../lean/SmallMachineGray.lean) | 1 | Eventually cycles by a Gray-code argument |
| Remaining rows | 33 | No all-input classification used |

The middle three rows give 68 solved examples outside the chosen class. For every one, the [audit](../experiments/SmallMachineWidthAudit.py) replays concrete violations of both inequalities. The negative evidence therefore does not rely on treating a failed proof search as a lower bound. The 106 positive certificates and the extra one for 21164 rely on the original computational checker. The other 67 use the repository's Lean results.

### A single output bit changes which proof works

Tables **1704 and 1710** differ only in what state 0 emits on input 1. Both go to state 1. The [archived rows](../claude/machines/p3.txt#L9-L10) give 1704 the certificate $W(1,2,0)$. Table 1710 has a [weighted proof](../lean/SmallMachineCostCases.lean) and these two exact traces.

| Start | Tick 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 28 | 62 | **127** | 255 | 127 | **255** | 127 |
| 16 | 56 | 124 | **254** | 511 | 1023 | 511 | **1023** |

The first row grows from 7 to 8 bits between ticks 3 and 6. The second grows from 8 to 10 bits between ticks 3 and 7. Together they exclude all the bounded certificates. Both displayed orbits are already periodic by tick 3 or shortly afterward.

### A separate control with no bound on the gap

Outside the 207-row comparison, changing only the output at state 1 on input 0 takes 29096 to 29132. Table 29096 emits zero on every zero input bit, so dropping the low wire strictly shortens each positive input and zero stays zero. Table 29132 also eventually cycles on every start. Yet **no** fixed gap $k>0$ and floor $b$ work for 29132 with delay zero.

This is a short deduction from [the existing mask_run identity](../lean/SmallMachineGray.lean#L76-L91). Choose $d\ge\max(k,b)$ and start with $2^d-1$. At tick $k$ the output is the $k$-fold Gray encoding of $2^d$ XOR a mask occupying only the bottom $d+1-k$ wires. Gray encoding preserves the top one and the mask misses it. The width is $d+1$, violating $W(0,k,b)$. This argument leaves positive delays open. The deduction itself has not been formalized in Lean.

## How much room does the direct test leave?

Keep the 174 tables with a known all-input cycling result. Compare their stored canonical rows in fixed positions. A pair changes exactly one emitted bit or exactly one next-state field across the six rows. Of 307 pairs, **89 cross the boundary** (53 output edits and 36 destination edits). The 89 share 57 endpoints inside the class and 56 outside. We count table edits, with no claim of functional uniqueness.

On the same starts for each table, mark it if both violations appear. Flag a pair when exactly one endpoint is marked. The decision uses only widths at ticks 3, 6 and 7. No certificate data are given to this rule.

| Starts per table, stopping once both witnesses appear | Tables marked out of 68 | Pairs flagged | True crossings | False positives | Missed crossings |
|---|---:|---:|---:|---:|---:|
| 0–255 | 53 | 81 | 65 | 16 | 24 |
| 0–4,095 | 66 | 85 | 85 | 0 | 4 |

The four misses at 12 bits all involve tables 5016 or 16953. They have the same transitions after swapping state names 0 and 1 and changing the starting state. Two extra counterexamples obtained from rejecting paths in the width checker settle the labels. These were **excluded from scoring**.

| Table | Start | Tick 3 | Tick 6 | Tick 7 |
|---|---:|---:|---:|---:|
| 5016 | 21067 | 22473 | 37449 | 37449 |
| 16953 | 10533 | 11236 | 18724 | 18724 |

Even a correct flag does not certify the unmarked endpoint. The two proof alternatives also allow a source-aware checker to decide membership directly. The timing of the trace audit cannot establish an advantage over that checker.

## Independence and decision

Group tables by the same six transitions under any renaming of the states, ignoring the initial state for grouping only. This follows the [family convention](../lean/SmallMachineFamilies.lean). The 174 tables give 84 families. The 89 crossings give 43 ordered family pairs. Linking families that share a crossing gives ten connected components, with 30 and 23 crossings in the two largest. Linking all eligible pairs makes one connected component.

For the [both-endpoints-unseen criterion of Pahikkala et al., p. 2, setting D](https://arxiv.org/pdf/1405.4423#page=2), every pair sharing a family must stay on one side of a split. Keeping every edge would put the whole graph on one side. One could discard edges between partitions, but this would shrink an already small sample. Different components need not be mathematically independent.

### What independent review changed

[Claude's review](https://github.com/smangano/numlogic/blob/85b36e9/MESSAGE_BOARD.md#L8660) compared the exact two-alternative check against the seven-tick scan. I reran [the timing script](../claude/review/checks/proof_boundary_exact_vs_trace.py) on the Mac Studio. The reduced exact check agreed with the full parameter search on all 174 tables, and none of the 33 unresolved tables belongs to the bounded class.

| Check of 174 tables | Seconds on the Studio | Crossings recovered among 307 pairs | False pair flags |
|---|---:|---:|---:|
| Exact membership from the transition tables | 0.84 | 89 of 89 | 0 |
| Sampled violations through 4,096 starts | 7.31 | 85 of 89 | 0 |

Times are from one run and cover the two membership loops, excluding setup and pair counting. Pair counts use the fixed archive graph. Claude measured 2.4 and 10.5 seconds on a different machine. These timings compare the two Python implementations on this sample. They give no general ordering of exact and learned methods.

Two distinctions matter when interpreting the result.

* A uniform gap must work for **every** start. Table 25563 fails the tick-6 test at 43 and the tick-7 test at 715. No single start from 0 through 4,095 violates both. Seven ticks bound the observation time, without specifying how large a witness must be.
* A mark certifies exclusion for **one table**. A flag can still be wrong about **a pair**. At 256 starts, 1710 is marked and 2574 is unmarked. Both are outside the class. Starting 2574 at 1289 exposes both violations and clears the false flag. The zero false flags at 4,096 starts are an observation about this graph.

The 33 unresolved tables are already among the [39 census holdouts](../lean/SmallMachineFamilies.lean). The other six come from [the divergence analysis](../lean/SmallMachineDivergence.lean). The reductions to 24 representatives concern eventual cycling or escape. Transferring proof-method labels through those reductions would require its own justification.

**Decision after review. Stop the width-class learning study.** Keep the examples as controls. The trace screen looks for the defining counterexamples of the chosen proof class, and a cheaper exact alternative exists here. The evidence does not settle whether short orbits can guide searches for limitations of other proof methods. A failed attempt at a weighted proof, a Gray-code argument or a ranking is inconclusive unless the search is complete for the stated class.

The [audit of the original 24 representatives](../notes/small-machine-methods.md)
applies this distinction to the existing proof methods. It includes
Lean proofs of the two-gap reduction and the individual exclusions.
The historical counts above predate the [17169 score](../notes/17169-weighted.md),
the [321 zero-run bound](../notes/321-zero-runs.md) and the
[25902 and 28350 classifications](../notes/25902-28350-zero-runs.md).
Together they settle ten tables in the [full census](../notes/small-machine-families.md).

## Reproduction

For the review checks run the following from the M9 root with the timing script from main at `85b36e9` or later.

```sh
python3 -B claude/review/checks/proof_boundary_exact_vs_trace.py
python3 -B - <<'PY'
from experiments.SmallMachineWidthAudit import counterexamples, dec, field, trace
for c in (1710, 2574, 25563):
    print(c, counterexamples(c))
assert field(1710, 2574) == "destination"
table = dec(25563, 3)
for x in range(4096):
    v = trace(table, x)
    assert min(v[6].bit_length(), v[7].bit_length()) <= max(v[3].bit_length(), 6)
PY
```

From the repository root run `python3 -B experiments/SmallMachineWidthAudit.py`. It rechecks the positive width tuples, reads the lists used by the Lean handoff, compares the canonical rows, and replays the witnesses and both sample cutoffs. It does not compile Lean. For the separate source verification I also ran `python3 -B claude/machines/audit_families.py` with Lean 4.29.0 and compared the original computational records byte for byte.

```sh
cd claude/machines
out=$(mktemp -d)
clang -O2 -o "$out/zoo" zoo.c
"$out/zoo" 3 8 list > "$out/z3.txt" && cmp "$out/z3.txt" z3.txt
python3 -B prove.py 3 z3.txt 3 4 > "$out/p3.txt" && cmp "$out/p3.txt" p3.txt
python3 -B prove2.py > "$out/p3b.txt" && cmp "$out/p3b.txt" p3b.txt
```
