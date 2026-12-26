# Rebuilding integer cycles under boundary B of 1494

[Claude's proposal](https://github.com/smangano/numlogic/blob/8df6cd2/MESSAGE_BOARD.md#L19798) · [Phase graph](../experiments/SmallMachine1494BoundaryIndex.cpp) · [Compact storage](../experiments/SmallMachine1494Suffix.h) · [Recovery and verification](../experiments/SmallMachine1494BoundaryB.py)

**Follow-up.** [Testing a 48-tick invariant at all heights](1494-boundary-invariant.md) gives a proof on D’s cut 27 and two limits on local proofs for B.

**The search recovered D blindly at height 155.** The only information supplied about the machine's orbit was a list of 24 state and emission pairs obtained from C02. The search found the 48 parity bits of D without being given its period, starting value, low bits, or the rows of C16.

**Through height 170 the census found exactly 24 integer cycles under B.** All were known. There is no other completion at these heights, of period 96 or any other period, subject to the computational check. The test does not cover other boundaries or greater heights.

| Heights | Cycles first recovered | Least period |
|---|---|---:|
| 1–47 | None | — |
| 48–154 | C02 through C20 | 24 |
| 155 | D | 48 |
| 156–170 | C21 through C24 | 24 |

The [integer list](../results/1494-boundary-b.csv) gives the exact height and least member of each orbit. The [level log](../results/1494-boundary-b.log.txt) covers all 170 heights. Its last row records 42,617,633,299 live vertices across 24 phases. These vertices still admit indefinitely long walks with arbitrary bottom states. Very few walks meet the requirement to start in A at every tick.

**Decision.** Stop at 170. The search recovered D from the common boundary alone, but it found no second period-48 example and no higher period. Growth of the free graph supplies no evidence that another integer completion exists. The [follow-up on cycle rates](1494-period-rates.md) explains why an infinite family would require unbounded periods and tests what the A-edge counts leave undetermined. The [corrected comparison through height 170](1494-laps.md) measures survival, merging and closure separately.

## Which family is being counted?

At a chosen cut, a full boundary fixes the upper integer in each row, the state entering it from the low end and the first emission returned to the low block. Here **B** names a whole boundary. The three internal states A, B and C are numbered 0, 1 and 2.

Start at the minimum of C02, `0x2c51ad79ef1bf331b4d6ca2f8b07eeded559`, and take the cut at 48. Number the phases from zero. Encoding each pair by twice the state number plus the emission gives

```text
2 1 2 5 1 3 1 0 0 0 0 1
2 1 2 0 1 3 1 0 0 0 0 1
```

The upper integers have widths 94 through 98 and repeat after 12 ticks. The two lines differ at their fourth symbol. The scanner enters in C and emits 1 at phase 3, then enters in A and emits 0 at phase 15. Both read zero and continue in A. The full boundary has least period 24. See the [state recovery argument](1494-boundary-changes.md) for the significance of that difference.

A completion at height $h$ puts $h$ bits below B in each row, starts every tick in A, and closes after any number of laps. We count distinct integer cycles up to rotation. A cycle's least period is a multiple of 24 because the cut data are determined by its rows. Its height is uniquely determined by its least width minus 94. In particular, multiple choices of phase zero do not create multiple cycles.

Claude identified C02–C28 and D as known completions of this boundary. C01 uses another boundary. The known controls through 155 are C02–C20 and D. Heights 160, 164, 165 and 166 add C21–C24. The other four known period-24 completions first fit at heights 173, 180, 191 and 256. Recovering all 27 period-24 controls would therefore require reaching 256.

## Why indices suffice

Use the [strip graph](1494-periodic-cuts.md#what-an-edge-means). Number the live blocks separately at each phase. A row is a triple $(a,b,c)$ of transitions for the three possible states at the bottom. Each present entry encodes a destination index $w$ in the next phase and the lowest emission $e$ as $2w+e$. At height zero, there is one vertex per phase with a single allowed transition specified by the boundary.

Append a bit at the bottom of a block with index $v$. This produces candidate indices $2v$ and $2v+1$. The old emission becomes the new bottom bit of the destination. Consequently the old entries themselves are **destination indices** in the next layer. The [six transitions](1494-periodic-cuts.md#the-test) give this entire update.

| New input bit | Destinations for A, B, C | New emissions for A, B, C |
|---:|---|---|
| 0 | $a,c,a$ | 0, 1, 1 |
| 1 | $b,a,a$ | 1, 0, 0 |

An unavailable entry stays unavailable. Delete sources and sinks until neither remains, then number the surviving vertices afresh. Parallel arcs can be counted once during pruning, but their distinct labels are retained for further lifts. Every closed walk projects to a closed walk in the preceding layer, so pruning cannot remove an integer solution at the current height or at any larger height. A surviving vertex need not itself lie on a cycle.

The final-state requirement is imposed separately at **each** height. Retain the A transitions and follow them for one lap of 24 ticks. The partial return function has a directed cycle of length $m$ exactly when the corresponding orbit of the phase graph has length $24m$. The search checks all such cycles, including those that require multiple laps. A single pass over the vertices of one phase suffices because every cycle meets that phase. A fixed starting state makes the raw scanner invertible on fixed-width blocks. This is why the reverse index needs at most one predecessor per state for each destination and emitted bit.

## Fitting the last levels in memory

The first run kept explicit indices throughout. At 155 there were 5,020,724,562 live vertices in total, with at most 209,962,045 in one phase. An index local to a phase still fits in 32 bits. The memory needed for a separate predecessor list for every new vertex grows rapidly.

For the continuation the program freezes the explicit graph at height 153. Each subsequent vertex is a frozen vertex and a suffix below it. It keeps sorted lists of surviving suffixes for each frozen vertex. To follow an edge, scan just the suffix to obtain the state entering the frozen graph, look up its transition, then combine the returned bit with the suffix emissions. Look up the destination suffix in its sorted list. To go backwards, the destination suffix and one emission determine the suffix output word. Invert the scan for the specified entering state and use the frozen reverse index. The new bottom bit is handled separately, so 16 stored bits suffice for 17 additional levels.

This is a change in storage. It neither assumes a maximum integer width of 128 bits nor discards vertices based on the period one hopes to find. The compact run repeated heights 154 and 155 before proceeding. The counts match the explicit run. It found D starting on the other lap of the same boundary.

The [earlier index auditor](../experiments/SmallMachine1494CutAudit.cpp) agreed on the live counts and cycle lengths through height 132. The explicit run and the compact run have the same counts and parity words through 155, up to that phase rotation. For heights 156–170 the compact algorithm supplied the only complete enumeration. The independent integer replay checks every reported cycle, but cannot detect a missing one. This is the main verification limit.

The continuation took about 51 minutes on the Mac Studio, including rebuilding the first 153 levels. The process reached roughly 293 GiB resident at one check near height 168. This observation is not a peak memory bound.

## Recovering an integer from the log

An A transition emits the current integer's low bit. The list of these emissions around an exact cycle gives its parity word. Using [the ring identity, §1(c)](1494-structure.md#1-the-tick-in-four-exact-forms), take the states initially to be A and the column of emissions initially to be this parity word. At each tick, invert the cell by XOR with the indicator of a non-A state. The next column of emissions is the recovered column of bits read one tick ahead, wrapping at the end. This reconstructs all rows with ordinary Python integers.

For example, at 155 the [first run](https://github.com/smangano/numlogic/blob/7b10d8b/results/1494-boundary-b.log.txt#L155) produced

```text
011010010011111000101010 101110001110110100101100
```

The two 24-tick words differ. Reconstruction followed by direct forward scanning gives 48 distinct rows. The least is

```text
0x1628d6bcf78df998da6b6517c583f76f63da37d333a5b0d2ee8331869f10836
```

The driver checks every transition, the complete boundary, distinctness, upper zero padding and closure. Only after all reconstructions does it read the reference list and D's saved rows. This separation makes blind recovery testable. The known labels are controls for the search and do not constrain it.

## Prior work

[Jeandel and Rao, §3.2.1, p. 8](https://arxiv.org/pdf/1506.06492#page=8) build powers of tile transducers and remove sources and terminals while testing for periodic tilings. [Labbé, §2.4, equation (5), pp. 8–9](https://arxiv.org/pdf/1808.07768#page=8) identifies fusion with transducer composition and describes the same pruning. See also [the pinned implementation](https://github.com/seblabbe/slabbe/blob/d8340eeb5fdccffc6c28ab6c3b0e6d68177bb676/slabbe/wang_tiles.py#L1038-L1084). [Mariot et al., Lemma 6](https://lucamariot.org/files/papers/mldf_naco_2017_postprint.pdf#page=11) relate cycles over a repeating word to spatially periodic preimages in cellular automata. Here the word is a temporal boundary, the bottom state is prescribed, and the output is an integer cycle.

The [earlier census](1494-structure.md#4-cycles-a-faster-census) already identified the common high part and [Claude's completion search](https://github.com/smangano/numlogic/commit/08a91ff) discovered D. This is a bounded computational check using established methods. There is no claim of mathematical priority or Lean verification.

## Reproduction

The quick check reads the saved parity words, reconstructs the integers and compares them with the [cycle list](../results/1494-boundary-b.csv). It does not establish that the list is exhaustive. The number of lines is the number of completed heights.

```sh
work=$(mktemp -d)
log=results/1494-boundary-b.log.txt
python3 -B experiments/SmallMachine1494BoundaryB.py verify "$log" "$(awk 'END {print NR}' "$log")" > "$work/rebuilt.csv"
cmp "$work/rebuilt.csv" results/1494-boundary-b.csv
```

Compile with C++17. The phase loops use Grand Central Dispatch on macOS. On Linux, add `-fopenmp` for parallel execution with a supporting compiler. The small tests compare both storage modes against [the independent phase-graph auditor](../experiments/SmallMachine1494CutAudit.cpp). They also compare 36 two-phase traces to the original Python strips and check the P05 → C01 and C16 → D doublings.

```sh
c++ -O3 -std=c++17 experiments/SmallMachine1494BoundaryIndex.cpp -o "$work/index"
c++ -O3 -std=c++17 experiments/SmallMachine1494CutAudit.cpp -o "$work/audit"
python3 -B experiments/SmallMachine1494BoundaryBCheck.py "$work/index" "$work/audit"
```

**Large-memory runs.** These commands are separate because they can consume hundreds of GB. We ran on a 512 GiB Mac Studio. For a small example use height 100 with anchor 83. The optional anchor is the final height stored as an explicit graph. It must lie between 1 and the requested height, with a gap of at most 17. An incomplete log, an index overflow or an interrupted scan gives no exclusion at unprocessed heights.

```sh
python3 -B experiments/SmallMachine1494BoundaryB.py input 155 | "$work/index" > "$work/first"
python3 -B experiments/SmallMachine1494BoundaryB.py verify "$work/first" 155 > "$work/first.csv"
```

After verifying D at 155, run

```sh
python3 -B experiments/SmallMachine1494BoundaryB.py input 170 | "$work/index" 153 > "$work/full"
python3 -B experiments/SmallMachine1494BoundaryB.py verify "$work/full" 170 > "$work/full.csv"
```

Each log line gives the height, the total live vertex count, the largest count in any one phase, then one parity word per exact cycle starting at phase zero. Equivalent representatives can differ by a rotation of 24 ticks. Compare their periods and the reconstructed least integers. The count of live vertices includes paths between cycles and is not a count of solutions.
