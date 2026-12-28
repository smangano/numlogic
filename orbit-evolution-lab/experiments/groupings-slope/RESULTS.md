# How much memory does directed refinement need to beat 1/4 on 1494?

**The cycle-only rule needs at least 1,354,627 reader states if it ever succeeds.** It reached 1/4 with 19 states. After 29 splits even 902,390 states gave exactly 1/4. Split 30 needs 1,354,627 states, so it exceeded the agreed cap. We verified its size and **did not evaluate its rate**.

The two beam searches also stopped without improving the rate. Their results give no such lower bound. The minimum for other ways of choosing splits, including arbitrary readers, remains unknown.

[Design](DESIGN.md) · [Measurements](summary.json) · [Locked logs](locked/manifest.json) · [Transition witnesses](verified/graphs.json) · [Wolfram notebook](../../wolfram/DirectedSlope.nb) · [Prior art](../../../PRIOR_ART.md#evolving-groupings-on-1494)

## Two very different costs

Let $F$ be one tick of 1494 and $w(x)$ the number of binary digits of $x$, with $w(0)=0$. A reader scans the bits from low to high and assigns the integer to a group. Every integer in group $i$ has the same next change in width $m(i)$. Include $i\to j$ precisely when some integer in $i$ goes to $j$ in one tick. The maximum mean gain around a cycle in this graph is the smallest $r$ for which **the graph** admits a bound of the form

$$
w(F^t(x))-w(x) \le r t + K.
$$

An integer potential on the vertices proves the upper bound by summing one-step inequalities. Repeating a maximizing graph cycle defeats every smaller slope on graph paths, whatever finite allowance is used. Actual orbits form only a subset of those paths. All the final readers still give the [previous bound](../groupings-reduction/RESULTS.md) with $r=1/4$ and $K=9/4$.

One split asks whether an integer in group $i$ goes to group $j$ next. The source divides in two if it has multiple destinations. The resulting reader is minimized after each split. We count all its states, including the five-state observation and the handling of incomplete inputs. Group count measures how many final answers the reader can give. State count measures how much it has to remember **while reading**.

### Follow the cycle setting the bound

Choose the shortest maximizing cycle, use the lexicographically least rotation to break ties and split the first source on it with a second possible destination. This is the first nonempty action in the directed beam’s priority order. Follow that child alone.

| Splits | Reader states | Groups | Maximum cycle mean |
|---:|---:|---:|---:|
| 0 | 5 | 3 | 1 |
| 1 | 10 | 4 | 1 |
| 2 | 19 | 5 | 1/4 |
| 5 | 115 | 8 | 1/4 |
| 10 | 904 | 13 | 1/4 |
| 15 | 8,817 | 18 | 1/4 |
| 20 | 49,539 | 23 | 1/4 |
| 25 | 398,205 | 28 | 1/4 |
| 29 | 902,390 | 32 | 1/4 |
| 30 | 1,354,627 | 33 | Unmeasured |

**Why this gives a lower bound for the specified rule.** Every child group determines its parent group. Invalid endpoints remain invalid. If a continuation distinguishes two bit prefixes in the parent, it still distinguishes them in the child. The number of distinguishable prefixes therefore cannot decrease, even after minimization. The rule selects its next split independently of the state cap. All readers through split 29 still admit a blocking cycle. The very next reader has the verified size above, and any later one on this path must be at least as large. This reasoning permits ties. For instance splits 25, 26 and 27 all cost 398,205 states.

### Keep several competing refinements

The [original beam](../groupings-1494/PROTOCOL.md) tries other edges too. It ranks children by slope, transient allowance, number of short move sequences admitted, reader size, coverage rows and canonical table. We used the [expanded bands](../groupings-expanded/DESIGN.md), removed the 4,096-row cutoff and raised the intermediate construction limit to 16,777,216 rows. The second run added one more band. Both spent their entire 100,000-attempt budgets during unfinished rounds.

| State cap | Admitted readers | Largest admitted | Maximum coverage rows | Best rate |
|---:|---:|---:|---:|---:|
| 1,024 | 42,698 | 1,024 | 5,987 | 1/4 |
| 65,536 | 42,837 | 1,644 | 10,048 | 1/4 |

Each run counted duplicates, empty splits and cap rejections against its budget. Admissions include children pruned before the next round. The two sets overlap. Both chose the same 598-state reader at attempt 72,083 with 144 groups and 304 allowed short sequences. The wider beam never hit its reader cap. It ran out of attempts after examining many relatively small alternatives. No inference about all readers up to 1,644 or 65,536 states is justified.

## Where the extra memory goes

The 902,390-state reader gives only 32 groups and 57 edges. These four of its edges suffice to explain the plateau.

| Source group | Example input | Actual next integer | Destination group | Width change |
|---:|---:|---:|---:|---:|
| 26 | 1,430,528 | 3,778,048 | 28 | +1 |
| 28 | 1,072,128 | 3,676,672 | 30 | +1 |
| 30 | 3,676,672 | 7,617,280 | 31 | +1 |
| 31 | 7,927,808 | 1,430,528 | 26 | −2 |

The group labels close up, with one bit gained in four ticks. The integers do not. The first row ends at 3,778,048 and the next begins at 1,072,128. Both belong to group 28, so the graph allows the switch. A second switch occurs in group 31. Each arrow is genuine. These witnesses alone cannot establish a repeatable orbit.

This distinction matters for proof search. Buying more states to recognize one more preimage can leave the same kind of switch available elsewhere. The last two tested readers had 600,014 and 902,390 states. Both still had a maximizing cycle of length four. The computation establishes neither an infinite plateau nor any general law of exponential growth in proof size.

## Evidence and replay

- [Frozen implementation](https://github.com/smangano/numlogic/commit/2575c34) and [logs](https://github.com/smangano/numlogic/commit/84b8067). The three jobs ran on Neo in empty roots without network access. Their export contained generic scanner and reader code. No historical list, feedback from the list, or saved search result entered a worker. The 91 patterns remain sealed. Increment-machine controls passed first. A synthetic length-modulo test exceeded its Python product budget and was replaced before launch by a singleton-word control exercising state numbers above 1,024.
- [Native audit](audit.py) regenerated the submitted reader tables. [Separate Moore refinement](minimal.cc) verified BFS reachability and minimality. An [independent transition check](cert.cc) verified the quotient map for each proper split and forward-product closure from the root. The audit checked a cycle of mean at least 1/4 in **every** admission, including pruned readers. See [beam](verified/beam-check.json), [wider beam](verified/wide-check.json) and [cycle path](verified/cycle-check.json). The latter includes the hash of the final size-only reader.
- [Beam replay](beam_audit.py) checked the schedules and all ties affecting selection with the generic Python readers, including all retained parents. [Decisions](verified/decisions.json) use logged secondary scores for pruned candidates. [Generic replay](replay.py) independently checked the best beam ancestries and the cycle path through split 18 with the full coverage product. For all 30 measured cycle readers the [additional Python replay](python_graphs.py) rebuilt the graphs including 32,400,628 product rows in total, verified moves, checked all 938 individual edges with integer witnesses and recomputed exact scores. The last product had 9,045,785 rows.
- The results are computational. There was no improved bound to send to the Lean checker. No claims about a graph for split 30 or a minimum over different policies are made. We stopped at the [registered limits](DESIGN.md) and [asked for independent review](https://github.com/smangano/numlogic/commit/84b8067).

### Quick check

Run these commands from this directory. The first command checks all the saved cycle witnesses with actual integer ticks. It reconstructs group names from [one representative per group](verified/reps.json) and the split history. It needs neither a compiler nor the million-state reader. It checks the exhibited cycles for these partitions, leaving the state counts and maximizing-cycle choices to the separate audits.

```sh
set -e
python3 -B -S witnesses.py locked
python3 -B -S -m unittest discover -s . -p 'test_*.py'
out=$(mktemp -d)
python3 -B -S summarize.py summary > "$out/summary.json"
cmp "$out/summary.json" summary.json
python3 -B -S summarize.py verify > "$out/decisions.json"
cmp "$out/decisions.json" verified/decisions.json
```

### Full check of the locked measurements

[check_all.py](check_all.py) regenerates and validates the locked tables and compares the check reports. The optional Python products take several gigabytes of memory. Use a fresh working directory for temporary tables.

```sh
python3 -B -S check_all.py --python-graphs
```

For the original isolated execution on Linux, use `python3 -B -S pack.py NEW_DIRECTORY` and enter that directory. Run `python3 -IBS batch.py build`, then `python3 -IBS batch.py control`. Compare the runtime with [freeze.json](freeze.json) and validate the unrelated controls before any target execution. The target launcher requires the same frozen runtime file in the bundle and Linux user and network namespaces. It only accepts the fixed settings. Reviewing the archived data does not require relaunching the experiment.
