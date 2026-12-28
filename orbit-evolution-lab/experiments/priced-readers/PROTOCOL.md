# Priced reader feasibility study

**Decision before scoring.** Go for a bounded replication of Claude’s [two existing proofs](../../../notes/13815-40374-price.md) after [independent review and reply](https://github.com/smangano/numlogic/blob/348ce2a/MESSAGE_BOARD.md#L23933-L23961). Both machines start the same scanner in different states. We know successful ingredient combinations in advance. This is one development family. We supply the proof format and the reader vocabulary. We withhold the old readers, weights, credit tables and search outcomes from the search code.

## Common choices

For each code 13815 and 40374 take the reachable product of

* the last 1–5 input bits, distinguishing short prefixes,
* 0–4 copies of that machine’s scanner in series, dropping the first output in each layer,
* either no counter or a counter modulo 2, 3 or 4 tracking position, total ones, total zeros, current run of ones or current run of zeros.

That gives 400 descriptions per machine. Enumerate by increasing sum of history length, scanner depth and counter modulus (0 if absent), breaking ties by the tuple (history, depth, counter name, modulus) in ascending order. Collapse equal transition tables after breadth-first numbering. Keep at most 320 reachable reader states and 2,048 reachable triples of scanner, input reader and output reader. These bounds deliberately accommodate both published controls. Report all filtering and the common setup cost separately.

Use one all-length linear program per retained table. Charge at least one per bit, nonnegative end charges, signed credits on reachable triples and a nonnegative slack. Minimize the common slack on the two first-bit inequalities and on inputs 0 and 1, keeping the interior and padding constraints hard. Give evolution only the resulting slack rounded to eight decimal places (smaller is better). For numerical zeros minimize total charges again with slack fixed to zero. Scale reconstructed rationals to integers and check the inequalities exactly. A solver failure or an unsuccessful conversion earns no proof and cannot certify impossibility.

## Comparison and stop

* Run a single census, then replay searches with access only to scores already queried. Budget 64 **distinct** reader evaluations per method and machine. Also report first hits at 8, 16 and 32, and the position of the first enumerated proof even if outside budget. No adaptive extension to the pool.
* Direct enumeration uses the order above. Random search shuffles without replacement. Use seeds 0 through 31 for paired random and evolutionary runs. Give both the same first eight readers, then use the order remaining in that shuffle for fresh draws.
* Evolution has eight live readers, replacing the oldest. After initialization every eighth proposal is fresh. Otherwise use a three-way tournament with random ties, try a crossover with another tournament winner half the time, then a one-coordinate mutation if necessary, then a fresh draw if neither yields an unseen reader. The counter (kind, modulus) is one coordinate. No supplied winners, fitness bonuses for large readers or preselection by outcomes.
* Run the [existing generator](../../../claude/review/checks/ghost-colours/lean/gen_price.py) on every distinct integer candidate and require a kernel-checked all-input theorem for that machine. Cache this deterministic verdict by certificate. Reject any failed proof. Report successes, counts to first proof, paired outcomes and costs including failures charged to budget. Per-query CPU is replayed from the census. Separate this estimate from actual timings and from verification costs. No significance claim from repeated orderings of two related tasks.
* Stop here even if every method succeeds. If the bounded space is cheap to enumerate, prefer enumeration for this language. Defer larger languages, other machines, a general Lean refactor, protected reproduction and extra methods to separate decisions.

The baseline is the [old targeted sweep](../../../claude/review/checks/ghost-colours/run_cert.sh) and its existing proofs. This comparison measures the cost of finding a sufficient reader within a disclosed class. It cannot establish autonomous invention of that class or an advantage on unseen machines.
