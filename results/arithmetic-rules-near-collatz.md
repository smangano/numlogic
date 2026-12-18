# Arithmetic rules near Collatz

With exact halving and $F(1)=2$, suppose that adding $2^t$ to any input flips its parity at time $t$. Of the five maps satisfying this condition and $|F(n)-T(n)|\le2$, three have explicit cycles disjoint from 1. The candidates left are $T$ and the map $G$ using $(3n+5)/2$ for $n\equiv3\bmod4$ and $T$ elsewhere. The [finite scan](../experiments/CollatzNearbyChecks.py) checked descent of $G$ through one million inputs. Neither universal convergence nor independence is established for either map.

Two families isolate what can go wrong when extending a Boolean machine to more bits.

- The [parity window](../lean/CollatzParityBudget.lean) uses $T(n)-1$ when no prefix within $w$ shortcuts passes the $7/13$ test. For $w\ge2$ every positive input reaches 1 within $(n-1)w$ steps. The edited sets decrease with width. Their intersection is empty exactly if Collatz is true.
- The [arithmetic truncation](../lean/CollatzNaturalApprox.lean) keeps full binary refinement, matches arbitrarily many ordinary trajectories through any prescribed finite time and can change an arbitrarily small fraction of residue classes. Every width $10\bmod21$ has a five-cycle. At width 10 it is $667\to1001\to1502\to751\to1127\to667$.

For ordinary Collatz, Section 2 gives a proof-theoretic criterion. PA plus all true $\Pi^0_1$ sentences proves Collatz exactly when some algorithm provably total in PA supplies a sufficient $7/13$ window for every bit width. Correctness of that bound need only hold in the standard integers. Ruling out every such bound would give a stronger obstruction than PA unprovability alone.

Section 4 of the [note](../output/pdf/nearby-tables.pdf) proves an existence result for a broader class. Convergence is $\Pi^0_2$-complete for finite tables with exact halving, strictly increasing odd steps and arbitrarily small exceptional density. In the one-part-per-million specialization, $0\le T(n)-F(n)\le10^{-6}n$ for every input and the rules agree through $10^6$. Some true cases are independent even of PA plus all true $\Pi^0_1$ sentences. **The compiler and independence argument are paper proofs.** They use general computation on odd multiples of three. No particular independent table is enumerated. The Lean files check the arithmetic families and restrictions on this simulation.
