# Independence for nearby machines

These constructions use a Rosser sentence $R$ for Peano arithmetic (PA). A code $p$ is bad when it proves $R$ and no $q\le p$ proves its negation. Each test is finite. Under consistency, there are no bad codes, yet PA can neither prove nor refute the universal claim. The [research note](../output/pdf/pa-machines.pdf) explains how to make termination equivalent to that claim.

| Construction | What it preserves | What changes |
| --- | --- | --- |
| [One-unit changes](../lean/CollatzUnitGuard.lean) | Every even step, the $1,2$ cycle and the ordinary map on a density-one set | Some odd steps use $(3n-1)/2$. The next-bit parity split fails at 5 and 7. |
| [Parity refinement](../lean/CollatzDyadicGuard.lean) | Every even step, every parity split, and the original map on 13 of 16 classes under consistency | Three classes change in the terminating baseline. An activated check would create an explicit nontrivial cycle. |
| [Fixed affine table](../lean/CollatzSparseMachine.lean) | Every even step, the $1,2$ cycle and agreement outside a set of residue classes of arbitrarily small positive density | Each desired tolerance uses its own finite table. The exceptional classes can simulate a register program. |

The one-unit program looks ahead twice the input bit length $\ell(n)$. With no bad codes it reaches 1 in at most $2n\ell(n)$ steps. For $w\ge2$, verifying the codes through $3w$ suffices for all positive inputs below $2^w$. Termination of the single input $2^w-1$ rules out bad codes through $w$. The same independence argument applies to the universal 7/13 return even with the deadline $26n\ell(n)+2$.

Two limits explain why the examples differ. Agreement on a density-one set forces exact equality for any fixed finite affine table, and for any map whose low output bits are locally determined by finitely many low input bits. Also, an output change of at most one cannot preserve all the first parity splits with the same output parities at 0 and 1.

**Verification boundary.** [Lean](../lean/CollatzIndependence.lean) checks the dynamics, counts, rigidity statements and the reduction from a register program satisfying an explicit restart specification. The [Rosser argument](../lean/CollatzRosser.lean) works with abstract sentence codes, a proof checker, arithmetic rules and a diagonal fixed point. The PA instantiation, internal PA proofs of the reductions, and compilation of the proof checker into a concrete register program are paper arguments. The original two-branch Collatz conjecture remains open. The results do not establish its independence.
