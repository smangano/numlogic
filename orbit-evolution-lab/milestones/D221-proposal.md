# D2.21 · Frozen proposals before external verification

The [protocol](D221-protocol.md) specifies the proof rule and search limits. [The complete enumeration](../examples/d2/d221.json) records the sorted fits, challenge cases and both controls. No historical bound, solver or termination theorem enters selection. The designers know the reference proof.

The two winning readers both start in state 0 at residue 1 and state 1 at residue 2. On the upper word, from state 0 a zero stops without charge. Every other step toggles the state. The only differences are the charge and treatment of the end.

| Reader | Charge per continued bit | End | Gain on W |
|---|---|---|---|
| Padded, primary | 1 | Continue with zeros to a stop | 3 |
| Finite, control | The bit itself | Stop immediately | 2 |

For each reader separately, freeze these proof obligations. Let $A$ be the natural inputs with residue 1 or 2 modulo 4. Write $M$ for the reader, $g$ for its gain, $F$ for the tick and $W$ for the D2.20 neutral insertion.

1. Prove $M(W(y))=M(y)+g$ for all $y\in A$, including the empty upper word. Iterate using closure of $A$ to obtain $g k\le M(W^k(y))$.
2. Establish $\forall x\in A\ \exists B\ \forall t\in\mathbb N,\ M(F^t(x))\le B$. Every one of the 144 proposed local comparisons for each reader has a finite counterexample. **This obligation is open at selection.** No replacement by a different measurement.
3. Conclude $k\le \lfloor B/g\rfloor$ whenever $F^t(x)=W^k(y)$ for eligible $x,y$. Use Claude’s induction only after the separate waiting premise is accounted for.

The first step uses a supplied derivation. Residue 1 moves to 2 and contributes 011, read right to left. Residue 2 moves to 1 and contributes 101. The inserted digits lead back to the original state, paying the stated gain. If the upper word is empty, the omitted leading zero costs nothing in the finite reader. The padded reader pays for it. Score bounds must be proved separately for both frozen readers.
