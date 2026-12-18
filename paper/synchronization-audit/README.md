# Which synchronization estimate do the smaller-seed comparisons use?

We rebuilt the standard-map synchronization upper bound in Lean 4.35.0. One absolute constant works for every integer displacement and every positive shortcut horizon. A separate theorem identifies the exceptional residues with actual positive pairs that miss a balanced meeting. These are the two facts used in the growing-family and fast-block arguments. The proof supplies an existence statement for the constant. The two-companion lower bound still comes from the written proof of Petojević–Tamura, Theorem 13.49. [Lean bridge](SynchronizationAudit.lean) · [Lower-bound source](https://arxiv.org/html/2611.39424v1#S13.SS15)

## Lean result and reproduction

David Leen's exact-rates release contains a manuscript and TeX source. Its assurance section describes a private Lean development for a distinct adjacent-pair asymptotic. For the all-shifts upper bound we used the Omega Institute's public `trureturing` snapshot `131bffa85f7409708215064b652bafc68b95fcdb`. Its `state_tail` supplies the assumption in `survival_after_burn`, and `exceptional_fraction_eq_survival` identifies the resulting probability with a finite count. We checked the `Balanced` definition and the positive-integer residue bridge. [Leen's assurance section](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.tex) · [State estimate](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/Analytic/PetojevicTamura/Dynamics/OriginalBridge.lean) · [Shift dependence](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/Analytic/PetojevicTamura/Dynamics/UniformCoalescence.lean) · [Residue correspondence](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.lean)

The local declaration `allHorizons` gives, for every signed shift $d$ and $h\ge1$,

$$ f_h(d)\le K\sqrt{\frac{1+24\lceil\log_2(1+|d|)\rceil}{h+1}}.$$

Changing the base of the logarithm and enlarging the absolute constant gives the estimate in Theorem 13.19 for the standard map. The declaration `fixedShift19683` also gives $f_h(19683)\le K'/\sqrt h$ directly for adjacent members of our exact-nine row. Both results quantify over complete binary periods.

The five upstream modules and the local bridge compiled from source. Mathlib was pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679` and used its public compilation cache. We checked the Git revisions of all nine dependencies used by the extracted project. The toolchain's `leanchecker` replayed all six modules against their imports. A second check with `--fresh` replayed every declaration imported or defined by the bridge into an empty kernel environment and exited successfully. The upstream state and positive-pair theorems and all three bridge statements each reported exactly `propext`, `Classical.choice` and `Quot.sound`. [Axiom and kernel replay output](audit-output.txt) · [Lean source](SynchronizationAudit.lean)

With Python 3, curl, Git and Elan on the path, run this from the numlogic root. The script downloads the pinned sources and leaves the output in the temporary directory it prints. The repository's other Collatz modules keep their own Lean 4.29.0 toolchain. [Replay script](replay.py) · [Separate Mazur audit](../mazur-audit/README.md)

```sh
python3 paper/synchronization-audit/replay.py
```

## Matching the theorem to the experiment

Let $T$ halve an even integer and send an odd integer $n$ to $(3n+1)/2$. Start two trajectories at $x$ and $x+c$, with both odd-step counters at zero. Write $f_h(c)$ for the fraction of $x$ modulo $2^h$ for which the endpoints or the odd-step counts still differ after $h$ shortcuts. Once both agree, they agree at every later step.

Petojević and Tamura's canonical map with $(\ell,m)=(2,3)$ is exactly $T$. Their coprimality and negative-drift conditions hold since $\gcd(2,3)=1$ and $3<4$. Their Lemma 13.3 identifies the level of the pair with the difference of the odd counts. At level zero the offset is the actual difference of the endpoints. Thus absorption is exactly the event counted here. Lemma 13.2 shows that adding $2^h u$ to a start adds $3^q u$ to its endpoint after $h$ steps, where $q$ is its odd count. This makes balanced agreement a property of the low $h$ bits and identifies the paper's uniform binary measure with our finite-period fraction. [Map, hypotheses and Lemmas 13.2–13.3](https://arxiv.org/html/2611.39424v1#S13.SS2)

Theorem 13.19 gives one constant $C$ for both signs of $c\ne0$ and all $h\ge1$:

$$f_h(c)\le \min\left(1,C\sqrt{\frac{1+\log(2+|c|)}{h+1}}\right).$$

I checked how displacement and time enter the final proof. A contraction from Lemma 13.5 bounds a moment of the offset coordinate after $N=O(1+\log(2+|c|))$ deterministic shortcuts. The level is a martingale with increments of magnitude at most one, giving expected absolute level at most $\sqrt N$. Lemma 13.18 bounds the truncated time from that level back to zero by $O(\sqrt{Nh})$ in expectation. Equation (13.24) bounds the offset moment on return. Proposition 13.17 then bounds the remaining expected truncated time by $O(\sqrt h)$ after averaging over that offset. Dividing the expected truncated time by $h$ gives the displayed probability. This check traces the deduction using the cited lemmas. Section 13 also credits David Leen with the standard-map case, Theorem 2.11 of *Exact rates in Collatz synchronization*. [Theorem 13.19 and its proof](https://arxiv.org/html/2611.39424v1#S13.SS7) · [Prior standard-map result](https://doi.org/10.5281/zenodo.23268751)

For the fast blocks the argument sums failure probabilities for adjacent shifts. For the smaller companions the common prefix is handled first. On each residue modulo $2^t$ the fallback pair has equal odd counts and a fixed displacement $c$ bounded by $59049\cdot3^t$. The still-free bits enter its endpoint with odd multiplier, hence sample a full period for the remaining $H-t$ comparisons. Applying the theorem separately on each such residue yields $O(\sqrt{(1+t)/(H-t+1)})$ even if a previous test rejected this whole residue. Conditioning on a particular integer or on later behavior would require another argument. [Growing-companion deduction](../../notes/growing-companion-mergers.md)
