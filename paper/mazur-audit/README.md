# Reproducing the two Mazur density proofs

**Both pinned proofs passed a fresh source rebuild on 13 December 2026.** Lean checked the four target-one declarations, the three fixed-target declarations, and three theorems connecting those results to this repository. All ten depend on precisely `propext`, `Classical.choice` and `Quot.sound`. A proof placeholder or additional project axiom would appear in that list. The local fixed-target hypothesis is now discharged for the exact-nine density criterion. The remaining question is whether its density-one premise holds. [Recorded axiom output](audit-output.txt) · [Statement bridge](StatementBridge.lean)

A second pass with the toolchain’s `leanchecker` replayed the declarations from all 397 rebuilt modules against their imports. It exited successfully. This uses the Lean kernel and the same pinned third-party libraries.

The audit covers Mazur’s two inputs. Our estimates on blocks of fast seeds also use a synchronization theorem of Leen or Petojević–Tamura. A [subsequent Lean audit](../synchronization-audit/README.md) checks the standard-map upper bound used in the block argument.

## What the two statements count

The target-one theorem supplies a fixed rational $c>0$ and a cutoff $X_0$. For every natural $X\ge X_0$, at least $cX$ distinct positive integers $n<X$ reach 1 by ordinary step $(523/50)\ln n$. An ordinary odd step sends $n$ to $3n+1$. A witness may use zero steps, so $n=1$ qualifies. Existence of a hit by the deadline is equivalent to the first hit satisfying the deadline. The positive constant is a separate Lean theorem. Our fast-entry argument uses this estimate below a cutoff and then proves its own estimate on a dyadic interval. [Mazur's pinned theorem](https://www.proofatlas.ai/sources/positive-density-log-time-collatz/commits/830b9d3f38f2a8da8cd921bf6a9310dd69336fd0/CollatzPositiveDensity.lean) · [Use in our fast-entry proof](../../notes/fast-entry-residue-classes.md#a-proof-from-two-preprint-estimates)

The fixed-target theorem counts the distinct positive $n<X$ that reach a prescribed $a>0$ with $3\nmid a$ at any ordinary time. Its positive constant $c$ and cutoff may depend on $a$, including when the eventual fate of $a$ is unknown. Our Lean development expresses positive lower density by an integer $D>0$ with $X\le D\cdot\mathrm{count}(X)$ eventually. Choose any natural $D\ge1/c$. Then $X\le DcX\le D\cdot\mathrm{count}(X)$. The statement about convergence in $511\bmod1024$ uses this fixed-target estimate. [Fixed-target release](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) · [Local hypothesis](../../lean/CollatzReentryDensity.lean) · [Lean comparison of both statements](StatementBridge.lean)

## Source identity and reproduction

| Source | Version | SHA-256 of the downloaded ZIP |
|---|---|---|
| [Target-one source](https://www.proofatlas.ai/papers/positive-density-log-time-collatz/positive-density-log-time-collatz-v2.1-source.zip) | v2.1, revision `830b9d3f38f2a8da8cd921bf6a9310dd69336fd0` | `23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f` |
| [Fixed-target supplement](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/positive-lower-density-collatz-predecessors-v1.1-source.zip) | v1.1 supplement to manuscript v1.0 | `55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3` |

The releases pin Lean `v4.30.0-rc2` and Mathlib `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. We used the released Lean compiler and the published Mathlib cache. We checked the Git revisions of all nine external packages against the manifest. Those external libraries are the trust boundary for this source rebuild. The two Mazur roots share 377 files with identical bytes. The target-one root imports 386 first-party modules including itself, and the fixed-target root imports 388. Their union has 397. The four publisher verification files are additional to this count.

From the repository root, with Bash, Python 3, Elan, Lake, curl and unzip available, the following commands recreate the setup in a fresh temporary directory. The two SHA-256 values above refer to the ZIP files themselves.

```sh
set -eu
repo=$(pwd)
audit=$(mktemp -d)
cd "$audit"
curl -fsSL -o unit.zip https://www.proofatlas.ai/papers/positive-density-log-time-collatz/positive-density-log-time-collatz-v2.1-source.zip
curl -fsSL -o fixed.zip https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/positive-lower-density-collatz-predecessors-v1.1-source.zip
shasum -a 256 -c <<'HASHES'
23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f  unit.zip
55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3  fixed.zip
HASHES
unzip -q unit.zip -d unit
unzip -q fixed.zip -d fixed
base="$audit/unit/positive-density-log-time-collatz"
python3 "$base/scripts/verify-sources.py"
python3 "$audit/fixed/collatz-predecessor-density/scripts/assemble.py" \
  --baseline-zip "$audit/unit.zip" --output "$audit/assembled"
python3 "$audit/assembled/scripts/verify-assembly.py"
(cd "$base" && lake exe cache get)
python3 "$repo/paper/mazur-audit/assemble-replay.py" "$base" "$audit/assembled" "$audit/combined"
cd "$audit/combined"
LEAN_NUM_THREADS=2 lake --no-cache --rehash build +CollatzPositiveDensity:olean +CollatzPredecessorDensity:olean
LEAN_NUM_THREADS=4 lake env leanchecker -v Erdos1135 FormalConjectures CollatzPositiveDensity CollatzPredecessorDensity
lake env lean Verification/Statements.lean
lake env lean Verification/Axioms.lean
lake env lean Verification/ReleaseAudit.lean
mkdir -p evidence
lake env lean Verification/Dependencies.lean
lake env bash "$repo/paper/mazur-audit/check-local.sh"
```

The assembly helper compares the shared source bytes, dependency manifests and toolchains. It creates a new Lake project with both released roots and an empty project build directory. Only the third-party package directory is shared. The local statement check recompiles the five numlogic modules it needs using the upstream Lean version. The repository's ordinary Std-only build remains available under Lean 4.29.
