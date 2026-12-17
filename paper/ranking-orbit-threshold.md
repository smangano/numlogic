# The quadratic threshold survives on actual Collatz orbits

*17 December 2026. [Main Lean theorem](heads434/OrbitCounter.lean) · [Reader](heads434/OrbitReader.lean) · [Example calculation](check-orbit-marker.py)*

**Can a linear number of high ones force every small ranking to reject a pair, provided the two numbers really occur on the same Collatz orbit? No.** There are genuine orbit pairs for which even a quadratic number of high ones is insufficient. The arithmetic of the orbit lets us put a specific pattern where the ranking can use it.

This is a limitation on a proposed proof of the [coverage depth bound](ranking-depth.md). It does not give an orbit that grows forever.

## What it means to append ones

We use the shortcut map $T$, which halves an even number and takes an odd number $x$ to $(3x+1)/2$. Four odd steps and one even step give a small example.

```text
684783 → 1027175 → 1540763 → 2311145 → 3466718 → 1733359

  684783     10100111001011101111
 1733359    110100111001011101111
            ↑
            one new high bit
```

Every original bit is still in its old position. If $x$ has $m$ bits, adding $e$ ones on the high side gives $y=x+(2^e-1)2^m$. The example illustrates this operation. The theorem also imposes a divisibility requirement on $e$ that can make the actual witnesses extremely large.

A ranking is a strict transitive, well-founded comparison $R$. Acceptance of $(x,y)$ means $y$ ranks below $x$. A finite reader scans the two binary inputs from low bits to high bits, with independent heads and nondeterministic choices. Let $Q$ be its state budget and $L_Q=\operatorname{lcm}(1,\ldots,Q)$.

When $e>0$ is divisible by $L_Q$, the [general rejection theorem](heads434/TailReject.lean) guarantees rejection if the seed has at least $2Q^2$ leading ones. The proposed improvement was to replace $2Q^2$ by $CQ$ for some fixed $C$ when $y$ is an actual later iterate.

## What Lean proves

Choose any $n\ge2$. One fixed reader and its target run have sizes

$$
Q=9n+22,\qquad a=n(n+1).
$$

The [actual orbit theorem](heads434/OrbitCounter.lean) gives all of the following together.

* The reader realizes a valid ranking. Each descending chain has at most two edges.
* We can select arbitrarily large $e$ and a positive $s$, both divisible by $L_Q$. Then we can choose any lower cutoff on the orbit.
* Some seed $x$ stays above the cutoff through tick $s+e$. It begins with **exactly** $a$ ones in ordinary binary notation. The next bit is zero.
* After $s$ odd steps followed by $e$ halvings the endpoint $y$ is exactly $x$ with $e$ high ones appended. The reader accepts $(x,y)$.

Since $a/Q^2\to1/81$, these examples eventually exceed every linear threshold. The theorem `no_linear_threshold` gives a finite inequality too. For any slope $C$ and minimum budget, it supplies a larger budget with $CQ<a-3$ and $Q^2\le100(a-3)$. The subtraction of three ensures that even the stricter near-power test used in the earlier proof holds at that precision.

The result also holds **between** the budgets of the form $9n+22$. For every $Q\ge300$, [`quadratic_for_every_budget`](heads434/OrbitCounter.lean) takes $n=\lfloor(Q-22)/9\rfloor$ and uses the full modulus $L_Q$. That modulus is still divisible by $n+1$. Write $A(Q)$ for the least run length from which rejection is guaranteed on every such orbit pair for every reader of at most $Q$ states. Combining this example with the general upper bound yields

$$
\frac{Q^2}{100}<A(Q)\le 2Q^2\qquad(Q\ge300).
$$

This settles the **order of the universal rejection threshold**. The constants may admit improvement.

## How the orbit carries a chosen pattern

Here is the key [more general theorem](heads434/OrbitPrefix.lean). Prescribe **any** nonempty high-bit pattern starting with one, and a positive modulus $D$. There are arbitrarily large seeds beginning with the pattern for which a later iterate appends ones. Both the number of odd steps and the number of appended ones can be made multiples of $D$. We choose the pattern and modulus. The proof supplies the run lengths and the rest of the seed.

Let $H$ be the integer spelled by the pattern, $h$ its length and $N=2^h$. Write $v=2^e$. [Choose the run lengths](heads434/OrbitRatio.lean) so $v>8N$ and

$$
\frac{4N}{4H+3}
<
\frac{3^s}{2^{s+2e}}
<
\frac{4N}{4H+1}.
$$

Both endpoints exceed one since $H<N$. Start with an aligned ratio sufficiently close to one from above, then multiply by this ratio until first crossing the lower endpoint. The small step keeps the product below the upper endpoint. The proof uses integer inequalities throughout.

Now set $K=3^s-2^{s+e}$, a positive odd number. Since two is invertible modulo $K$, there are arbitrarily large $w$ and positive $z$ with

$$
Kz+1=2^{e+h+w}.
$$

Take $x=2^s(v-1)z-1$. An odd step multiplies the current value plus one by $3/2$. The first $s$ steps therefore reach $3^s(v-1)z-1$. The equation for $Kz$ gives

$$
3^s(v-1)z-1=v\bigl(x+(v-1)2^{h+w}\bigr).
$$

The next $e$ halvings are exact. The [width estimate](heads434/OrbitWindow.lean) puts $H2^w\le x<(H+1)2^w$. Thus $x$ has exactly $h+w$ digits, its high pattern is $H$, and the displayed identity appends exactly $e$ ones.

**Changing the seed cannot always help.** For these selected $s,e$, the pattern is [forced](heads434/OrbitForced.lean) whenever a seed of width at least $h$ satisfies the same run equations and the exact append condition. To see why, write $x+1=2^s u$ and $3^s u=2^e y+1$. Substituting for $y$ forces $Ku=(v-1)(2^{e+h+w}-1)$. The same width estimate applies. This claim concerns those equations and those selected times.

## How the reader uses the pattern

From here on, write each word **low bit first**, the order in which the reader sees it. Put $W=1^n0$ and prescribe the high portion $00W^n1^a$ in reading order. For $n=2$ the two tapes look like this.

```text
                    marker   two blocks       high ones
seed           Z      00       110 110        111111
endpoint       Z      00       110 110        111111  1…1
                                                       e new ones
```

The orbit construction supplies $Z$. The last occurrence of `00` lets the reader ignore it. Count the zeros after this marker, using the entire word if no marker occurs. A word is **active** when this count is $n$.

The reader takes one of two paths.

1. Accept any pair going from an active word to an inactive one.
2. On the first tape, stop immediately after a guessed last zero and check that the portion read is active. On the second tape, skip through a guessed `00`. Match the remaining first-tape ones against complete $W$ blocks on the second tape, consuming one digit from each per step. The remaining second-tape digits must be a run of ones of length
   $$
   b=1+c(n+1)+d(n+2),\qquad c,d\ge0.
   $$

Acceptance requires both tapes to be exhausted. In the second path, no further `00` is possible after the guessed marker. If both words are active, there must be exactly $n$ complete blocks. Therefore the first word has exactly $a$ high ones.

The allowed second lengths skip $a$. Indeed, reducing the formula for $b=a$ modulo $n+1$ would force $d\ge n$, which makes the length too large. But if $e=(n+1)m>0$, then

$$
a+e=1+(m-1)(n+1)+n(n+2).
$$

The orbit pair passes the test. An active-to-active edge cannot be followed by another such edge. Inactive words have no outgoing edges, and the first path supplies every two-edge shortcut. This proves well-foundedness and transitivity. The [reader proof](heads434/OrbitReader.lean) checks both properties and constructs the finite machine, including all its phase changes.

| Component | States |
|---|---:|
| [Active and inactive scans](heads434/OrbitScan.lean) on path 1 | $4(n+2)$ |
| [First-tape scan](heads434/OrbitScan.lean) on path 2 | $2(n+2)$ |
| [Find the marker](heads434/OrbitSkip.lean) | $3$ |
| [Match the blocks and check the final length](heads434/OrbitSuffix.lean) | $3n+6$ |
| [Combine the paths](heads434/OrbitCost.lean) | $1$ |
| **Total** | **$9n+22$** |

## What remains open

The result distinguishes two questions with different choices of time.

* **Must every sufficiently long aligned extension on an actual orbit defeat every small reader?** A linear threshold fails. We proved that even all sufficiently wide solutions at some selected run lengths are accepted by one reader.
* **Can we choose other run lengths to produce a common miss by depth $2^{O(Q)}$?** This remains open. The counterexample gives no lower bound of that order on the time required for a common miss. A single accepted pair cannot certify coverage of all other pairs.

The [earlier shared-word example](ranking-tail-threshold.md) used the classical two-generator Frobenius gap. Here the additional ingredient is the ability to prescribe a high pattern **and** return to every original bit on the same orbit. For broader context on leading digits of Collatz iterates, [Lagarias and Soundararajan](https://arxiv.org/abs/math/0509175) study approximate Benford behavior for most seeds. Our assertion is an existence theorem with an exact relation between two iterates. We make no priority claim.

## Verification

```sh
python3 paper/check-head-transfer.py --finite-cover
python3 -B paper/check-orbit-marker.py
```

The standalone Lean verification covers the full counterexample, including the reader budget. The separate [integer calculation](check-orbit-marker.py) runs the five-step example and gives certified choices of $s,e$ for $n=2$ and $n=22$. For the latter, $Q=220$ and $a=506$. The tick count has 491 decimal digits. For $n=2$ it certifies $s=36208243851827849074647106490910952800$ and $e=10590232435143323518829124933169888800$. These are choices of run lengths for the illustrated marker. The script bounds logarithms by summing a series with explicit rounding and remainder bounds. It checks the run-length inequalities without constructing the enormous seeds or simulating those long orbits.
