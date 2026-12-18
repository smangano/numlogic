# Comparing an orbit with a scaled copy

At the boundary between aligned Collatz gap pairs, use the coordinate $w=(x+5)/2$ for the odd input $x$. The two allowed gap orders have equations $8w'=9w+d$ with $d=0$ for $(1,2)$ and $d=1$ for $(2,1)$. Allow all eight rounding digits for a moment. This gives a total map on ordinary nonnegative integers,

$$F(w)=\lceil 9w/8\rceil,\qquad d(w)=8F(w)-9w\in\{0,\ldots,7\}.$$

Write $\lambda=9/8$. A physical aligned path starts at $w\ge3$ and continues for as long as $d$ belongs to $\{0,1\}$. Positive starts 1 and 2 already fail the first step. This is an instance of the restricted ceiling maps studied by Dubickas and Mossinghoff. Their Proposition 3.2 proves termination for a single permitted residue. Below we use that elementary divisibility mechanism to bound a different quantity, the error in scaling the full orbit. [Exact Collatz coordinate](../lean/CollatzBalancedPairs.lean) · [Dubickas and Mossinghoff, §§1 and 3](https://doi.org/10.1090/S0025-5718-09-02211-X)

## A finite comparison that remembers an exit

Fix an integer scale $m\ge1$. Write $u_i=F^i(w)$, $v_i=F^i(mw)$ and $D_i=m u_i-v_i$. The identity

$$mF(u)-F(mu)=\lfloor m d(u)/8\rfloor$$

follows by rounding $mF(u)-m d(u)/8$ upward. In fact $v_i=m u_i-D_i$ gives the exact update

$$D_{i+1}=\left\lfloor\frac{9D_i+m d(u_i)}8\right\rfloor
=D_i+\left\lfloor\frac{D_i+m d(u_i)}8\right\rfloor.$$

It follows by induction from $D_0=0$ that

$$D_{i+1}\ge D_i+\lfloor m d(u_i)/8\rfloor,\qquad
D_{i+1}-7\ge\lambda(D_i-7).$$

At scale seven a digit 0 or 1 preserves exact equality if the copies still agree up to scaling. Each digit 2 through 7 increases the discrepancy by at least one. Consequently $F^k(7w)=7F^k(w)$ **exactly when the original orbit passes all $k$ pair tests**. The discrepancy remembers every departure even if allowed digits occur later.

There is an exact restriction on two candidate seeds. Both $w$ and $7w$ survive $k$ tests if and only if $8^k\mid w$. While the original digits are allowed, the digit in the scaled orbit is seven times the original digit. The only common possibility is zero at every step. A run of $k$ zeros is equivalent to $8^k\mid w$ since 8 and 9 are coprime. For example $w=7$ and $49$ cannot both survive their first pair. In the full orbits from these seeds the values through clock four are $(7,8,9,11,13)$ and $(49,56,63,71,80)$. The discrepancies are $0,0,0,6,11$. [Finite comparison and joint survival in Lean](../lean/CollatzPairScale.lean)

## A real-valued test with a finite certificate

Define the normalized growth of the unrestricted orbit by

$$A(w)=\lim_{i\to\infty}\lambda^{-i}F^i(w),\qquad \Delta_m(w)=m A(w)-A(mw).$$

The successive increments in the normalized orbit are $d(u_i)/(8\lambda^{i+1})$. Summing the bounding geometric series gives $w\le A(w)\le w+7$ and $A(F(w))=\lambda A(w)$. It follows that $\Delta_m(w)=\lim\lambda^{-i}D_i\ge0$. At any finite time $i$,

$$\lambda^{-i}(D_i-7)\le\Delta_m(w)\le\lambda^{-i}(D_i+7m).$$

In particular $\Delta_m(w)>0$ **if and only if** some integer discrepancy reaches eight. One direction uses the lower bound. For the other, a positive normalized limit forces $D_i$ to become unbounded. For the example $w=7$, the fourth step alone proves $\Delta_7(7)\ge4(8/9)^4$.

**Pointwise equivalence.** For each positive integer $w$, $\Delta_7(w)=0$ exactly when **that very seed** stays in the aligned-pair rule forever. For a surviving seed, $D_i=0$ throughout. In the other direction, the first digit at least two makes $D_i\ge1$. From then on, every digit at least one increases $D$ by at least one, by the exact update. A positive integer orbit has infinitely many nonzero digits. A positive state at the start of an all-zero tail would be divisible by every $8^j$. The discrepancy therefore reaches eight and witnesses strict separation. Lean checks the integer equivalence and unboundedness after a single failed step. The passage to the real limit uses the displayed error bound. [Finite threshold theorem](../lean/CollatzPairScale.lean)

## How close the comparison gets unconditionally

**Scale eight always separates.** A positive integer orbit has infinitely many nonzero digits. Otherwise a positive integer at the start of an all-zero tail would be divisible by every $8^j$. At $m=8$, every nonzero digit permanently adds at least one to $D$. Thus $\Delta_8(w)>0$ for every $w\ge1$. At $m=7$, the newly invisible digit is exactly 1, the second pair choice.

There is a quantitative bound even on the hard scale **across two related seeds**. The identities for the growth constants give

$$7\Delta_7(w)+\Delta_7(7w)=\Delta_{49}(w).$$

At scale 49 each nonzero digit adds at least six. After the second such digit the discrepancy is at least twelve, so the two terms on the left cannot both vanish. More precisely, put $a=\log_8\lambda$ and $\beta_j=(1+a)^j-1$. Then

$$\Delta_8(w)\ge[8(w+7)]^{-\beta_8},\qquad
7\Delta_7(w)+\Delta_7(7w)\ge5[8(w+7)]^{-\beta_2}.$$

To prove the bounds, let $s_j$ be the time just after the $j$th nonzero digit and $s_0=0$. A run of $L$ zeros starting at time $i$ gives $8^L\mid u_i$ and $u_i\le\lambda^i(w+7)$. Hence $L\le\log_8(w+7)+ai$. Including the next nonzero step gives $s_{j+1}\le(1+a)s_j+1+\log_8(w+7)$. Summing this inequality gives $\lambda^{-s_j}\ge[8(w+7)]^{-\beta_j}$. Use $D_{s_8}\ge8$ at scale eight and $D_{s_2}\ge12$ at scale 49 in the finite certificate.

**Limitation.** A positive lower bound independent of the seed fails even at scale eight. Taking $w=8^k$ gives exact agreement at every scale for the first $k$ steps, so $\Delta_m(8^k)\le7m(8/9)^k$. A pointwise strict inequality at scale seven remains possible. A proof using this comparison must still force a positive contribution at $w$ even when the whole guaranteed separation could occur at $7w$.

## What a survivor would look like on a graph

The function $A$ is nondecreasing since $F$ is increasing. **Seven consecutive inputs have the same growth constant, ending at $w\ge7$, exactly when $w$ survives forever. Eight consecutive inputs can never have the same growth constant.**

To see why, put $G_i=F^i(w)-F^i(w-h)$ for $h=6$ or $7$. The same rounding calculation gives $G_{i+1}=G_i+\lfloor(G_i+d(u_i))/8\rfloor$, starting at $G_0=h$. From six, the gap stays six as long as the upper orbit uses digits 0 and 1. Its first forbidden digit increases the gap to at least seven. The next nonzero digit increases it to at least eight. From eight the normalized difference has a strictly positive limit by $G_{i+1}-7\ge\lambda(G_i-7)$. Starting at seven only one nonzero digit is required. Thus six consecutive *differences* of $A$ could all vanish only on a surviving upper orbit. Their actual occurrence is open. Akiyama, Marsault and Sakarovitch study neighboring bottom words and intervals of represented real values in rational-base trees. Their theorem on the closure of the set of spans concerns a different quantifier than occurrence of these six simultaneous equalities. [On subtrees of the representation tree, Theorems I and II](https://dmtcs.episciences.org/en/articles/4331/download)

## Three copies and a change of width

The reason scale seven sees exactly the pair rule has another interpretation: $7=1+2+4$. Let $S_k$ be the residues modulo $8^k$ that pass $k$ aligned-pair steps, including the zero residue. Every residue $N$ modulo $8^k$ has a **unique ordered decomposition**

$$N\equiv u+2v+4z\pmod{8^k},\qquad u,v,z\in S_k.$$

Iterate the total map from $N$. Split each of its first $k$ rounding digits into three ordinary binary digits. Each of the three resulting binary label words identifies one allowed starting residue. Their weighted sum follows the original rounding equations, so it gives back $N$ modulo $8^k$. Conversely the rounding digits of $N$ uniquely recover each label word. Increasing the width preserves all three previous residues on reduction. Thus three copies of the restricted Boolean machine encode the entire unrestricted machine at every width. Setting all three copies equal gives the finite scale-seven test.

For $N=1$ and $k=1$, the rounding digit is 7. All three first labels are 1, so all three representatives are 7 modulo eight. Their weighted sum is 49, congruent to 1. This shows exactly where passage to a fixed positive integer can fail: decomposition modulo every power of eight does not ensure decomposition of the original integer as an ordinary sum of three nonnegative surviving seeds. [Existence, uniqueness, and restriction in Lean](../lean/CollatzPairBitPlanes.lean)
