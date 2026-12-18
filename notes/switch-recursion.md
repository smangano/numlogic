# Programming parity words with three inserted bits

15 December 2026

## What the rule does

Pick a binary word $w$ of length $m$. At any odd width $k=2r+1$ with

$$r\ge 4+10(2^{m+1}-1),$$

the [two-tick low graph](switch-zero.md) admits a legal walk from
zero to a point where the next input parities read **1110 followed
by $w$**. The same width works for every word of length $m$. Only the
position of the third inserted bit and the time we begin observing
depend on the word. [Lean checks this theorem](../lean/SmallMachinePlace.lean)
as `universal`.

This addresses a local question in the [approach to the positive
loop](switch-approach.md). We can arrange any number of repetitions
of its parity pattern. The construction does **not** reach the loop
by matching all the bits. For a prescribed number of copies we can
even guarantee the next tick breaks the pattern. The supporting path
costs more in weight than the copies earn.

### Example at width 155

Here $r=77$. Each control applies to a pair of ticks. Number the
controls from zero. In the first 77 controls put ones at 0, 2 and $h$,
with all other controls zero. Then use $h$ zero controls. From this
point onward set every control to one and observe the input parities.

| Requested word | Index $s$ | Position $h$ | Residue mod 64 at observation | Observed |
|:---:|---:|---:|---:|:---:|
| 00 | 7 | 73 | 23 | 111000 |
| 01 | 5 | 53 | 55 | 111001 |
| 10 | 4 | 43 | 7 | 111010 |
| 11 | 6 | 63 | 39 | 111011 |

For example, in the second row the third one is control 53. Begin
observing after $77+53=130$ pairs. Six bits suffice for six parities.
Starting with the representative 55 gives
$55,83,125,188,94,47$, with parities 111001.

## The recursion

Define $X_s=1+6\cdot59049^s$ and start at $s=1$. Read $w$ from left
to right. To append its bit at zero-based position $i$, consider

$$a=s+2^i,\qquad b=s+2^{i+1}.$$

Compute the input parity at tick $i+4$ of ordinary shortcut Collatz
starting at $X_a$. If this is the requested bit, replace $s$ by $a$.
Otherwise replace it by $b$. Only $X_a\bmod 2^{i+5}$ is needed. At
the end put $h=3+10s$. The calculation uses no graph search.

For the example $w=01$ the first candidates are 2 and 3. Index 3
supplies the requested zero. The next candidates are 5 and 7. Index
5 supplies the requested one.

**Why the choice always works.** Write $v_2$ for the number of factors
of two in a nonzero integer. Since $59049=3^{10}$ and
$59049-1=8\cdot7381$, repeated squaring gives

$$v_2(59049^{2^i}-1)=i+3.$$

Each squaring multiplies the difference from one by a number congruent
to 2 modulo 4. Thus $X_a-X_s$ has exactly $i+4$ factors of two, and
$X_b-X_s$ has exactly $i+5$. Two inputs differing by an odd multiple
of $2^d$ give the same first $d$ parities and then opposite parities.
Indeed, each step on a common branch removes one factor of two from
the difference and multiplies it by an odd number.

Consequently both choices preserve the first $i+4$ parities and they
disagree at the next one. All $X_s$ are 7 modulo 16, giving the first
four parities 1110. Reduction and control in the low graph leave the
first $k$ parities unchanged, since doubling a tick removes the
control modulo $2^k$. [Lean checks the choice and its effect on the
actual graph](../lean/SmallMachineProgram.lean).

The final $s$ satisfies $2^m\le s<2^{m+1}$. Distinct requested words
need different indices because the subsequent controls are identical.
Thus the recursion uses every index in that range exactly once. This
counting consequence is on paper. With just one position chosen from
$r$ possibilities and a fixed rule after that choice, at most $r$
words can be distinguished. Exponential width in $m$ is therefore
unavoidable for this way of encoding **all** words. A single special
family such as repeated 1110 need not obey that counting bound.

## Why the programmed point is reachable

Each initial pair reads two even inputs and sends $L$ to $(L+aQ)/4$,
where $a$ is its control and $Q=2^k$. After $r$ pairs the three
ones give

$$2(1+4^2+4^h)=34+2\cdot4^h.$$

Here $h<r$ by the width assumption. Under zero controls, the next
five pairs follow the small path
$34\to26\to20\to5\to4\to1$ with an added term. These ten ticks
have three odd inputs. At the end of the five pairs the added term
has become $2\cdot27\cdot4^{h-5}$. Each remaining pair reads 10
and multiplies the added term by $3/4$. After $h$ pairs in total
we are at

$$1+2\cdot3^{h-2}=1+6\cdot59049^s=X_s.$$

[Lean verifies the guard and the intermediate bounds](../lean/SmallMachineLaunch.lean).
The path from zero to $X_s$ has weight $-r-2$, independently of $s$.
The subsequent constant control 1 is always legal.

## How far does this get toward the target?

At $k=5+10j$ the target $A_k=(3\cdot2^k-19)/11$ has a loop with
parities 1110 and weight $+1$. A specialized recursion gives exact
control over the first disagreement with this loop. Set
$G(s)=5+11\cdot59049^s$. Start with $s_0=1$. To get $s_{i+1}$ set
$t=s_i+2^i$. Use $t$ if bit $i+4$ of $G(t)$ is one, otherwise use
$t+2^{i+1}$. The same squaring argument gives

$$v_2(G(s_i))=i+3,\qquad v_2(11X_{s_i}+19)=i+4.$$

At width $k=5+20s_i$ a shorter route from 1 uses one control 1
followed by $r-1$ zeros and arrives at $X_{s_i}$. This width is in
the target family. [Lean proves](../lean/SmallMachineRecursive.lean)
$X_{s_i}<A_k$ and $v_2(A_k-X_{s_i})=i+4$.

Taking $i=4(n-1)$ gives exactly $n$ copies of 1110, then an even
tick where the target would be odd. The first three corresponding
widths are 25, 525 and 6,605. The same $X_{s_i}$ can also be placed
at every odd width at least $9+20s_i$ by the three-bit construction.
[The block proof](../lean/SmallMachineBurst.lean) and
[`repeat_at_width`](../lean/SmallMachinePlace.lean) verify the pattern and
the negative total weight $-r-2+n$ in the latter construction.

Thus the rule can force increasingly long segments that look like the
positive loop while still falling short of the required return. We
have no uniform construction reaching the actual $A_k$ and returning
to zero. The results concern the low graph of the modified machine.
They do not assert that a path from residue zero is an orbit of the
integer zero, or that ordinary Collatz has new cycles.

## Two limitations on approaches to exact arrival

* [A proof on paper](switch-motifs.md) restricts a fixed finite list
  of repeated parity words. Even with arbitrary repetition counts
  such a list can reach $A_k$ only on a set of indices $j$ of density
  zero. Our construction varies the words or stops short of arrival.
* [Lean checks two infinite families of inaccessible positive loops](../lean/SmallMachineIsolated.lean).
  At $k=10+3132j$ the controls 01010 give a positive loop at
  $(84Q+1009)/295$. At $k=1355+15660j$ the same controls give
  another at $(84Q+1373)/295$. In each family a set of respectively
  16 or 24 residues contains the loop, excludes zero and contains
  every legal predecessor of every member. The second family has
  $k\equiv5\pmod{10}$. Its loop is different from $A_k$. This
  disproves a proposed shortcut that every positive loop at those
  widths must be accessible. Claude's width-10 example led to this test.

## Reproduce

Run `python3 -B claude/machines/audit_recursive.py` for a clean Lean
build, axiom checks and both kinds of replay. The [Python companion](../claude/machines/switch_recursive.py)
tests all 127 binary words up to length six at full width. For larger
examples the script labels checks that only use modular arithmetic.
The audit also checks Claude's two width-45 paths independently in
Python and Lean. They give an exact connection at that single width.

~~~sh
python3 -B claude/machines/switch_recursive.py --width 155 --word 01
python3 -B claude/machines/switch_recursive.py --blocks 3
~~~
