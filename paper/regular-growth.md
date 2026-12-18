# Escape on a regular language

For 21 three-state tables in [the small-machine survey](small-machines.md), a finite automaton recognizes a nonempty set of inputs that escape. A tick preserves this set. For 20 tables the width grows at least once every three ticks on that set. For table 44900 the time between width increases is unbounded.

Run the [certificate checker](../claude/machines/regular_growth.py) from the repository root to print the table numbers, example seeds and sizes of the finite checks.

```sh
python3 claude/machines/regular_growth.py
```

The Lean kernel confirms all 21 escape theorems. [SmallMachineRegular.lean](../lean/SmallMachineRegular.lean) proves the general test. [SmallMachineRegularCases.lean](../lean/SmallMachineRegularCases.lean) supplies the automata, finite product graphs and seeds. Its theorem `SmallMachineRegular.every_code` gives an escaping seed for every table in the list. The kernel checks the certificates independently of how Python found or minimized the automata.

To reproduce the kernel checks and compare the generated data with the checked file, run

```sh
python3 claude/machines/regular_growth.py --lean | cmp - SmallMachineRegularCases.lean
LEAN_PATH=. lean -o SmallMachineSlow.olean SmallMachineSlow.lean
LEAN_PATH=. lean -o SmallMachineRegular.olean SmallMachineRegular.lean
LEAN_PATH=. lean SmallMachineRegularCases.lean
```

## The invariant

Write a positive integer as a binary word, low bit first, ending in 1. Let $w(x)$ be the length of that word, with $w(0)=0$. A deterministic finite automaton assigns a rank $r(x)$ to the word. Rank zero rejects it. Each certificate supplies a seed of positive rank and verifies for every positive-rank input that $y=F(x)$ has positive rank and

$$
(w(x),r(x),x) <_{\rm lex} (w(y),r(y),y).
$$

Consequently an accepted orbit never repeats. It eventually leaves each finite set forever, since it visits each element at most once.

The table named `RANKS` in the checker describes the automata. A string of $h$ digits names the states of $h$ stacked copies of the scan after the last input bit, before feeding any extra zeros. The first copy starts at the first wire. Each subsequent copy skips the previous copy's first output and starts at the next wire, so the stack gains one active layer at each of the first $h$ wires. A slash advances the rank by one, starting at rank one. All unlisted configurations, incomplete stacks and words ending in 0 have rank zero. The checker merges equivalent automaton states and checks the resulting automaton directly.

For example, table 4806 accepts the state triples 110 at rank one and 200, 202 at rank two. The seed 11 is accepted. Any step at constant width must go from rank one to rank two. A second such step in succession is impossible.

For table 44900 the automaton accepts exactly the positive integers with at most one zero in their canonical word. Starting at 1, the orbit begins $1,2,3,5,6,7,11,13,14,15$. An all-ones word of length $m$ goes to a word of length $m+1$ with a zero at wire $m-1$. On each further tick the zero moves one wire lower until it drops off. Here a comparison of the integers themselves proves progress at constant width.

## The finite check

Let $S_q(z)$ denote the scan from state $q$ without dropping any output, and let $f(q)=S_q(0)$. The checker computes $f$ using two zero wires and checks $f(q)=a+2f(q')$ on every zero transition emitting $a$ and entering $q'$. Iterating this identity gives the correct output modulo every power of two.

After consuming the first input bit $b$, discard the first output. A product state records the machine state $q$, the input and output automaton states $u,v$, and an integer $p$ in $\{0,1,2\}$. Initially $u$ has read $b$, $v$ is the start state and $p\ge b+1$. For each possible next bit $d$ with emitted bit $a$, advance $u$ on $d$, $v$ on $a$, and the machine on $d$. Choose $p'$ satisfying

$$
2d+p\le a+2p'.
$$

For 44900 use the least such $p'$. For every other certificate take $p=p'=2$ throughout. This works because $2d+2\le4$.

The purpose of $p$ is to prove $S_q(z)\ge 2z+p$ for the unread high part $z$ when width and rank both tie. The inequality at the next state implies this one by the displayed transition check and the scan recurrence. At the initial state it gives $F(x)\ge 2\lfloor x/2\rfloor+b+1=x+1$.

The checker enumerates all reachable product states from both possible first bits. At every state with positive rank at $u$, consider stopping the input there. Require $f(q)>0$ and append its canonical bits to $v$, obtaining a state of positive rank. Exactly one fewer output bit than input bits has been read so far. Therefore $f(q)\ge2$ increases width. If $f(q)=1$, require either a strictly larger rank or an equal rank with $p\le f(q)$. The latter is the base case of the numerical inequality at $z=0$.

These tests include the end of every accepted input, of any width. The largest reachable product has 80 states. With $p=2$, the equal-rank case at equal width is impossible, and the maximum positive rank is three.
