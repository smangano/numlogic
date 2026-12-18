# Infinite Boolean machines

Machines built from full adders and shifts, treated as lists of Boolean expressions that can be made as wide as we like. The first four sections are the original notebook with its questions unchanged. The later sections add the adder check of the Collatz generator from ProvingCollatzRecurrence and ProvingCollatzRecurrence2, the adder experiments from BooleanAdder, and the copy-flip machine from CopyFlip.wl. The definitions are in the package CollatzBinary.wl. Lists are written high wire first.

```wl setup
Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]
```

## The full adder

fullAdd[a, b, carry] returns the carry out, (a AND b) OR (carry AND (a XOR b)), and the sum, a XOR b XOR carry. fullAddVec chains full adders from the low wire up and converts each stage to disjunctive normal form.

```wl
fullAdd[a, b, c]
```

```wl
fullAdd[False, False, True]
```

```wl
fullAddVec[{x1, x0}, {y1, y0}] // Column
```

## Add 1

Consider a boolean machine that simply adds 1 to a two bit value.

```wl
fullAddVec[{x1, x0}, {True}]
```

Now consider a 3 bit machine

```wl
fullAddVec[{x2, x1, x0}, {True}]
```

We can keep creating larger and larger machines. Each machine is a list of boolean expressions that grows but follows a straight forward pattern

```wl
fullAddVec[{x5, x4, x3, x2, x1, x0}, {True}] // Column
```

Can we describe an infinite machine of the Add 1 class using some notation? Even if the answer is no, we can reason about such an infinite machine. We can see that:

1. No matter how large the machine grows the low order bit is the negation of the low order bit of its input
1. The high order bit is the and of all input bits
1. The machine output requires one more bit than it's input

Now here is the critical question. Can we prove in Lean that the behavior of this infinite machine under iteration will blow up to infinity on all inputs. This is trivial in the domain of Nat. Can it be done in the domain Bool and specifically with an add 1 boolean machine?

## Arithmetic Left Shift

As with Add 1 we can build a machine that simply shifts its input bits left. This is a multiplication by 2 when translated back to Nat

```wl
shiftLeft[{x0}]
```

```wl
shiftLeft[{x1, x0}]
```

Again we can take this process to the extreme and imagine an infinite left shift machine that can process any number of bits.

Can we prove in Lean that this logical machine will blow up under iteration on any input except a list of all False inputs? And by blow up, I don't mean that the list gets longer but that its value in the map back to Nat goes to Infinity (except again for {False, ..., False} or 0 in Nat

## Arithmetic Left Shift Odd Arithmetic Right Even

We can build another machine that is somewhat closer to Collatz in that it has an asymmetrical behavior when the lower order bit is False (it shifts right) and when it is True (it shifts left). What can we prove about the behavior of this machine? Clearly it will have cycles under iteration.

```wl
leftOddRightEven[{x2, x1, x0}]
```

```wl
leftOddRightEven[{True, True, True}]
```

```wl
leftOddRightEven[leftOddRightEven[{True, True, True}]]
```

```wl
leftOddRightEven[leftOddRightEven[{True, True, False}]]
```

Again what can we prove about this machine under iteration on all inputs? Can we prove it is an infinite collection of 2 cycles?

Note on this section. The original definition ANDed the low bit with a whole list, which Mathematica evaluates only when the low bit is True or False, so the symbolic example stayed unevaluated. leftOddRightEven selects wire by wire and gives the same results on the three concrete examples. The second and third now keep their leading False wire.

## Collatz

So now we get to our Collatz machine. And the real basis for my intuition. Can we imagine a Collatz machine that can operate on any number of bits in the logical domain? Yes. But more importantly can we reason about the machine itself. Forget about the Collatz function on Nat. We want to reason about the machine behavior in the domain Bool. Can we say how this infinite machine behaves on all lists of boolean inputs? Since we can produce a machine to any finite precision and reason about its behavior for finite length inputs why can't we extend that reasoning to infinite inputs? If there is no effective procedure - Turning Machine, that can reason about this Collatz machine than it is an example of a machine that evades any possible algorithm. That is we can't prove it halts on every input where the halting condition is defined as entering the trivial Collatz cycle.

What I am trying to get at, is that we need to stop looking at Collatz as a function in Nat, where we keep hitting obstructions in its behavior for different residues. We know that is a dead end. Is reasoning about the infinite set of logical expressions lead to the same dead end?

I realize this is a hand wavy argument. I hope you can help me make it precise. Or point to how it is identical tho the issue we faced in Nat and therefore subject to the same obstructions.

The Collatz machine computes 3a+1 with three additions, a+a, then +a, then +1, shifts right, and keeps that result when the low wire is True. When the low wire is False it keeps the input shifted right.

```wl
collatzAdderLogic[{x1, x0}]
```

```wl
collatzAdderLogic[{x2, x1, x0}]
```

```wl
collatzAdderLogic[{x3, x2, x1, x0}] // Column
```

```wl
ByteCount /@ collatzAdderLogic[fromSymbols[{x19, x18, x17, x16, x15, x14, x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, x0}]]
```

## The adder machine and the generator are the same function

The inductive generator of CollatzBooleanGenerator was found by looking at patterns in minimised truth tables. The adder machine is correct by construction, so comparing the two at width k proves the generator at that width without enumerating inputs. The three high formulas at widths 2, 3 and 4, from the adder and from the generator:

```wl
Table[{Take[collatzAdderLogic[xk[k - 1, 0, -1]], 3], {h1[k], h2[k], h3[k]}}, {k, 2, 4}] // Column
```

```wl
Table[k -> And @@ MapThread[TautologyQ[Equivalent[#1, #2]] &, {collatzAdderLogic[xk[k - 1, 0, -1]], collatzTLogic[k]}], {k, 1, 14}]
```

A proof of the recurrence for every width would have to show that the carry chain of the three additions produces the clause patterns of h1, h2 and h3. The comparison above is the finite evidence for it.

## Adders with two symbolic inputs

```wl
fullAddVec[{x2, x1, x0}, {y2, y1, y0}] // Column
```

The size of the sum formulas grows quickly with the wire position because the carry depends on everything below it.

```wl
LeafCount /@ fullAddVec[fromSymbols[{x5, x4, x3}], fromSymbols[{x2, x1, x0}]]
```

The original BooleanAdder notebook also displayed these formulas as matrices with a helper named symbolic2Matrix. That helper was never defined in any notebook in this repository, so those cells could not be reproduced and are not carried over.

## The copy-flip machine

copyFlip is table 1494 of notes/small-machines.md written wire by wire. A flip is pending at wire i+1 when (x(i) and no flip pending at i) or (not x(i), x(i-1) and no flip pending at i-1), and output wire i is x(i+1) XOR the pending flag at i+1. An n-wire input gives n+1 output wires.

```wl
copyFlip[{x2, x1, x0}]
```

```wl
copyFlip[{True, False, True, True}]
```

The cycle 11, 28, 58, 11:

```wl
FromDigits[Boole[#], 2] & /@ NestList[copyFlip, {True, False, True, True}, 3]
```
