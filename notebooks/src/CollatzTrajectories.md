# Collatz trajectories and their binary digits

Numerical experiments on Collatz trajectories: bit pictures, trajectory lengths, bit-length profiles and the zero digits of 3n+1. This notebook consolidates the numerical parts of Collatz and CollatzData and the short argument in proof1forcollatz.

```wl setup
Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]
```

## Trajectories

```wl
collatzList[18]
```

```wl
collatzListT[18]
```

lowBits and highBits keep a fixed number of digits of each iterate, which shows what a machine that only sees one end of the number would see.

```wl
lowBits[collatzListT[257], 3]
```

```wl
highBits[collatzList[1999999], 4]
```

## Bit pictures

Each row is one step, written in binary.

```wl
collatzPlot[27, 14]
```

```wl
collatzPlotT[2^20 - 1, 34]
```

Numbers of the form 2^i - 1 climb for i shortcut steps before anything else happens.

```wl
Grid[Table[{2^i - 1, collatzPlot[2^i - 1, 18]}, {i, 2, 10}]]
```

```wl
collatzPlot[99555999999999999999999999777, 128]
```

## Trajectory lengths

```wl
Table[{i, 2^i - 1, Length[collatzList[2^i - 1]]}, {i, 1, 31}] // Grid
```

Does the trajectory of 2^n + 1 pass through 10?

```wl
Table[MemberQ[collatzList[2^n + 1], 10], {n, 1, 123}] // Tally
```

## Bit-length profiles

The number of binary digits along the trajectory of 2^n + 1.

```wl
ListLinePlot[Table[BitLength[collatzList[2^n + 1]], {n, {1, 2, 4, 14}}], PlotLegends -> {1, 2, 4, 14}]
```

```wl
ListLinePlot[Table[BitLength[collatzList[2^n + 1]], {n, 11, 20}]]
```

```wl
ListLinePlot[BitLength[collatzList[31]]]
```

The fraction of one bits along a trajectory.

```wl
ListLinePlot[(DigitCount[#, 2, 1]/BitLength[#] &) /@ collatzList[33]]
```

The number of one bits at each step for the first few 2^n + 1.

```wl
Table[DigitCount[collatzList[2^n + 1], 2, 1], {n, 1, 6}] // Column
```

## Zero digits of 3n+1

For odd n, compare the zero digits of n with those of 3n+1.

```wl
Table[{i, zeroDigits[i] - zeroDigits[3 i + 1]}, {i, 1, 41, 2}] // Transpose // Grid
```

For odd n the binary form of 3n+1 always has at least two zero digits, and exactly two is attained.

```wl
MinMax[Table[zeroDigits[3 i + 1], {i, 3, 2^20 - 1, 2}]]
```

The argument from proof1forcollatz:

1. Since n is odd, 3n is odd and 3n+1 is even, so 3n+1 ends in a zero.
1. Write n = 2m+1. Then 3n+1 = 6m+4, and half of it is 3m+2.
1. Suppose 3m+2 had no zero digit. Then 3m+2 = 2^k - 1 for some k, so 2^k = 3(m+1), which is impossible because 3 does not divide a power of 2.
1. So 3m+2 has at least one zero digit and 3n+1 = 2(3m+2) has at least two.

The odd numbers below 2^14 for which 3n+1 has exactly two zeros, grouped by bit length minus one.

```wl
GroupBy[Select[Range[3, 2^14 - 1, 2], zeroDigits[3 # + 1] == 2 &], BitLength[#] - 1 &]
```

zerosGroup[z] does the same for any number of zeros.

```wl
zerosGroup[z_] := GroupBy[Select[Range[3, 2^10 - 1, 2], zeroDigits[3 # + 1] == z &], BitLength[#] - 1 &]
```

```wl
zerosGroup[3]
```

Trajectory lengths within one such group vary widely, so the zero count of the first step says little about how long the trajectory is.

```wl
Length[collatzList[#]] & /@ {319, 335, 339, 511}
```

```wl
Length[collatzList[#]] & /@ {287, 295, 297, 327, 329, 337}
```

```wl
Table[z -> N[Mean[Length[collatzList[#]] & /@ Flatten[Values[zerosGroup[z]]]]], {z, 2, 6}]
```
