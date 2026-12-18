# Collatz buckets and the Jacobsthal numbers

Group the integers by their number of binary digits and ask how the shortcut map T moves each group. This notebook consolidates CollatzJacobsthalNumbers and CollatzJacobsthalNumbers-scratch.

```wl setup
Get[FileNameJoin[{NotebookDirectory[], "CollatzBinary.wl"}]]
```

## The shortcut map

```wl
collatzListT[27] // Short
```

stoppingTime counts the steps until the trajectory first falls below its start, and excursion is the highest point reached relative to the start.

```wl
{stoppingTime[27], N[excursion[27]]}
```

## Buckets

Bucket n is the set of integers from 2^(n-1) through 2^n - 1, the integers with exactly n binary digits.

```wl
BaseForm[bucket[3], 2]
```

The image of a bucket under T:

```wl
collatzT[bucket[5]]
```

bucketIndex maps an integer back to its bucket number.

```wl
bucketIndex[{2, 7, 8}]
```

## Three cases

Applying bucketIndex to the image of a bucket shows where T sends it. There are only three possibilities.

1. T takes n from bucket b down to bucket b-1. This happens exactly when n is even.
1. T takes n from bucket b back to bucket b.
1. T takes n from bucket b up to bucket b+1.

T can never go lower than b-1 because at most it halves, and (3n+1)/2 is less than 4n, so it cannot jump past b+1.

```wl
bucketIndex[collatzT[bucket[5]]]
```

```wl
Tally[bucketIndex[collatzT[bucket[8]]]]
```

So in bucket 8, with 128 members, T takes 64 down to bucket 7, 21 back to bucket 8 and 43 up to bucket 9. bucketCase names the case of a single number and bucketCaseCount counts a whole bucket.

```wl
Table[{n, bucketCaseCount[n, 1], bucketCaseCount[n, 2], bucketCaseCount[n, 3]}, {n, 1, 16}] // Prepend[{"bucket", "down", "stay", "up"}] // Grid
```

Bucket 1 holds only the number 1, which goes up to 2. Bucket 2 holds 2, which goes down, and 3, which goes up to 5. Bucket 4 is the first in which all three cases occur.

Correction to the original notebook. Its direct count of case 3 started at 2^(n-1)+1 and so skipped the number 1, giving 0 for bucket 1, and its case 2 count, obtained by subtraction, was then 1 for bucket 1. The text explained that start as an anomaly caused by the cycle 1, 2. Counting the bucket directly gives 0 stay and 1 up for bucket 1, and the formulas below hold from n = 1 with no exception.

## Closed forms

Case 1 is the even half of the bucket, 2^(n-2) numbers for n at least 2. Case 3 is Ceiling[2^(n-1)/3], sequence A005578. Case 2 is what remains, Floor[2^(n-2)/3].

```wl
Table[bucketCaseFormula[n, 3], {n, 1, 20}]
```

```wl
Table[bucketCaseFormula[n, 2], {n, 1, 20}]
```

```wl
Table[bucketCaseCount[n, c] == bucketCaseFormula[n, c], {n, 1, 16}, {c, 3}] // Flatten // Union
```

Correction to the original notebook. It defined the case 2 formula as Floor[2^(n-3)/3], which gives 5 at n = 7 where the count is 10. The exponent should be n-2.

The Jacobsthal numbers satisfy J(n) = J(n-1) + 2 J(n-2) with J(0) = 0 and J(1) = 1.

```wl
Table[jacobsthal[n], {n, 0, 20}]
```

The stay and up counts are Jacobsthal numbers up to a parity correction. For even n, case 2 is J(n-2) and case 3 is J(n-1). For odd n, case 2 is J(n-2) - 1 and case 3 is J(n-1) + 1. The rows below are n and the two differences.

```wl
Table[{n, bucketCaseFormula[n, 2] - jacobsthal[n - 2], bucketCaseFormula[n, 3] - jacobsthal[n - 1]}, {n, 2, 14}] // Transpose // Grid
```

Where the boundary between stay and up lies: an odd x in bucket n goes up exactly when 3x+1 is at least 2^(n+1).

```wl
Table[n -> Reduce[3 x + 1 >= 2^(n + 1) && 2^(n - 1) <= x < 2^n, x, Integers], {n, 3, 6}] // Column
```

## The cases along a trajectory

bucketCases lists the case of each step.

```wl
bucketCases[7]
```

```wl
bucketIndex[collatzListT[7]]
```

```wl
bucketGraph[7]
```

```wl
bucketGraph[31]
```

bucketCasesToReturn stops when the trajectory first drops below its start. Sorting the odd numbers by this word groups those that share the same first-return pattern.

```wl
bucketCasesToReturn[1023]
```

```wl
bucketCasesToReturn /@ {101, 103, 105, 107, 109, 111} // Column
```

```wl
Tally[bucketCasesToReturn /@ Range[3, 255, 2]] // SortBy[-Last[#] &] // Take[#, 8] & // Column
```

## Where the climbers land

bucketTransitions[n, c1, c2] takes the members of bucket n with case c1 and keeps those images whose own case is c2. Starting from the climbers, case 3:

```wl
bucketTransitions[8, 3, 1]
```

```wl
Table[{n, Length[bucketTransitions[n, 3, 1]], Length[bucketTransitions[n, 3, 2]], Length[bucketTransitions[n, 3, 3]]}, {n, 3, 16}] // Prepend[{"bucket", "then down", "then stay", "then up"}] // Grid
```

The scratch notebook guessed closed forms for these three columns, with u = Floor[2^(n-1)/3] + 1: Floor[u/2], Floor[u/3] (compare A113405) and Floor[u/6] + 1. Testing them against the counts:

```wl
guess[n_] := With[{u = Floor[2^(n - 1)/3] + 1}, {Floor[u/2], Floor[u/3], Floor[u/6] + 1}]
```

```wl
Table[{n, Table[Length[bucketTransitions[n, 3, c]], {c, 3}] - guess[n]}, {n, 3, 16}] // Transpose // Grid
```

Each entry is count minus guess for the three columns. The first guess is exact at every bucket tested, and the then-down counts 1, 1, 3, 5, 11, 21, 43 are the Jacobsthal numbers J(n-2). The second and third guesses are each off by one at two buckets in every six (5 and 6, then 11 and 12), so they are approximations and not closed forms.
