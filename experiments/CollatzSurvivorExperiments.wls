(* Run with WolframKernel -noinit -noprompt -script CollatzSurvivorExperiments.wls.
   All times refer to the shortcut Collatz map.
   The first scan uses bounded machine arithmetic. For k <= 20 and t <= k-1,
   the bound T(x) <= 2 x keeps every intermediate below 2^39.
   The inverse-residue experiment uses arbitrary-precision integers. *)

shortcut[n_Integer] := If[EvenQ[n], Quotient[n, 2], Quotient[3 n + 1, 2]];

scan = Compile[{{k, _Integer}},
  Module[
    {lower = 1, horizon = k - 1, n = 0, x = 0, t = 0, a = 0, r = 0,
     lhs = 0, rhs = 0, bucketSurvivor = True, numericSurvivor = True,
     mask = False, alternate = False, counts = Table[0, {9}]},
    For[t = 0, t < horizon, t++, lower *= 2];
    For[n = lower, n < 2 lower, n++,
      x = n;
      bucketSurvivor = True;
      numericSurvivor = True;
      alternate = False;
      For[t = 0, t < horizon && bucketSurvivor, t++,
        If[Mod[x, 6] == 4 && Quotient[x - 1, 3] < n, alternate = True];
        x = If[Mod[x, 2] == 0, Quotient[x, 2], Quotient[3 x + 1, 2]];
        bucketSurvivor = bucketSurvivor && x >= lower;
        numericSurvivor = numericSurvivor && x >= n
      ];
      If[bucketSurvivor,
        counts[[1]]++;
        a = n + 1;
        r = 0;
        While[Mod[a, 2] == 0, a = Quotient[a, 2]; r++];
        mask = r > 0 && Mod[a, 4] == If[Mod[r, 2] == 0, 1, 3];
        If[mask,
          lhs = n;
          rhs = n - 1;
          For[t = 0, t < r + 2, t++,
            lhs = If[Mod[lhs, 2] == 0, Quotient[lhs, 2], Quotient[3 lhs + 1, 2]];
            rhs = If[Mod[rhs, 2] == 0, Quotient[rhs, 2], Quotient[3 rhs + 1, 2]]
          ];
          If[lhs != rhs, counts[[9]]++];
          If[r + 2 <= horizon, counts[[3]]++]
        ];
        If[numericSurvivor,
          counts[[2]]++;
          If[mask && r + 2 <= horizon,
            counts[[4]]++;
            If[Mod[n, 3] != 2, counts[[5]]++]
          ];
          If[alternate, counts[[6]]++];
          If[alternate || (mask && r + 2 <= horizon), counts[[7]]++];
          If[Mod[n, 3] != 2, counts[[8]]++]
        ]
      ]
    ];
    counts
  ]
];

Print["Counts after k-1 steps: width, bucket survivors, numerical survivors, ",
  "adjacent merges in bucket survivors, adjacent merges in numerical survivors, ",
  "adjacent merges outside n=2 mod 3, alternate-predecessor merges, ",
  "union of the two merge tests, numerical survivors outside n=2 mod 3"];
Do[
  counts = scan[k];
  If[Last[counts] != 0, Print["Failed adjacent merge check at width ", k]; Exit[1]];
  Print[Prepend[Most[counts], k]],
  {k, 8, 20}
];

(* Let Q=2^j, where j is the least exponent with 2^(r+j)>3^r.
   The inverse q of 3^r modulo 2Q makes 3^r*q-1 divisible by 2^(j+1).
   Starting from 2^r*q-1 therefore gives r odd steps and at least j+1
   even steps. The first bucket exit occurs at either r+j or r+j+1. *)
inverseCandidate[r_Integer] := Module[
  {oddScale = 3^r, inputScale = 2^r, j, halfModulus, q, n, width, peak, drop, lo},
  j = IntegerLength[Quotient[oddScale, inputScale], 2];
  halfModulus = 2^j;
  q = PowerMod[oddScale, -1, 2 halfModulus];
  n = inputScale q - 1;
  width = IntegerLength[n, 2];
  lo = 2^(width - 1);
  peak = oddScale q - 1;
  drop = r + IntegerLength[peak, 2] - width + 1;
  <|"Run" -> r, "Start" -> n, "Width" -> width, "Drop" -> drop,
    "Lower" -> lo, "Peak" -> peak, "HalfModulus" -> halfModulus,
    "OddsScale" -> oddScale, "Scale" -> (inputScale halfModulus)|>
];

(* Why the construction gives late first drops at arbitrarily large widths.

   Write rho = 3^r/(2^r Q), which is strictly between 1/2 and 1.
   Before r+j, at most j-1 halvings have followed the initial growth,
   and the remaining value is at least the start. After r+j+1,
   the integer value is strictly below (start+1)/2, so it is outside the
   original bucket. The input fits in r+j+1 bits. Hence a drop before its
   width requires both q>Q and rho*q/Q<1: the input must use r+j+1 bits,
   and its iterate at r+j must be below 2^(r+j).

   For rho in [16/19, 8/9), the half-moduli at r, r+1, r+2 are Q, 2Q, 2Q.
   The ratios are rho, 3*rho/4, and 9*rho/8. If all three were early, their
   inverse residues would satisfy q0>Q, q1>2Q, q2>2Q. The inverse congruences
   give 3*q1 mod 2Q = q0 and 3*q2 mod 4Q = q1, so 3*q1>7Q and 9*q2>19Q.
   The third early-drop inequality instead gives q2/(2Q)<19/18,
   since its ratio 9*rho/8 is at least 18/19.
   This contradicts 9*q2>19Q. Lean checks the modular implication in
   three_residue_candidates, and the orbit block in CollatzRunDescent.

   Finally rho = 2^(FractionalPart[r*Log[2,3/2]]-1). This logarithm is
   irrational by unique factorization. Its multiples have dense fractional
   parts, so the window occurs for arbitrarily large r. *)
inWindow[row_Association] :=
  19 row["OddsScale"] >= 16 row["Scale"] && 9 row["OddsScale"] < 8 row["Scale"];

allCandidates = inverseCandidate /@ Range[2, 258];
Do[
  values = NestList[shortcut, row["Start"], row["Drop"]];
  If[Min[Most[values]] < row["Lower"] || Last[values] >= row["Lower"],
    Print["Failed first drop check for odd run ", row["Run"]]; Exit[1]
  ],
  {row, allCandidates}
];

windows = Select[Partition[allCandidates, 3, 1], inWindow[First[#]] &];
If[! AllTrue[windows, AnyTrue[#, #Drop >= #Width &] &],
  Print["Failed three-candidate window check"]; Exit[1]
];
late = Select[allCandidates, #Drop >= #Width &];
Print["Inverse candidates checked: ", Length[allCandidates],
  ", late: ", Length[late], ", guaranteed windows checked: ", Length[windows]];
Print["Sample {odd-run length, width, first drop}: ",
  ({#Run, #Width, #Drop} & /@ Take[late, UpTo[8]])];
Print["Largest-width late sample {odd-run length, width, first drop}: ",
  {#Run, #Width, #Drop} & @ First[MaximalBy[late, #Width &]]];
