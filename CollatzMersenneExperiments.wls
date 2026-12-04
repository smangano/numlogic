(* Run with WolframKernel -noinit -noprompt -script CollatzMersenneExperiments.wls.
   Times are measured after each Mersenne orbit's initial odd run.
   The first search is over complete exponent residue classes. The
   second is a wider scan of individual exponent pairs and affine maps. *)

emit[values___] := WriteString["stdout",
  StringJoin[If[StringQ[#], #, ToString[#, InputForm]] & /@ {values}], "\n"];

peakTrace[n_Integer, depth_Integer] := Module[{x = n, odds = 0},
  Do[
    If[EvenQ[x], x = Quotient[x, 2], x = Quotient[3 x + 1, 2]; odds++],
    {depth}
  ];
  {x, odds}
];

(* For gap d let z=3^(k-d). At depth h, use z mod 2^h to evaluate the
   constant terms for z-1 and 3^d z-1. Their affine slopes match exactly
   when the smaller orbit took d more odd steps. *)
findRules[maximumDepth_Integer] := Module[
  {rules = {}, fresh, period, modulus, base, upper, lower, residue, representative},
  Do[
    modulus = 2^h;
    period = 2^(h - 2);
    If[PowerMod[3, period, modulus] != 1,
      emit["Invalid period at depth ", h]; Exit[1]
    ];
    fresh = {};
    Do[
      If[! AnyTrue[rules, Mod[k - #[[1]], #[[2]]] == 0 &],
        Do[
          base = PowerMod[3, k - d, modulus];
          upper = peakTrace[3^d base - 1, h];
          lower = peakTrace[base - 1, h];
          If[upper[[1]] == lower[[1]] && upper[[2]] + d == lower[[2]],
            residue = k;
            representative = If[residue > d, residue, residue + period];
            AppendTo[fresh, {representative, period, d, h, base}];
            Break[]
          ],
          {d, 2, h, 2}
        ]
      ],
      {k, 1, period - 1, 2}
    ];
    emit["POST_RISE_DEPTH ", h, " NEW_RULES ", Length[fresh]];
    rules = Join[rules, fresh],
    {h, 3, maximumDepth}
  ];
  rules
];

rules = findRules[15];
emit["RULES ", ExportString[rules, "RawJSON", "Compact" -> True]];
(* The search skips residues covered by earlier rules. The resulting
   classes are disjoint, and 2/period is the share among odd exponents. *)
emit["ODD_EXPONENT_SHARE ", Total[2 / rules[[All, 2]]]];

(* Use y=x+1. Its affine numerator after t steps is 3^(k+s)+c,
   with denominator 2^t. Comparing the pairs (k+s,c) checks an
   identity of affine maps, rather than a numerical collision at 1. *)
scanExponentPairs[limit_Integer, horizon_Integer] := Module[
  {exponents = Range[limit], y, odds, offset, power = 1,
   scales, increments, groups, recorded, first, matches},
  y = 3^exponents;
  odds = ConstantArray[0, limit];
  offset = ConstantArray[0, limit];
  recorded = ConstantArray[False, limit];
  Do[
    scales = 3 - 2 Mod[y, 2];
    increments = Quotient[3 - scales, 2];
    y = Quotient[scales y + increments, 2];
    odds += Quotient[scales - 1, 2];
    offset = scales offset + power increments;
    power *= 2;
    groups = GatherBy[Range[1, limit, 2], {# + odds[[#]], offset[[#]]} &];
    Do[
      first = First[group];
      Do[If[k > first, recorded[[k]] = True], {k, Rest[group]}],
      {group, groups}
    ],
    {horizon}
  ];
  matches = Count[recorded, True];
  <|"MaxExponent" -> limit, "PostRiseHorizon" -> horizon, "Matches" -> matches,
    "OddExponentsAboveOne" -> Quotient[limit - 1, 2]|>
];

emit["WIDER_SCAN ", scanExponentPairs[4096, 96]];
