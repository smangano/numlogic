(* Run with:
   /Applications/Wolfram.app/Contents/MacOS/WolframKernel \
     -noinit -noprompt -script CollatzMersenneShadowExperiments.wls

   All steps use the shortcut Collatz map.  No full number 3^r is ever
   formed in the modular crest checks. *)

emit[label_String, value_] :=
  WriteString["stdout", label, " ",
    If[StringQ[value], value, ToString[value, InputForm]], "\n"];

(* Keep the odd denominator Q=3^(d+1) fixed.  If x=n/Q, its shortcut
   step is n/2 for even n and (3 n+Q)/2 for odd n.  Thus the reference
   x=3^(-d-1)-1 starts at n=1-Q, and x=1 is exactly n=Q. *)
referenceStep[n_Integer, q_Integer] :=
  If[EvenQ[n], Quotient[n, 2], Quotient[3 n+q, 2]];

referenceCheck[{nShell_Integer, gap_Integer}] := Module[
  {q = 3^(gap+1), n, odds = 0},
  n = 1-q;
  Do[
    If[OddQ[n], odds++];
    n = referenceStep[n, q],
    {nShell+2}
  ];
  n == q && odds == gap+2
];

(* Once a reference first reaches 1 it alternates 1,2,1,2,... .  Each
   two further steps add one odd step.  Account for that cycle directly
   instead of continuing the orbit one step at a time. *)
scanCertificates[maximumShell_Integer] := Module[
  {q = 3^3, harvested, n, odds, targetTime, nShell},
  harvested = Reap[
    Do[
      n = 1-q;
      odds = 0;
      Do[
        If[OddQ[n], odds++];
        n = referenceStep[n, q];
        If[n == q,
          If[odds <= gap+2,
            targetTime = time+2 (gap+2-odds);
            nShell = targetTime-2;
            If[gap <= nShell <= maximumShell, Sow[{nShell, gap}]]
          ];
          Break[]
        ];
        If[odds > gap+2, Break[]],
        {time, 1, maximumShell+2}
      ];
      q *= 9,
      {gap, 2, maximumShell, 2}
    ]
  ][[2]];
  If[harvested === {}, {}, First[harvested]]
];

shortcutTrace[n_Integer, depth_Integer] := Module[{x = n, odds = 0},
  Do[
    If[EvenQ[x],
      x = Quotient[x, 2],
      x = Quotient[3 x+1, 2]; odds++
    ],
    {depth}
  ];
  {x, odds}
];

(* The shell v2(r+1)=N is r=2^N-1 modulo 2^(N+1).  A certificate
   merges the crests for M_r and M_(r-d) after N+3 suffix steps.  It is
   enough to use 3^(r-d) modulo 2^(N+3): adding a multiple of that power
   of two preserves the suffix word and changes the endpoint by its
   exact power-of-three slope. *)
modularCrestCheck[{nShell_Integer, gap_Integer}] := Module[
  {tail = nShell+3, modulus, exponentResidue, base, upper, lower,
   periodOK, valid, decimalModulus = 10^12},
  modulus = 2^tail;
  exponentResidue = 2^nShell-1;
  base = PowerMod[3, exponentResidue-gap, modulus];
  upper = shortcutTrace[3^gap base-1, tail];
  lower = shortcutTrace[base-1, tail];
  periodOK = PowerMod[3, 2^(nShell+1), modulus] == 1;
  valid = exponentResidue > gap && periodOK &&
    upper[[1]] == lower[[1]] && upper[[2]]+gap == lower[[2]];
  <|
    "N" -> nShell, "Gap" -> gap, "Tail" -> tail,
    "BaseBits" -> IntegerLength[base, 2],
    "EndpointBits" -> IntegerLength[First[lower], 2],
    "BaseMod10^12" -> Mod[base, decimalModulus],
    "EndpointMod10^12" -> Mod[First[lower], decimalModulus],
    "UpperOdds" -> upper[[2]], "LowerOdds" -> lower[[2]],
    "PeriodOK" -> periodOK, "Valid" -> valid
  |>
];

maximumShell = 3000;
certificates = scanCertificates[maximumShell];
sortedCertificates = Sort[certificates];

If[Length[certificates] != 292 ||
   Length[DeleteDuplicates[certificates[[All, 1]]]] != 60,
  emit["UNEXPECTED_SCAN_COUNTS", {Length[certificates],
    Length[DeleteDuplicates[certificates[[All, 1]]]]}];
  Exit[1]
];

If[! AllTrue[certificates, referenceCheck],
  emit["REFERENCE_RECHECK_FAILED", Select[certificates, ! referenceCheck[#] &, 1]];
  Exit[1]
];

shellGroups = GroupBy[certificates, First -> Last];
shellSummary = SortBy[
  KeyValueMap[{#1, Length[#2], Min[#2], Max[#2]} &, shellGroups], First];

examplePairs = {{5, 2}, {11, 4}, {63, 24}, {63, 26}, {2995, 1514}};
If[! AllTrue[examplePairs, MemberQ[certificates, #] &],
  emit["MISSING_EXAMPLE", Select[examplePairs, ! MemberQ[certificates, #] &, 1]];
  Exit[1]
];
certificateChecks = modularCrestCheck /@ sortedCertificates;
If[! AllTrue[certificateChecks, #["Valid"] &],
  emit["MODULAR_CREST_CHECK_FAILED", Select[certificateChecks, ! #["Valid"] &, 1]];
  Exit[1]
];
exampleChecks = Select[certificateChecks, MemberQ[examplePairs, {#["N"], #["Gap"]}] &];

emit["SCAN", <|
  "MaximumN" -> maximumShell,
  "Certificates" -> Length[certificates],
  "ModularCrestChecks" -> Length[certificateChecks],
  "DistinctShells" -> Length[shellGroups],
  "LargestN" -> Max[certificates[[All, 1]]],
  "LargestGap" -> Max[certificates[[All, 2]]],
  "MaximumGapsInOneShell" -> Max[Length /@ Values[shellGroups]]
|>];
emit["SHELL_SUMMARY_N_COUNT_MIN_MAX_GAP", shellSummary];
emit["CERTIFICATES_N_GAP",
  ExportString[sortedCertificates, "RawJSON", "Compact" -> True]];
emit["MODULAR_CREST_EXAMPLES", exampleChecks];
