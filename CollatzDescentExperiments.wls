#!/Applications/Wolfram.app/Contents/MacOS/WolframKernel -script

(*
  Reproducible finite experiments for the shortcut Collatz map

      T[n] = n/2              (n even)
           = (3 n + 1)/2      (n odd).

  Experiment A exhaustively computes, for every k-bit bucket
  B_k = [2^(k-1), 2^k - 1], the maximum first time R_k at which a
  member falls below 2^(k-1).  A cap is always reported; a bucket with
  an unresolved member is never presented as having a proved R_k.
  It also compares the observed first drops by step k-1 with the count
  guaranteed by the parity inequality 3^(s+1) <= 2^(k-1).

  Experiment B refines the positive integers into residue classes modulo
  2^d.  A d-step parity word with s odd steps has the affine form

      T^d[n] = (3^s n + c)/2^d.

  Therefore, if 3^s < 2^d and the smallest positive representative
  (with n = 1 excluded) descends at step d, every larger positive integer
  in that residue class descends at step d.  Certified classes are removed;
  only their surviving children are refined at the next depth.

  Defaults can be changed on the command line:

    --bucket-min=2 --bucket-max=20 --step-cap=10000 --parity-depth=20
    --example-count=12
*)

ClearAll["Global`*"];

renderOutput[value_String] := value;
renderOutput[value_] := ToString[value, InputForm];
emit[values___] := WriteString[
  "stdout",
  StringJoin[renderOutput /@ {values}],
  "\n"
];

optionInteger[name_String, default_Integer, minimum_Integer] := Module[
  {prefix = "--" <> name <> "=", raw, digits, value},
  raw = SelectFirst[
    Join[$ScriptCommandLine, $CommandLine],
    StringStartsQ[#, prefix] &,
    Missing["NotFound"]
  ];
  If[MissingQ[raw], Return[default]];
  digits = StringDrop[raw, StringLength[prefix]];
  value = If[StringMatchQ[digits, DigitCharacter ..], FromDigits[digits], $Failed];
  If[! IntegerQ[value] || value < minimum,
    emit[
      "ERROR: --", name, " must be an integer >= ", minimum,
      "; received ", raw
    ];
    Exit[2]
  ];
  value
];

bucketMin = optionInteger["bucket-min", 2, 1];
bucketMax = optionInteger["bucket-max", 20, bucketMin];
stepCap = optionInteger["step-cap", 10000, 1];
parityDepth = optionInteger["parity-depth", 20, 1];
exampleCount = optionInteger["example-count", 12, 1];

If[bucketMax >= $SystemWordLength || stepCap >= 2^($SystemWordLength - 1),
  emit["ERROR: bucket endpoints and step-cap must fit a signed machine integer."];
  Exit[2]
];

shortcut[n_Integer] := If[
  EvenQ[n],
  Quotient[n, 2],
  Quotient[3 n + 1, 2]
];

firstBelowExact[start_Integer, threshold_Integer, cap_Integer] := Module[
  {x = start, time = 0, peak = start},
  While[time < cap && x >= threshold,
    x = shortcut[x];
    time++;
    peak = Max[peak, x]
  ];
  <|
    "Resolved" -> (x < threshold),
    "Time" -> If[x < threshold, time, Null],
    "Landing" -> x,
    "Peak" -> peak
  |>
];

firstNumericDescentExact[start_Integer, cap_Integer] := Module[
  {record = firstBelowExact[start, start, cap]},
  If[TrueQ[record["Resolved"]], record["Time"], Null]
];

(*
  The exhaustive bucket loop is compiled to machine integers for speed.
  It returns -1 on the user cap and -2 before a potentially overflowing odd
  update.  Every -2 result is recomputed below with arbitrary-precision exact
  integers, so the reported result does not rely on machine overflow.
*)
bucketDropTimesCompiled = Compile[
  {
    {lower, _Integer},
    {upper, _Integer},
    {cap, _Integer},
    {largestSafeOdd, _Integer}
  },
  Module[
    {count, output, index, x, time, status},
    count = upper - lower + 1;
    output = Table[0, {count}];
    For[index = 1, index <= count, index++,
      x = lower + index - 1;
      time = 0;
      status = 0;
      While[time < cap && x >= lower && status == 0,
        If[Mod[x, 2] == 0,
          x = Quotient[x, 2],
          If[x > largestSafeOdd,
            status = -2,
            x = Quotient[3 x + 1, 2]
          ]
        ];
        If[status == 0, time++]
      ];
      output[[index]] = Which[
        status == -2, -2,
        x < lower, time,
        True, -1
      ]
    ];
    output
  ],
  RuntimeOptions -> "Speed"
];

largestSafeOdd = Quotient[2^($SystemWordLength - 1) - 2, 3];

(* The k-bit interval contains each length-(k-1) parity word once.
   The Lean theorem drops_if_few_odd_steps certifies the words counted here. *)
guaranteedParityDrops[k_Integer] := With[{depth = k - 1},
  Total[Table[If[3^(s + 1) <= 2^depth, Binomial[depth, s], 0], {s, 0, depth}]]
];

runBucket[k_Integer] := Module[
  {
    lower = 2^(k - 1), upper = 2^k - 1, times, overflowPositions,
    capPositions, resolvedPositions, maximum, witnessPositions, witnesses,
    witnessRecord, guaranteed, observedByDepth, result
  },
  times = bucketDropTimesCompiled[lower, upper, stepCap, largestSafeOdd];

  overflowPositions = Flatten@Position[times, -2];
  Do[
    Module[{start = lower + position - 1, exact},
      exact = firstBelowExact[start, lower, stepCap];
      times[[position]] = If[
        TrueQ[exact["Resolved"]],
        exact["Time"],
        -1
      ]
    ],
    {position, overflowPositions}
  ];

  capPositions = Flatten@Position[times, -1];
  resolvedPositions = Flatten@Position[times, _Integer?NonNegative];
  guaranteed = guaranteedParityDrops[k];
  observedByDepth = Count[times, time_ /; 0 <= time <= k - 1];
  If[stepCap >= k - 1 && observedByDepth < guaranteed,
    emit["ERROR: parity bound check failed for bucket ", k, "."];
    Exit[3]
  ];

  If[capPositions === {},
    maximum = Max[times];
    witnessPositions = Flatten@Position[times, maximum];
    witnesses = lower + witnessPositions - 1;
    witnessRecord = firstBelowExact[First[witnesses], lower, stepCap];
    If[
      ! TrueQ[witnessRecord["Resolved"]] ||
      witnessRecord["Time"] =!= maximum,
      emit["ERROR: exact witness verification failed for bucket ", k, "."];
      Exit[3]
    ],
    maximum = Null;
    witnesses = {};
    witnessRecord = <|
      "Resolved" -> False,
      "Time" -> Null,
      "Landing" -> Null,
      "Peak" -> Null
    |>
  ];

  result = <|
    "Width" -> k,
    "Lower" -> lower,
    "Upper" -> upper,
    "MemberCount" -> (upper - lower + 1),
    "StepCap" -> stepCap,
    "ResolvedCount" -> Length[resolvedPositions],
    "UnresolvedCount" -> Length[capPositions],
    "ExactFallbackCount" -> Length[overflowPositions],
    "R" -> maximum,
    "WitnessCount" -> Length[witnesses],
    "WitnessExamples" -> Take[witnesses, UpTo[10]],
    "FirstWitnessLanding" -> witnessRecord["Landing"],
    "FirstWitnessPeak" -> witnessRecord["Peak"],
    "ParityGuaranteedByWidthMinusOne" -> guaranteed,
    "ObservedByWidthMinusOne" -> If[stepCap >= k - 1, observedByDepth, Null]
  |>;

  emit[
    "A_BUCKET",
    " k=", k,
    " range=[", lower, ",", upper, "]",
    " resolved=", result["ResolvedCount"], "/", result["MemberCount"],
    " cap=", stepCap,
    " R=", result["R"],
    " witness=", If[witnesses === {}, Null, First[witnesses]],
    " witnessCount=", result["WitnessCount"],
    " landing=", result["FirstWitnessLanding"],
    " peak=", result["FirstWitnessPeak"],
    " fallbackExact=", result["ExactFallbackCount"],
    " parityGuaranteedByWidthMinusOne=", result["ParityGuaranteedByWidthMinusOne"],
    " observedByWidthMinusOne=", result["ObservedByWidthMinusOne"]
  ];
  result
];

emit[
  "CONFIG bucketMin=", bucketMin,
  " bucketMax=", bucketMax,
  " stepCap=", stepCap,
  " parityDepth=", parityDepth,
  " exampleCount=", exampleCount
];

emit["EXPERIMENT_A_BEGIN"];
bucketTiming = AbsoluteTiming[
  bucketResults = Table[runBucket[k], {k, bucketMin, bucketMax}];
][[1]];
emit["EXPERIMENT_A_SECONDS ", N[bucketTiming, 6]];

resolvedBucketResults = Select[bucketResults, IntegerQ[#R] &];

firstBoundViolation[f_] := SelectFirst[
  resolvedBucketResults,
  ! TrueQ[f[#Width, #R]] &,
  Null
];

boundCandidates = {
  <|"Claim" -> "R_k <= k", "Violation" -> firstBoundViolation[#2 <= #1 &]|>,
  <|"Claim" -> "R_k <= 2 k", "Violation" -> firstBoundViolation[#2 <= 2 #1 &]|>,
  <|"Claim" -> "R_k <= 3 k", "Violation" -> firstBoundViolation[#2 <= 3 #1 &]|>,
  <|"Claim" -> "R_k <= 4 k", "Violation" -> firstBoundViolation[#2 <= 4 #1 &]|>,
  <|"Claim" -> "R_k <= 10 k", "Violation" -> firstBoundViolation[#2 <= 10 #1 &]|>
};

Do[
  emit[
    "A_CANDIDATE claim=", candidate["Claim"],
    " status=", If[candidate["Violation"] === Null, "not_falsified", "falsified"],
    " firstViolation=",
      If[
        candidate["Violation"] === Null,
        Null,
        {candidate["Violation"]["Width"], candidate["Violation"]["R"]}
      ]
  ],
  {candidate, boundCandidates}
];

If[Length[resolvedBucketResults] >= 2,
  monotoneViolation = SelectFirst[
    Partition[resolvedBucketResults, 2, 1],
    #[[2]]["R"] < #[[1]]["R"] &,
    Null
  ];
  emit[
    "A_CANDIDATE claim=R_k_nondecreasing status=",
    If[monotoneViolation === Null, "not_falsified", "falsified"],
    " firstViolation=",
      If[
        monotoneViolation === Null,
        Null,
        {
          {monotoneViolation[[1]]["Width"], monotoneViolation[[1]]["R"]},
          {monotoneViolation[[2]]["Width"], monotoneViolation[[2]]["R"]}
        }
      ]
  ]
];
emit["EXPERIMENT_A_END"];

(* Experiment B *)

smallestRepresentative[residue_Integer, depth_Integer] := Module[
  {modulus = 2^depth},
  Which[
    residue == 0, modulus,
    residue == 1, 1 + modulus,
    True, residue
  ]
];

parityPrefixRecord[residue_Integer, depth_Integer] := Module[
  {representative, x, oddSteps = 0, step},
  representative = smallestRepresentative[residue, depth];
  x = representative;
  For[step = 1, step <= depth, step++,
    If[OddQ[x], oddSteps++];
    x = shortcut[x]
  ];
  {
    residue,
    representative,
    oddSteps,
    x,
    3^oddSteps < 2^depth && x < representative
  }
];

parityWord[start_Integer, depth_Integer] := Module[
  {x = start, letters = Table["", {depth}], step},
  For[step = 1, step <= depth, step++,
    letters[[step]] = If[OddQ[x], "O", "E"];
    x = shortcut[x]
  ];
  StringJoin[letters]
];

emit["EXPERIMENT_B_BEGIN"];
parityTiming = AbsoluteTiming[
  survivors = {0};
  parityResults = Table[
    Module[
      {children, records, certifiedRecords, survivingRecords, total,
       covered, summary},
      children = Flatten[({#, # + 2^(depth - 1)} & /@ survivors)];
      records = parityPrefixRecord[#, depth] & /@ children;
      certifiedRecords = Select[records, TrueQ[#[[5]]] &];
      survivingRecords = Select[records, ! TrueQ[#[[5]]] &];
      survivors = survivingRecords[[All, 1]];
      total = 2^depth;
      covered = total - Length[survivors];
      If[covered + Length[survivors] =!= total,
        emit["ERROR: residue partition failed at depth ", depth, "."];
        Exit[4]
      ];
      summary = <|
        "Depth" -> depth,
        "NewCertificates" -> Length[certifiedRecords],
        "CoveredResidues" -> covered,
        "UncoveredResidues" -> Length[survivors],
        "TotalResidues" -> total,
        "CoverageFraction" -> (covered/total)
      |>;
      emit[
        "B_DEPTH",
        " d=", depth,
        " newCertificates=", summary["NewCertificates"],
        " covered=", covered, "/", total,
        " uncovered=", summary["UncoveredResidues"],
        " fraction=", summary["CoverageFraction"],
        " decimal=", ToString[
          NumberForm[N[summary["CoverageFraction"]], {8, 6}],
          OutputForm
        ]
      ];
      summary
    ],
    {depth, 1, parityDepth}
  ];
][[1]];
emit["EXPERIMENT_B_SECONDS ", N[parityTiming, 6]];

uncoveredExamples = Take[
  SortBy[survivors, smallestRepresentative[#, parityDepth] &],
  UpTo[exampleCount]
];

Do[
  Module[{record, representative, firstDescent},
    record = parityPrefixRecord[residue, parityDepth];
    representative = record[[2]];
    firstDescent = firstNumericDescentExact[representative, stepCap];
    emit[
      "B_UNCOVERED",
      " residue=", residue,
      " mod=", 2^parityDepth,
      " representative=", representative,
      " word=", parityWord[representative, parityDepth],
      " oddSteps=", record[[3]],
      " Tdepth=", record[[4]],
      " slopeNumerator=", 3^record[[3]],
      " slopeDenominator=", 2^parityDepth,
      " representativeFirstDescent=", firstDescent
    ]
  ],
  {residue, uncoveredExamples}
];

emit[
  "B_FINAL depth=", parityDepth,
  " covered=", 2^parityDepth - Length[survivors],
  "/", 2^parityDepth,
  " uncovered=", Length[survivors]
];
emit["EXPERIMENT_B_END"];

allBucketsResolved = AllTrue[bucketResults, #UnresolvedCount == 0 &];
emit[
  "FINAL_STATUS allBucketsResolved=", allBucketsResolved,
  " bucketCap=", stepCap,
  " parityDepth=", parityDepth,
  " excludedBaseCase=1"
];

If[! allBucketsResolved, Exit[5]];
Exit[0];
