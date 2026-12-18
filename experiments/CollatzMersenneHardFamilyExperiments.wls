(* /Applications/Wolfram.app/Contents/MacOS/WolframKernel \
     -noinit -noprompt -script CollatzMersenneHardFamilyExperiments.wls *)

emit[label_String, value_] :=
  WriteString["stdout", label, " ", ToString[value, InputForm], "\n"];

require[condition_, label_String, value_] := If[! TrueQ[condition],
  emit[label, value];
  Exit[1]
];

(* A pair {a,b} represents a+b q for every nonnegative integer q.
   The slope must be even at each step so the whole class has one parity. *)
affineTrace[input_List, steps_Integer] := Module[
  {state = input, odds = 0},
  Do[
    require[EvenQ[state[[2]]], "UNFIXED_PARITY", {input, step, state}];
    If[OddQ[state[[1]]],
      state = (3 state+{1,0})/2;
      odds++,
      state = state/2
    ],
    {step, 1, steps}
  ];
  {state, odds}
];

exponentResidue[m_Integer, bits_Integer] :=
  Mod[1+2 PowerMod[3,m,2^(bits-1)],2^bits];

(* The exact entry state is Q=(3^(r+1)-1)/32 for odd m, and
   Z=(3^r+5)/32 for even m, where r=1+2 3^m. *)
normalizedResidue[mode_Integer, m_Integer, width_Integer] := Module[
  {modulus = 2^width, exponent, numerator},
  exponent = exponentResidue[m,width+3];
  numerator = PowerMod[3,exponent+mode,32 modulus]+If[mode == 1,-1,5];
  require[Divisible[numerator,32], "INVALID_NORMALIZATION", {mode,m,width}];
  Mod[numerator/32,modulus]
];

(* The parity of m fixes the first bit of Q or Z. Successive lifts
   select one additional bit of m without constructing r or a crest. *)
liftFamily[mode_Integer, desired_Integer, width_Integer] := Module[
  {residue = mode, choices, period = 2^width, groupModulus = 2^(width+2)},
  require[OddQ[desired], "INVALID_TARGET", {mode,desired,width}];
  Do[
    choices = Select[{residue,residue+2^(bits-1)},
      normalizedResidue[mode,#,bits] == Mod[desired,2^bits] &];
    require[Length[choices] == 1, "INVALID_BIT_LIFT", {mode,desired,bits,choices}];
    residue = First[choices],
    {bits, 2, width}
  ];
  require[
    PowerMod[3,period,groupModulus] == 1 &&
      PowerMod[3,period/2,groupModulus] != 1 &&
      normalizedResidue[mode,residue,width] == desired,
    "INVALID_FAMILY_PERIOD", {mode,desired,width,residue}
  ];
  residue
];

checkReturns[mode_Integer, input_List, count_Integer] := Module[
  {base = input, next, left, right, blockLength = If[mode == 1,2,3],
   divisor = If[mode == 1,4,8], residue = If[mode == 1,1,5], exits},
  Do[
    require[Mod[base[[1]],divisor] == residue && Divisible[base[[2]],divisor],
      "INVALID_RETURN_RESIDUE", {mode,block,base}];
    next = (3 base+{1,0})/divisor;
    require[And @@ MapThread[Less,{next,base}],
      "RETURN_FAILED_TO_SHRINK", {mode,block,base,next}];
    left = affineTrace[base,blockLength];
    right = affineTrace[If[mode == 1,base+{1,0},9 base-{1,0}],blockLength];
    require[left[[1]] == next &&
        right[[1]] == If[mode == 1,next+{1,0},9 next-{1,0}] &&
        left[[2]] == right[[2]],
      "INVALID_RETURN", {mode,block,base,left,right}];
    base = next,
    {block, 1, count}
  ];
  exits = If[mode == 1,
    require[Mod[base[[1]],8] == 4 && Divisible[base[[2]],8],
      "INVALID_ODD_FAMILY_EXIT", base];
    {affineTrace[base,3],affineTrace[base+{1,0},3]},
    require[Mod[base[[1]],64] == 25 && Divisible[base[[2]],64],
      "INVALID_EVEN_FAMILY_EXIT", base];
    {affineTrace[base,6],affineTrace[9 base-{1,0},6]}
  ];
  require[exits[[1,1]] == exits[[2,1]] &&
      exits[[1,2]] == exits[[2,2]]+If[mode == 1,0,2],
    "INVALID_EXIT_WORD", {mode,count,base,exits}
  ];
  exits[[1,1]]
];

auditFamily[mode_Integer, count_Integer] := Module[
  {width, target, tail, residue, period, r, rPeriod, crestBase, stride,
   crests, entries, normalized, endpoint, paths, prices},
  width = If[mode == 1,2 count+3,3 count+6];
  tail = width+5;
  period = 2^width;
  target = If[mode == 1,
    1+4^count PowerMod[3,1-count,8],
    Mod[(1+124 8^count PowerMod[3,-count,period]) PowerMod[5,-1,period],period]
  ];
  residue = liftFamily[mode,target,width];
  rPeriod = 2^(tail-2);
  r = exponentResidue[residue,tail-2];
  stride = 2^tail;
  require[r > 2 && PowerMod[3,rPeriod,stride] == 1 &&
      exponentResidue[residue+period,tail-2] == r,
    "INVALID_EXPONENT_PERIOD", {mode,count,residue,r,rPeriod}
  ];
  crestBase = PowerMod[3,r-2,stride];
  (* The three crests, in order, are from r, r-1, and r-2. *)
  crests = Table[3^gap {crestBase,stride}-{1,0},{gap,2,0,-1}];
  entries = (First[affineTrace[#,5]] & /@ crests);
  normalized = If[mode == 1,
    (27 {crestBase,stride}-{1,0})/32,
    (9 {crestBase,stride}+{5,0})/32
  ];
  require[Mod[normalized[[1]],period] == target &&
      entries == If[mode == 1,
        {normalized,normalized+{1,0},normalized+{1,0}},
        {9 normalized-{1,0},normalized,normalized}
      ],
    "INVALID_CREST_ENTRY", {mode,count,r,normalized,entries}
  ];
  endpoint = checkReturns[mode,normalized,count];
  paths = (affineTrace[#,tail] & /@ crests);
  require[AllTrue[paths,First[#] == endpoint &] &&
      paths[[1,2]]+1 == paths[[2,2]] && paths[[1,2]]+2 == paths[[3,2]],
    "INVALID_CREST_MERGER", {mode,count,r,endpoint,paths}
  ];
  (* The absolute exponent r cancels from each inverse-price ratio. *)
  prices = Table[3^(gap+paths[[1,2]]-paths[[gap+1,2]])/2^gap,{gap,1,2}];
  require[prices == {1/2,1/4}, "INVALID_INVERSE_PRICES", {mode,count,prices}];
  <|"Returns" -> count, "MBits" -> width, "MResidue" -> residue,
    "MPeriod" -> period, "ExponentResidue" -> r, "ExponentPeriod" -> rPeriod,
    "StepsAfterEachCrest" -> tail, "RelativeInversePrices" -> prices|>
];

maximumReturns = 32;
oddAudits = Table[auditFamily[1,j],{j,1,maximumReturns}];
evenAudits = Table[auditFamily[0,j],{j,0,maximumReturns}];
emit["ODD_M_CONSECUTIVE_PAIR",
  <|"ProgressionsChecked" -> Length[oddAudits],
    "First" -> First[oddAudits], "Last" -> Last[oddAudits]|>];
emit["EVEN_M_OFFSET_MINUS_ONE",
  <|"ProgressionsChecked" -> Length[evenAudits],
    "First" -> First[evenAudits], "Last" -> Last[evenAudits]|>];
