(* /Applications/Wolfram.app/Contents/MacOS/WolframKernel \
     -noinit -noprompt -script CollatzMersenneAfterShadowExperiments.wls

   Each output certifies one refinement of the odd parameter u in each
   post-shadow pair. It makes no assertion about the other refinements. *)
Get[FileNameJoin[{DirectoryName[$InputFileName], "CollatzMersenneHardFamilyExperiments.wls"}]];

(* A reference with odd denominator 3^e is even exactly when its
   numerator is even. As long as e is positive and the numerator is
   prime to 3, an odd step clears one factor of 3 from the denominator.
   The quantity |numerator|+3^e is at most 11*3^deficit initially.
   Each odd step at least halves it and each even step decreases it.
   This bounds the preceding run of halvings at each positive e. *)
referenceToInteger[offset_Integer, deficit_Integer] := Module[
  {denominator = 3^deficit, numerator, steps = 0, evens},
  numerator = offset denominator+1;
  Do[
    require[Mod[numerator,3] != 0,
      "INVALID_REFERENCE_NUMERATOR", {offset,deficit,oddStep,numerator}];
    evens = IntegerExponent[Abs[numerator],2];
    require[evens < 2 deficit+4,
      "REFERENCE_EVEN_BOUND", {offset,deficit,oddStep,evens}];
    numerator = Quotient[numerator,2^evens];
    denominator = Quotient[denominator,3];
    numerator = Quotient[numerator+denominator,2];
    steps += evens+1,
    {oddStep,1,deficit}
  ];
  {steps,numerator}
];

constructExit[d_Integer, b_Integer] := Module[
  {scale = 3^(2 d+6), deficit, offset, reference, holding, width, residue,
   pair, trace, clock, separation, before, low, lift, returns = 2 d+5,
   terminal, extraBits, remaining, entry, next, endings, advance, choose, refine,
   sourcePair},
  {deficit,offset} = Switch[b,0,{d,-10},1,{d+1,-5},2,{d+1,-7}];
  reference = referenceToInteger[offset,deficit];
  holding = reference[[1]];
  If[deficit == 0,
    (* A = 3 modulo four gives equal slopes and distance seven in two steps. *)
    width = 2; residue = 3; clock = 2,
    width = holding;
    residue = PowerMod[3^(d+b) scale,-1,2^width];
    clock = b+holding
  ];
  sourcePair[] := With[{a = scale 2^b {residue,2^width}},
    {3^d a-{1,0},a-{10,0}}];
  pair = (First[affineTrace[#,clock]] & /@ sourcePair[]);
  separation[] := Abs[pair[[1,1]]-pair[[2,1]]];
  require[pair[[1,2]] == pair[[2,2]] && OddQ[pair[[1,2]]] &&
      separation[] == If[deficit == 0,7,Abs[reference[[2]]]],
    "INVALID_BALANCE", {d,b,reference,clock,pair}];

  (* A new bit of u's free quotient chooses the next parity at its
     current smaller-slope member. Both slopes stay odd after the step. *)
  advance[bit_Integer] := (
    pair = (First[affineTrace[{#[[1]]+bit #[[2]],2 #[[2]]},1]] & /@ pair);
    residue += bit 2^width;
    width++;
    clock++
  );
  choose[parity_Integer] := (
    low = First[SortBy[pair,Reverse]];
    advance[Mod[parity-low[[1]],2]]
  );
  refine[bits_Integer, value_Integer] := (
    pair = ({#[[1]]+value #[[2]], 2^bits #[[2]]} & /@ pair);
    residue += value 2^width;
    width += bits
  );

  While[separation[] > 1,
    before = separation[];
    If[EvenQ[before], choose[0],
      choose[If[Mod[before,4] == 1,1,0]];
      choose[1]
    ];
    require[pair[[1,2]] == pair[[2,2]] && separation[] < before,
      "INVALID_OFFSET_REDUCTION", {d,b,before,pair}]
  ];

  low = First[Sort[pair]];
  If[separation[] == 0,
    (* A simultaneous even run reduces the scale after an early merger. *)
    extraBits = returns;
    lift = Mod[-low[[1]] PowerMod[low[[2]],-1,2^extraBits],2^extraBits];
    refine[extraBits,lift];
    clock += extraBits,
    (* At distance one, force shrinking returns and the 4-modulo-8 exit. *)
    extraBits = 2 returns+3;
    terminal = 1+4^returns PowerMod[3,1-returns,8];
    lift = Mod[(terminal-low[[1]]) PowerMod[low[[2]],-1,2^extraBits],2^extraBits];
    refine[extraBits,lift];
    entry = First[Sort[pair]];
    Do[
      next = (3 entry+{1,0})/4;
      require[Mod[entry[[1]],4] == 1 &&
          And @@ MapThread[Less,{next,entry}] &&
          First[affineTrace[entry,2]] == next &&
          First[affineTrace[entry+{1,0},2]] == next+{1,0},
        "INVALID_ADJACENT_RETURN", {d,b,adjacentStep,entry,next}];
      entry = next,
      {adjacentStep,1,returns}
    ];
    require[Mod[entry[[1]],8] == 4 &&
        First[affineTrace[entry,3]] == First[affineTrace[entry+{1,0},3]],
      "INVALID_ADJACENT_EXIT", {d,b,entry}];
    clock += extraBits
  ];

  endings = (affineTrace[#,clock] & /@ sourcePair[]);
  require[endings[[1,1]] == endings[[2,1]] &&
      endings[[1,2]]+d == endings[[2,2]] &&
      endings[[1,1,1]] < scale 2^b residue-10 &&
      endings[[1,1,2]] < scale 2^(b+width),
    "INVALID_REFINED_MERGER", {d,b,clock,residue,width,endings}
  ];
  <|"Gap" -> d, "ResidualValuation" -> b, "QuotientResidue" -> residue,
    "QuotientBits" -> width, "StepsAfterShadow" -> clock,
    "SlopeRelativeToA" -> endings[[1,1,2]]/(scale 2^(b+width))|>
];

replayHardExponent[exit_Association, mode_Integer] := Module[
  {d = exit["Gap"], b = exit["ResidualValuation"], shift, zBits, zResidue,
   width, desired, residue, tail, r, stride, base, paths, prices},
  shift = 3 (d+2)+b;
  zBits = shift+exit["QuotientBits"];
  zResidue = 2^shift exit["QuotientResidue"]-1;
  width = zBits+2 mode;
  desired = If[mode == 0,zResidue,4 zResidue-1];
  residue = liftFamily[mode,desired,width];
  tail = 5+width;
  require[tail == 5+2 mode+3 (d+2)+exit["StepsAfterShadow"],
    "MISMATCHED_SHADOW_CLOCK", {d,b,exit,tail}];
  r = exponentResidue[residue,tail-2];
  stride = 2^tail;
  base = PowerMod[3,r-2,stride];
  paths = Table[affineTrace[3^gap {base,stride}-{1,0},tail],{gap,2,0,-1}];
  require[r > 2 && PowerMod[3,2^(tail-2),stride] == 1 &&
      paths[[1,1]] == paths[[2,1]] && paths[[1,1]] == paths[[3,1]] &&
      paths[[1,2]]+1 == paths[[2,2]] && paths[[1,2]]+2 == paths[[3,2]],
    "INVALID_HARD_SHADOW_REPLAY", {d,b,mode,r,tail,paths}];
  prices = Table[3^(gap+paths[[1,2]]-paths[[gap+1,2]])/2^gap,{gap,1,2}];
  require[prices == {1/2,1/4}, "INVALID_SHADOW_PRICES", {d,b,mode,prices}];
  <|"MBits" -> width, "MResidue" -> residue, "MParity" -> mode,
    "StepsAfterEachCrest" -> tail, "RelativeInversePrices" -> prices|>
];

maximumGap = 32;
exitAudits = Flatten[Table[
  With[{result = constructExit[d,b]}, Join[result,
    <|"HardExponentProgressions" -> Table[replayHardExponent[result,mode],{mode,0,1}]|>]],
  {d,0,maximumGap},{b,0,2}
],1];
emit["AFTER_SHADOW_EXITS", <|
  "NormalizedRefinementsChecked" -> Length[exitAudits],
  "HardExponentProgressionsChecked" -> 2 Length[exitAudits],
  "LongestQuotientRefinement" -> First[MaximalBy[exitAudits,#["QuotientBits"] &]]
|>];

(* Force an additional exact all-even run of length delay on A-10.
   Lower and higher dyadic slopes below are ordered independently of
   their starting labels. The odd quotient v is still free to refine. *)
nestedEvenExit[d_Integer, delay_Integer] := Module[
  {scale = 3^(2 d+6), anchor, deficit, offset, extraOdd, denominator, numerator,
   holding = 0, run, vBits, vResidue, width, residue, clock, pair, separation,
   sourcePair, take, before, low, exitLift, endings, a, result},
  anchor = affineTrace[{10 3^d-1,0},delay];
  deficit = d+anchor[[2]];
  offset = anchor[[1,1]];
  extraOdd = If[OddQ[offset],0,1];
  require[deficit > 0 && Mod[offset,3] != 0,
    "INVALID_NESTED_ANCHOR", {d,delay,anchor}];
  denominator = 3^deficit;
  numerator = If[extraOdd == 0,-offset,(denominator-3 offset-1)/2];
  Do[
    require[IntegerQ[numerator] && Mod[numerator,3] != 0,
      "INVALID_NESTED_REFERENCE", {d,delay,oddStep,numerator}];
    run = IntegerExponent[Abs[numerator],2];
    numerator = Quotient[numerator,2^run];
    denominator = Quotient[denominator,3];
    numerator = Quotient[numerator+denominator,2];
    holding += run+1,
    {oddStep,1,deficit}
  ];
  vBits = holding+extraOdd;
  vResidue = Mod[If[extraOdd == 0,-offset,-3 offset-1]
    PowerMod[3,-deficit-extraOdd,2^vBits],2^vBits];
  width = delay-1+vBits;
  residue = Mod[(5+2^(delay-1) vResidue) PowerMod[scale,-1,2^width],2^width];
  clock = delay+vBits;
  sourcePair[] := With[{a = 2 scale {residue,2^width}},
    {3^d a-{1,0},a-{10,0}}];
  a = 2 scale residue;
  require[OddQ[residue] && IntegerExponent[a-10,2] == delay,
    "INVALID_NESTED_DELAY", {d,delay,a,residue}];
  pair = (First[affineTrace[#,clock]] & /@ sourcePair[]);
  separation[] := Abs[pair[[1,1]]-pair[[2,1]]];
  require[pair[[1,2]] == pair[[2,2]] && OddQ[pair[[1,2]]] &&
      separation[] == Abs[numerator],
    "INVALID_NESTED_BALANCE", {d,delay,clock,pair,numerator}];

  take[parity_Integer] := Module[{bit},
    low = First[SortBy[pair,Reverse]];
    bit = Mod[parity-low[[1]],2];
    pair = (First[affineTrace[{#[[1]]+bit #[[2]],2 #[[2]]},1]] & /@ pair);
    residue += bit 2^width;
    width++;
    clock++
  ];
  While[separation[] > 1,
    before = separation[];
    If[EvenQ[before],take[0],take[If[Mod[before,4] == 1,1,0]]; take[1]];
    require[pair[[1,2]] == pair[[2,2]] && separation[] < before,
      "INVALID_NESTED_OFFSET_REDUCTION", {d,delay,before,pair}]
  ];
  If[separation[] == 1,
    low = First[Sort[pair]];
    exitLift = Mod[(4-low[[1]]) PowerMod[low[[2]],-1,8],8];
    residue += 2^width exitLift;
    width += 3;
    clock += 3
  ];
  endings = (affineTrace[#,clock] & /@ sourcePair[]);
  require[endings[[1,1]] == endings[[2,1]] &&
      endings[[1,2]]+d == endings[[2,2]],
    "INVALID_NESTED_MERGER", {d,delay,clock,residue,width,endings}];
  result = <|"Gap" -> d, "ResidualValuation" -> 1, "ExtraEvenRun" -> delay,
    "QuotientResidue" -> residue, "QuotientBits" -> width, "StepsAfterShadow" -> clock|>;
  Join[result,<|"HardExponentProgressions" -> Table[replayHardExponent[result,mode],{mode,0,1}]|>]
];

nestedAudits = Flatten[Table[nestedEvenExit[d,delay],{d,{0,1,8,32}},{delay,{16,32,64}}],1];
emit["NESTED_EVEN_DELAY_EXITS", <|
  "NormalizedRefinementsChecked" -> Length[nestedAudits],
  "HardExponentProgressionsChecked" -> 2 Length[nestedAudits],
  "LongestQuotientRefinement" -> First[MaximalBy[nestedAudits,#["QuotientBits"] &]]
|>];
