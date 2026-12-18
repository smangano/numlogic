(* Run with WolframKernel -noinit -noprompt -script CollatzMersenneTightening.wls.
   Use the shortcut Collatz step throughout. *)

emit[label_String, value_] :=
  WriteString["stdout", label, " ", ToString[value, InputForm], "\n"];

shortcut[n_Integer] := If[EvenQ[n], Quotient[n, 2], Quotient[3 n + 1, 2]];

(* Each state consists of the odd count s, offset c, exponent residue r,
   exponent period p, and word. The inverse formula at depth t is
   (2^t (2^r-1)-c)/3^s. Words are read backwards from the target. *)
reverseSearch[maximumDepth_Integer] := Module[
  {states = {{0, 0, 1, 2, ""}}, rules = {}, children, next, coveredQ,
   s, c, r, p, word, nextModulus, nextOffset, nextPeriod, residue},
  coveredQ[r_, p_] := AnyTrue[rules, Mod[p, #[[5]]] == 0 &&
      Mod[r - #[[4]], #[[5]]] == 0 &];
  Do[
    children = Reap[
      Do[
        {s, c, r, p, word} = state;
        If[! coveredQ[r, p],
          Sow[{s, 2 c, r, p, word <> "E"}];
          nextModulus = 3^(s + 1);
          nextOffset = 2 c + 3^s;
          nextPeriod = 2 3^s;
          Do[
            residue = r + lift p;
            If[Mod[PowerMod[2, residue + t, nextModulus] -
                 PowerMod[2, t, nextModulus] - nextOffset, nextModulus] == 0,
              Sow[{s + 1, nextOffset, residue, nextPeriod, word <> "O"}]
            ],
            {lift, 0, Quotient[nextPeriod, p] - 1}
          ]
        ],
        {state, states}
      ]
    ][[2]];
    next = If[children === {}, {}, First[children]];
    states = Reap[
      Do[
        {s, c, r, p, word} = state;
        If[! coveredQ[r, p],
          If[3^s > 2^t, AppendTo[rules, {t, s, c, r, p, word}], Sow[state]]
        ],
        {state, next}
      ]
    ][[2]];
    states = If[states === {}, {}, First[states]],
    {t, 1, maximumDepth}
  ];
  <|"Rules" -> rules, "UnresolvedWithOddSteps" -> Count[states, state_ /; First[state] > 0]|>
];

affineCertificate[{t_, s_, c_, r_, p_, _}] := Module[
  {modulus = 3^s, target, base},
  target = Mod[PowerMod[2, r, modulus] - 1, modulus];
  base = Quotient[2^t target - c, modulus];
  If[2^t target - c != modulus base || ! (0 < base < target) ||
     2^t >= modulus || PowerMod[2, p, modulus] != 1 ||
     Nest[shortcut, base, t] != target ||
     Count[Most[NestList[shortcut, base, t]], _?OddQ] != s,
    emit["INVALID_REVERSE_RULE", {t, s, c, r, p}]; Exit[1]
  ];
  {r, p, t, base}
];

(* Count the covered odd classes over one full period, including overlap checks. *)
classCoverage[rules_List] := Module[
  {period = Apply[LCM, rules[[All, 5]]], hits = 0, matches},
  Do[
    matches = Count[rules, rule_ /; Mod[r - rule[[4]], rule[[5]]] == 0];
    If[matches > 1, emit["OVERLAPPING_REVERSE_RULES", r]; Exit[1]];
    If[matches == 1, hits++],
    {r, 1, period - 1, 2}
  ];
  hits / (period / 2)
];

(* For s>=1 the cylinder measure times the contraction ratio is 3/2^t.
   After either inverse branch that product halves. An odd branch refines
   at most one lift out of three. In fact 2^(2*3^(s-1)) is 1+3^s modulo
   3^(s+1), by induction from 4 and cubing, so the lifts give three
   distinct powers of 2 modulo 3^(s+1). Thus the total weight at all first contractions
   below a state is at most its weight. Each contracting cylinder has
   measure smaller than its weight.

   The only zero-odd prefix is all E. Its first O may occur after any odd
   number k of E steps. Sum the remaining weights 3/2^(k+1) over those k. *)
allDepthCoverageBound[horizon_Integer, search_Association] := Module[
  {firstOdds = If[OddQ[horizon], horizon, horizon + 1]},
  classCoverage[search["Rules"]] +
    search["UnresolvedWithOddSteps"] 3/2^horizon + 2/2^firstOdds
];

(* Audit all unequal-exponent pairs in this finite sample. Check the sharper
   rigidity hypothesis with integer powers, just as in the Lean statement. *)
collisionAudit[maxExponent_Integer, horizon_Integer] := Module[
  {records, groups, pairs, distinct, inBound, offDiagonal, violations},
  records = Flatten[Table[
    MapIndexed[{r, First[#2] - 1, #1} &, NestList[shortcut, 3^r - 1, horizon]],
    {r, 1, maxExponent, 2}
  ], 1];
  groups = GatherBy[records, Last];
  pairs = Flatten[Subsets[#, {2}] & /@ groups, 1];
  distinct = Select[pairs, #[[1, 1]] < #[[2, 1]] &];
  inBound = Select[distinct,
    18^Max[#[[1, 2]], #[[2, 2]]] <= 3^#[[2, 1]] &];
  offDiagonal = Select[distinct, #[[1, 2]] != #[[2, 2]] &];
  violations = Select[inBound, #[[1, 2]] != #[[2, 2]] &];
  If[violations =!= {}, emit["RIGIDITY_VIOLATION", First[violations]]; Exit[1]];
  <|"OddExponentsThrough" -> maxExponent, "Horizon" -> horizon,
    "Matches" -> Length[distinct], "UnequalTailMatches" -> Length[offDiagonal],
    "MatchesInRigidityRange" -> Length[inBound],
    "Violations" -> Length[violations]|>
];

(* A pair {b, a} represents b + a n for every n >= 0. *)
affineOrbit[initial_List, steps_Integer] := NestList[
  Function[state,
    If[OddQ[state[[2]]], emit["UNFIXED_PARITY", state]; Exit[1]];
    {shortcut[state[[1]]], If[OddQ[state[[1]]], 3, 1] state[[2]]/2}
  ],
  initial, steps
];

affineIntersectionQ[{b_, a_}, {d_, c_}] := If[a == c,
  b == d,
  With[{n = (d-b)/(a-c)}, IntegerQ[n] && n >= 0]
];

(* Lift the odd coefficient of r+1=2^54 b one bit at a time.
   Repeated squaring gives v2(3^(2^(54+j))-1)=56+j, so adding
   2^j to b toggles exactly the next bit of the normalized quotient.
   The residue and period checks certify a full exponent progression. *)
shellExponentRule[base_Integer, bits_Integer] := Module[
  {width = 26 + bits, modulus, target, coefficient = 1, exponent, period},
  modulus = 2^(56 + width);
  target = Mod[2^67 (1 + 2^15 base) PowerMod[3^11, -1, modulus] -
    (2^56 - 1), modulus];
  Do[
    If[PowerMod[3, 2^54 coefficient, 2^(56 + j)] != Mod[target, 2^(56 + j)],
      coefficient += 2^(j-1)
    ],
    {j, 2, width}
  ];
  exponent = 2^54 coefficient - 1;
  period = 2^(54 + width);
  If[Mod[exponent + 1, 2^55] != 2^54 ||
     PowerMod[3, exponent + 1, modulus] != target ||
     PowerMod[3, period, modulus] != 1,
    emit["INVALID_EXPONENT_PROGRESSION", {base, exponent, period}]; Exit[1]
  ];
  {exponent, period}
];

(* Split each CRT subclass by one more bit, so every parity decision
   through the old return-plus-exit horizon is fixed. *)
smallerAncestorAudit[w_List, ancestor_List, join_Integer, horizon_Integer] := Module[
  {witness, left, right, match, base, stride, u},
  witness = Last[affineOrbit[w, join]];
  If[witness =!= Last[affineOrbit[ancestor, 2]] ||
     ! (And @@ MapThread[Less, {ancestor, w}]) ||
     ! (And @@ MapThread[Greater, {witness, w}]),
    emit["INVALID_ANCESTOR_RULE", {w, ancestor}]; Exit[1]
  ];
  {base, stride} = w;
  u = (2 w - {11, 0})/9;
  If[! VectorQ[u, IntegerQ] || Mod[u[[1]], 27] != 9 || Mod[u[[2]], 27] != 0,
    emit["INVALID_COMPRESSED_RESIDUE", u]; Exit[1]
  ];
  Do[
    left = affineOrbit[{base + lift stride, 2 stride}, horizon];
    right = affineOrbit[{9 (base + lift stride) + 1, 18 stride}, horizon];
    match = Or @@ MapThread[affineIntersectionQ, {left, right}];
    If[match, emit["UNEXPECTED_EQUAL_CLOCK_MERGER", {w, lift}]; Exit[1]],
    {lift, 0, 1}
  ];
  <|"BaseAndStride" -> w, "Ancestor" -> ancestor, "Join" -> witness,
    "JoinClocks" -> {join, 2}, "NoEqualClockMergerThrough" -> horizon,
    "MersenneExponentAndPeriod" -> shellExponentRule[base, IntegerExponent[stride, 2]]|>
];

(* Verify whole affine trajectories across every decrease of the smaller
   base and check that the last step is the first merge. *)
auditPairReturns[base_Integer, stride_Integer, prelude_Integer, offset_Integer,
    steps_Integer, k_Integer, depth_Integer] := Module[{left, right, bases},
  left = affineOrbit[{base, stride}, depth];
  right = affineOrbit[{9 base+1, 9 stride}, depth];
  bases = Table[
    With[{pair = Sort[{left[[t+1]], right[[t+1]]}]},
      If[pair[[2]] =!= 9 pair[[1]] + {offset, 0},
        emit["PAIR_SHAPE_LOST", {prelude, k, t}]; Exit[1]
      ];
      pair[[1]]
    ],
    {t, prelude, prelude + steps k, steps}
  ];
  If[! (And @@ MapThread[Less, {First[bases], {base, stride}}]) ||
     ! (And @@ (And @@ MapThread[Greater, #] & /@ Partition[bases, 2, 1])) ||
     Last[left] =!= Last[right] || affineIntersectionQ[left[[-2]], right[[-2]]],
    emit["INVALID_INDUCTIVE_EXIT", {prelude, k}]; Exit[1]
  ];
];

inductiveExitAudit[prelude_Integer, root_Integer, slope_Integer, k_Integer] := Module[
  {modulus = 32 64^k, quotient, depth, stride, prefix, base},
  quotient = Mod[(1 + 16 64^k - 55 37540) PowerMod[55 slope, -1, modulus], modulus];
  depth = prelude + 6 k + 5;
  stride = 2^depth;
  prefix = root + 2^prelude quotient;
  base = prefix + stride Mod[(131752 - prefix) PowerMod[stride, -1, 3^11], 3^11];
  auditPairReturns[base, stride 3^11, prelude, 1, 6, k, depth];
  <|"Returns" -> k, "FirstMergeClock" -> depth,
    "MersenneExponentAndPeriod" -> shellExponentRule[prefix, depth]|>
];

(* The offset-two base is odd and its slope has valuation one. Dividing
   the congruence by two leaves an invertible coefficient. *)
offsetTwoExitAudit[prelude_Integer, root_Integer, d_Integer, slope_Integer,
    steps_Integer, coefficient_Integer, constant_Integer, k_Integer] := Module[
  {modulus = 2^(steps (k+1)-1), quotient, depth, stride, prefix, base},
  quotient = Mod[(constant + modulus - coefficient d)/2 *
    PowerMod[coefficient slope/2, -1, modulus], modulus];
  depth = prelude + steps (k+1);
  stride = 2^depth;
  prefix = root + 2^(prelude+1) quotient;
  base = prefix + stride Mod[(131752 - prefix) PowerMod[stride, -1, 3^11], 3^11];
  auditPairReturns[base, stride 3^11, prelude, 2, steps, k, depth];
  <|"ReturnLength" -> steps, "Returns" -> k, "FirstMergeClock" -> depth,
    "MersenneExponentAndPeriod" -> shellExponentRule[prefix, depth]|>
];

(* Track first hits on each affine cylinder of odd offset-two bases.
   A decrease is recorded only for a new offset-one or offset-two pair
   whose smaller base decreases for every nonnegative lift. *)
offsetTwoFrontier[horizon_Integer] := Module[
  {states = {{1, {3, 2}, {27, 17}}}, hits = {0, 0, 0}, children, tag, branch,
   x, left, right, low, high, displacement, kind},
  branch[{a_, b_}, bit_] := With[{v = a bit + b},
    {If[OddQ[v], 3 a, a], shortcut[v]}
  ];
  tag[n_] := If[left === right, 1,
    {low, high} = Sort[{left, right}];
    displacement = high[[2]] - 9 low[[2]];
    If[high[[1]] == 9 low[[1]] && 0 < low[[2]] < x &&
       low[[1]] < 2^n && MemberQ[{1, 2}, displacement], 1 + displacement, 0]
  ];
  Do[
    children = Reap[Do[
      {x, left, right} = state;
      kind = tag[n];
      If[kind > 0,
        hits[[kind]] += 2^(horizon-n),
        If[n == horizon,
          Sow[state],
          Do[Sow[{x + bit 2^n, branch[left, bit], branch[right, bit]}], {bit, 0, 1}]
        ]
      ],
      {state, states}
    ]][[2]];
    states = If[children === {}, {}, First[children]],
    {n, 1, horizon}
  ];
  <|"OddResidues" -> 2^(horizon-1), "Merged" -> hits[[1]],
    "ReducedToOffsetOne" -> hits[[2]], "ReducedToOffsetTwo" -> hits[[3]],
    "Unclassified" -> Length[states]|>
];

search = reverseSearch[14];
rules = search["Rules"];
checkedRules = affineCertificate /@ rules;
leanRules = Pick[checkedRules, (# <= 11 & /@ rules[[All, 1]]), True];
emit["LEAN_RULES", leanRules];
emit["REVERSE_COVERAGE_THROUGH_11", classCoverage[Select[rules, First[#] <= 11 &]]];
emit["REVERSE_COVERAGE_THROUGH_14", classCoverage[rules]];
emit["UNRESOLVED_REVERSE_PREFIXES_WITH_ODD_STEPS", search["UnresolvedWithOddSteps"]];
emit["ALL_DEPTH_REVERSE_COVERAGE_BOUND", allDepthCoverageBound[14, search]];
emit["COLLISION_AUDIT", collisionAudit[257, 24]];
emit["ELEVEN_STEP_SMALLER_ANCESTOR", smallerAncestorAudit[
  {5185047295, 2^15 3^11}, {2768481063, 2^3 3^18}, 14, 16]];
emit["TWELVE_STEP_SMALLER_ANCESTOR", smallerAncestorAudit[
  {2509419007, 2^16 3^11}, {2009802015, 2^3 3^19}, 15, 17]];
inductiveExits = Flatten[Table[
  {inductiveExitAudit[18, 166655, 59049, k], inductiveExitAudit[19, 111103, 177147, k]},
  {k, 0, 32}
]];
emit["INDUCTIVE_EXIT_AUDIT", <|"ProgressionsChecked" -> Length[inductiveExits],
  "LongestInduction" -> Last[inductiveExits]|>];
offsetTwoExits = Flatten[Table[
  {offsetTwoExitAudit[17, 35583, 16031, 118098, 7, 101, 7, k],
   offsetTwoExitAudit[18, 373247, 252227, 354294, 7, 101, 7, k],
   offsetTwoExitAudit[17, 35583, 16031, 118098, 8, 175, 53, k],
   offsetTwoExitAudit[18, 373247, 252227, 354294, 8, 175, 53, k]},
  {k, 0, 32}
]];
emit["OFFSET_TWO_EXIT_AUDIT", <|"ProgressionsChecked" -> Length[offsetTwoExits],
  "LongestInduction" -> KeyTake[Last[offsetTwoExits], {"ReturnLength", "Returns", "FirstMergeClock"}]|>];
emit["OFFSET_TWO_FRONTIER_THROUGH_16", offsetTwoFrontier[16]];
