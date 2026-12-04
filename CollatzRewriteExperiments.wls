(* Run with WolframKernel -noinit -noprompt -script CollatzRewriteExperiments.wls. *)

emit[label_String, value_] :=
  WriteString["stdout", label, " ", ToString[value, InputForm], "\n"];

shortcut[n_Integer] := If[EvenQ[n], Quotient[n, 2], Quotient[3 n + 1, 2]];

(* The period of 2 modulo 3^d is 2*3^(d-1). An odd logarithm lifts
   one ternary digit at a time. *)
oddExponentResidue[value_Integer, depth_Integer] := Module[{r = 1, p = 2, lifts},
  If[Mod[value, 3] != 2, Return[Missing["NoOddExponent"]]];
  Do[
    lifts = Select[r + p Range[0, 2], PowerMod[2, #, 3^d] == Mod[value, 3^d] &];
    If[Length[lifts] != 1, emit["INVALID_LIFT", {value, d, lifts}]; Exit[1]];
    r = First[lifts];
    p *= 3,
    {d, 2, depth}
  ];
  {r, p}
];

(* Compare the point j steps up the initial odd run to a reverse word
   of length u. The reverse word has odd count s and offset c.
   Its ancestor is (3^j*2^(r+u-j)-2^u-c)/3^s.
   A uniform strict reduction needs 3^(s-j)>2^(u-j). *)
scanRewrites[totalBudget_Integer] := Module[
  {states = {{0, 0, ""}}, statesByLength, rules = {}, s, c, word, exponent,
   r, p, target, u, j, modulus, state, total},
  statesByLength = Rest[NestList[
    Function[level, Flatten[
      ({{#[[1]], 2 #[[2]], #[[3]] <> "E"},
        {#[[1]] + 1, 2 #[[2]] + 3^#[[1]], #[[3]] <> "O"}} &) /@ level, 1]],
    states, totalBudget]];
  Do[
    u = total - j;
    Do[
      {s, c, word} = state;
      If[s > j && 3^(s-j) > 2^(u-j) && Mod[2^u+c, 3^j] == 0,
        modulus = 3^(s-j);
        target = Mod[Quotient[2^u+c, 3^j] * PowerMod[2, j-u, modulus], modulus];
        exponent = oddExponentResidue[target, s-j];
        If[! MissingQ[exponent],
          {r, p} = exponent;
          If[! AnyTrue[rules, Mod[p, #[[2]]] == 0 && Mod[r-#[[1]], #[[2]]] == 0 &],
            AppendTo[rules, {r, p, j, u, s, c, word}]
          ]
        ]
      ],
      {state, statesByLength[[u]]}
    ],
    {total, 1, totalBudget},
    {j, 0, Quotient[total-1, 2]}
  ];
  rules
];

verifyRewrite[{residue_, period_, j_, u_, s_, c_, word_}] := Module[
  {r = residue, n, target, numerator, a, modulus = 3^(s-j)},
  While[r < j, r += period];
  n = 2^r-1;
  target = Nest[shortcut, n, j];
  numerator = 2^u target-c;
  If[numerator <= 0,
    r += period;
    n = 2^r-1;
    target = Nest[shortcut, n, j];
    numerator = 2^u target-c
  ];
  a = Quotient[numerator, 3^s];
  If[Mod[numerator, 3^s] != 0 || ! (0 < a < n) ||
     Nest[shortcut, a, u] != target ||
     PowerMod[2, period, modulus] != 1 ||
     StringJoin[If[OddQ[#], "O", "E"] & /@ Most[NestList[shortcut, a, u]]] !=
       StringReverse[word],
    emit["INVALID_REWRITE", {residue, period, j, u, word}]; Exit[1]
  ]
];

rules = scanRewrites[13];
Scan[verifyRewrite, rules];
direct = Select[rules, #[[3]] == 0 &];
combined = Select[rules, #[[3]] > 0 &];
period = Apply[LCM, rules[[All, 2]]];
counts = Table[Count[rules, rule_ /; Mod[r-rule[[1]], rule[[2]]] == 0],
  {r, 1, period-1, 2}];
If[Max[counts] > 1, emit["OVERLAPPING_RULES", Max[counts]]; Exit[1]];
emit["DIRECT_RULES", Length[direct]];
emit["ASCENT_REWRITES", combined];
emit["ASCENT_RESIDUE_SHARE", Total[2/combined[[All, 2]]]];
emit["TOTAL_RESIDUE_SHARE", Total[counts]/Length[counts]];
emit["SEED_IDENTITY", {Nest[shortcut, 927, 10], shortcut[1321]}];
