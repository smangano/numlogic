(* Run with wolframscript -file CollatzCircuitStatistics.wls.
   Uniform N-bit words, including leading zeros. Ticks are untruncated.
   Bit 0 is the units bit. Signs +1 and -1 change only the odd branch. *)
ClearAll[step, check, x, literalCounts, flipCounts, jac, trace];
(* The vector formula halves even inputs and gives (3a+s)/2 for odd a. *)
step[s_, a_] := Quotient[a, 2] + Mod[a, 2] (a + (s + 1)/2);
check[q_] := If[!TrueQ[q], Print["Check failed."]; Exit[1]];
jac[j_] := (2^j - (-1)^j)/3;

(* Minimize each of the n+1 output bits separately, counting occurrences
   once per term. Validate the minimized formula on the complete table. *)
literalCounts[n_, s_] := Module[
  {words = Range[0, 2^n-1], vars = Array[x, n, 0], rows, terms, ys, formulas,
   target, neg, all, profile},
  rows = Reverse /@ IntegerDigits[words, 2, n];
  terms = (And @@ MapThread[If[#1 == 1, #2, Not[#2]] &, {#, vars}]) & /@ rows;
  ys = step[s, words];
  formulas = Table[
    target = Mod[Quotient[ys, 2^j], 2];
    With[{f = BooleanMinimize[Or @@ Pick[terms, target, 1], "DNF"]},
      check[(Boole[f /. Thread[vars -> (# /. {0 -> False, 1 -> True})]] & /@ rows) === target];
      f], {j, 0, n}];
  neg = Count[formulas, Not[_x], Infinity];
  all = Count[formulas, _x, Infinity];
  profile = Table[With[{a = Count[formulas, x[i], Infinity],
                        b = Count[formulas, Not[x[i]], Infinity]},
                       {a-b, b}], {i, 0, n-1}];
  check[Total[profile] === {all-neg, neg}];
  If[n == 8, Print["Signed counts by bit (x0 first), sign ", s, ": ", profile]];
  {n, s, all-neg, neg, all}
];

(* Each undirected edge is counted once per fluctuating output bit. *)
flipCounts[ys_, n_] := Table[
  With[{pairs = Partition[ys, 2^(i+1)]},
    Total[DigitCount[BitXor[Flatten[pairs[[All, 1 ;; 2^i]]],
      Flatten[pairs[[All, 2^i+1 ;; -1]]]], 2, 1]]], {i, 0, n-1}];

trace[n_] := Module[{ys, p, m, pairs, f, dif, counts, rows = {}},
  ys = ConstantArray[Range[0, 2^n-1], 2];
  Do[
    ys = MapThread[step, {{1,-1}, ys}];
    If[MemberQ[{1,2,4,8}, k],
      {p,m} = flipCounts[#, n] & /@ ys;
      If[k == 1,
        check[m-p === Prepend[Table[If[EvenQ[n], (-1)^i, 0], {i, 1, n-1}], Quotient[2^n,3]]];
        pairs = Partition[#, 2] & /@ ys;
        dif = (BitXor[#[[All,1]], #[[All,2]]] &) /@ pairs;
        counts = Table[Total[Mod[Quotient[f, 2^j], 2]], {f, dif}, {j, 0, n-1}];
        check[counts === Transpose[Table[2^(n-1-j) {jac[j], (2^j+2 (-1)^j)/3}, {j, 0, n-1}]]];
        If[n == 8, Print["x0 flip counts out of 128 pairs, bits 0 through 7, plus then minus: ", counts]]
      ];
      AppendTo[rows, {n,k,N[Total[p]/(n 2^(n-1)),7],N[Total[m]/(n 2^(n-1)),7]}]
    ], {k, 1, 8}];
  rows];

Print["Wolfram ", $Version];
Do[check[step[s, Range[0,255]] ===
    Table[If[EvenQ[u], u/2, (3 u+s)/2], {u,0,255}]], {s,{1,-1}}];
Print["N, sign, positive, negative, total literal occurrences in separate minimized DNFs"];
Do[Print[literalCounts[n,s]], {n, 3, 8}, {s, {1,-1}}];
Print["N, ticks, mean output bits changed for a uniform single input flip, plus then minus"];
Do[Print /@ trace[n], {n, 1, 16}];
