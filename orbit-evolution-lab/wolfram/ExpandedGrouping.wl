(* Offline inspection of the expanded 1494 comparison. *)
BeginPackage["OrbitEvolutionLab`ExpandedGrouping`"];
ExpandedGroupingView::usage = "ExpandedGroupingView[] compares six searches by seed and reporting cap.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
    "experiments", "groupings-expanded", "stats.json"}]];
arms = {"uniform", "directed", "random", "neutral", "evolution", "structure"};
names = AssociationThread[arms, {"Uniform", "Directed", "Random", "Neutral", "Archive", "Structure"}];
archives = {"evolution", "structure"};
seeds = Range[0, 7];
caps = {64, 128, 256};
runName[arm_, seed_] := arm <> "-" <> ToString[If[MemberQ[{"uniform", "directed"}, arm], 0, seed]];
run[d_, arm_, seed_] := d["runs"][runName[arm, seed]];
winner[r_, cap_] := r["winners"][ToString[cap]];
pairs[d_, cap_] := Select[d["paired"], #["cap"] === cap &];

validWinnerQ[r_, cap_] := With[{w = winner[r, cap], key = ToString[cap]},
  AssociationQ[w] && MatchQ[Lookup[w, {"rho", "K", "A", "memory", "at", "ancestral_max"}],
    {_String, _String, _Integer, _Integer, _Integer, _Integer}] &&
    1 <= w["memory"] <= cap && MatchQ[w["route"], {__Association}] &&
    Last[w["route"]]["at"] === w["at"] &&
    Max[Lookup[w["route"], "states"]] === w["ancestral_max"] &&
    MatchQ[r["first"][key], Null | _Integer] && MatchQ[r["first_at_most"][key], Null | _Integer]
];
validRunQ[r_] := AssociationQ[r] && IntegerQ[r["parents"]] &&
  MatchQ[Lookup[r["cells"], archives], {_Integer, _Integer}] &&
  MatchQ[Lookup[r["joins"], {"attempts", "distinct"}], {_Integer, _Integer}] &&
  AllTrue[caps, validWinnerQ[r, #] &];
expectedPairs = Sort[Join @@ Table[{arm, #} & /@ DeleteCases[arms, arm], {arm, archives}]];
validPairsQ[rows_] := Sort[Lookup[#, {"arm", "against"}] & /@ rows] === expectedPairs &&
  AllTrue[rows, Function[p, With[{counts = Lookup[p, {"wins", "ties", "losses"}]},
    VectorQ[counts, IntegerQ] && Min[counts] >= 0 && Total[counts] == Length[seeds]]]];
validQ[d_] := AssociationQ[d] && d["code"] === 1494 && d["caps"] === Append[caps, 1024] &&
  AssociationQ[d["runs"]] && Sort[Keys[d["runs"]]] === Union[Flatten[Outer[runName, arms, seeds]]] &&
  AllTrue[Values[d["runs"]], validRunQ] && ListQ[d["paired"]] &&
  AllTrue[caps, validPairsQ[pairs[d, #]] &];
validGraphQ[g_] := AssociationQ[g] && MatchQ[g["moves"], {(1 | -2 | 0)..}] &&
  MatchQ[g["edges"], {{_Integer, _Integer}..}] &&
  0 <= Min[g["edges"]] <= Max[g["edges"]] < Length[g["moves"]];
lineage[paths_, seed_, cap_] := paths["ancestry"][runName["structure", seed] <> "-" <> ToString[cap]];
validLineageQ[d_, paths_, seed_, cap_] := With[{rows = lineage[paths, seed, cap]},
  MatchQ[rows, {__Association}] &&
  KeyTake[rows, {"at", "kind", "parents", "states"}] ===
    (KeyTake[#, {"at", "kind", "parents", "states"}] & /@ winner[run[d, "structure", seed], cap]["route"]) &&
  AllTrue[rows, Function[r, MatchQ[Lookup[r, {"rate", "K", "A", "missing", "shape"}],
    {_String, _String, _Integer, _String, {_Integer, _Integer, _Integer, _Integer}}]]]];
validPathsQ[d_, paths_] := AssociationQ[paths] && paths["word"] === {1, -2, -2, 1, 1, 1} &&
  AssociationQ[paths["ancestry"]] &&
  And @@ Flatten[Table[validLineageQ[d, paths, seed, cap], {seed, seeds}, {cap, caps}]] &&
  AssociationQ[paths["graphs"]] && AllTrue[Values[paths["graphs"]], validGraphQ] &&
  Sort[Keys[paths["graphs"]]] === Union[Flatten[Table[
    winner[r, cap]["sha256"], {r, Values[d["runs"]]}, {cap, caps}]]];
readData[file_] := Quiet[Check[With[{d = Import[file, "RawJSON"],
      paths = Import[FileNameJoin[{DirectoryName[file], "verified", "graphs.json"}], "RawJSON"]},
    If[TrueQ[validQ[d] && validPathsQ[d, paths]], Append[d, "paths" -> paths], $Failed]], $Failed]];

counts[g_, word_] := Length /@ FoldList[Function[{vs, m},
    Union[Last /@ Select[g["edges"], Function[edge,
      MemberQ[vs, First[edge]] && g["moves"][[1 + First[edge]]] == m]]]],
    Range[0, Length[g["moves"]] - 1], word];
survivors[d_, arm_, seed_, cap_] := With[{w = winner[run[d, arm, seed], cap]},
  counts[d["paths"]["graphs"][w["sha256"]], d["paths"]["word"]]];
prefixTable[d_, seed_, cap_] := table[{"Search", "Start", "G", "GS", "GSS", "GSSG", "GSSGG", "GSSGGG"},
  Table[Prepend[Replace[survivors[d, arm, seed, cap],
      0 -> Style[0, Bold, RGBColor["#006F6D"]], {1}], label[arm]], {arm, arms}]];

table[labels_, rows_] := Grid[Prepend[rows, Style[#, Bold, RGBColor["#19364B"]] & /@ labels],
  Alignment -> {{Left, {Right}}, Center}, Spacings -> {1.2, .55},
  Dividers -> {None, {False, True}}, Background -> {None, {White, {RGBColor["#F1F6FA"], White}}}];
label[arm_] := If[MemberQ[archives, arm], Style[names[arm], Bold, RGBColor["#006F6D"]], names[arm]];
hit[attempt_] := Replace[attempt, Null -> "—"];
comparison[d_, seed_, cap_] := table[
  {"Search", "Memory", "ρ", "Allowance K", "A", "Winner at", "First ≤ ¼", "First < ¼", "Ancestry", "Peak"},
  Table[With[{r = run[d, arm, seed], key = ToString[cap]}, With[{w = winner[r, cap]},
    {label[arm], w["memory"], w["rho"], w["K"], w["A"], w["at"],
     hit[r["first_at_most"][key]], hit[r["first"][key]], Length[w["route"]], w["ancestral_max"]}]],
    {arm, arms}]];
outcomes[d_, cap_] := table[{"Search", "Against", "Wins", "Ties", "Losses"},
  Table[{label[p["arm"]], names[p["against"]], p["wins"], p["ties"], p["losses"]},
    {p, pairs[d, cap]}]];
diversity[d_, seed_] := table[{"Search", "Word cells", "Profile cells", "Parents", "Joins", "Admitted"},
  Table[With[{r = run[d, arm, seed]},
    {label[arm], r["cells"]["evolution"], r["cells"]["structure"], r["parents"],
     r["joins"]["attempts"], r["joins"]["distinct"]}], {arm, arms}]];

lineageTable[d_, seed_, cap_] := With[{rows = lineage[d["paths"], seed, cap]},
  With[{keys = DeleteDuplicates[Lookup[rows, "missing"]]},
    table[{"Attempt", "Edit", "Parents", "States", "ρ", "K", "A", "Word set", "G", "S", "Zero", "Largest"},
      Table[Join[{r["at"], r["kind"], Row[r["parents"], ", "], r["states"], r["rate"],
        r["K"], r["A"], First[FirstPosition[keys, r["missing"]]]}, r["shape"]], {r, rows}]]]];

panel[$Failed] := Style["Check stats.json and verified/graphs.json under groupings-expanded.", Darker[Red]];
panel[d_Association] := DynamicModule[{seed = 2, cap = 64},
  Column[{
    Row[{Style["Seed   ", Bold], SetterBar[Dynamic[seed], seeds], Spacer[30],
         Style["Reporting cap   ", Bold], SetterBar[Dynamic[cap], caps]}],
    Dynamic[comparison[d, seed, cap], TrackedSymbols :> {seed, cap}],
    Style["Possible groups after each move   /   Zero rules out the sequence", Bold],
    Dynamic[prefixTable[d, seed, cap], TrackedSymbols :> {seed, cap}],
    Grid[{{Style["Paired rates across all seeds", Bold], Style["Whole-run diversity for this seed", Bold]},
      {Dynamic[outcomes[d, cap], TrackedSymbols :> {cap}],
       Dynamic[diversity[d, seed], TrackedSymbols :> {seed}]}},
      Alignment -> {Left, Top}, Spacings -> {3, .8}],
    OpenerView[{Style["Trace the structural winner and its ancestors", Bold],
      Dynamic[lineageTable[d, seed, cap], TrackedSymbols :> {seed, cap}]}]
  }, Spacings -> 1.4]
];
ExpandedGroupingView[] := panel[readData[snapshot]];
End[];
EndPackage[];
