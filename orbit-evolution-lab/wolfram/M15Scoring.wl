(* Inspect the saved experiment. Only the main runs enter the comparison. *)
BeginPackage["OrbitEvolutionLab`M15Scoring`"];
M15ScoringView::usage = "M15ScoringView[] compares four search policies on eight presentations of the 13814 removal theorem.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],
    "..", "examples", "m15", "scoring", "report.json"}]];
methods = {"fresh_random", "evolution", "prefix_eager", "prefix_lazy"};
names = {"Fresh random", "Original evolution", "Gain and motion", "Deferred tables"};
seeds = Range[0, 7];

validQ[r_] := AssociationQ[r] && r["mask"] === Null &&
    NumberQ[r["cpu"]] && 0 < r["cpu"] <= 120 &&
    IntegerQ[r["attempts"]] && r["attempts"] > 0 &&
    IntegerQ[r["tables"]] && r["tables"] >= 0 &&
    SameQ[r["success"], r["status"] === "proved", AssociationQ[r["certificate"]]];

readRuns[path_] := With[{data = Quiet[Check[Import[path, "RawJSON"], $Failed]]},
  If[AssociationQ[data], groupsFor[data["runs"]], $Failed]
];

groupsFor[rows_] := Module[{light},
  If[!ListQ[rows] || !AllTrue[rows, validQ] ||
      Sort[Lookup[#, {"method", "seed"}] & /@ rows] =!= Sort[Tuples[{methods, seeds}]],
    Return[$Failed]];
  light = KeyTake[#, {"method","seed","cpu","attempts","tables","birth","status","success"}] & /@ rows;
  Lookup[GroupBy[SortBy[light, #["seed"] &], #["method"] &], methods]
];

seconds[x_] := NumberForm[x, {7, 2}];
table[labels_, rows_] := Grid[Prepend[rows, Style[#, Bold, RGBColor["#19364B"]] & /@ labels],
  Alignment -> {{Left, {Right}}, Center},
  Spacings -> {1.6, .8}, Dividers -> {None, {False, True}},
  Background -> {None, {White, {RGBColor["#F1F6FA"], White}}}];

totals[group_] := With[{wins = Count[Lookup[group, "success"], True],
    cpu = Total[Lookup[group, "cpu"]]},
  {Row[{wins, " / ", Length[group]}], seconds[cpu], seconds[100 wins/cpu],
   Total[Lookup[group, "attempts"]], Total[Lookup[group, "tables"]]}];

detail[group_, seed_] := With[{r = group[[seed+1]]},
  {If[r["success"], Style["Proof", Bold, RGBColor["#006F6D"]],
      Style[r["status"], RGBColor["#904700"]]],
   seconds[r["cpu"]], r["attempts"], r["tables"],
   If[IntegerQ[r["birth"]], r["birth"], If[r["success"], r["attempts"], "—"]]}];

panel[$Failed] := Style[
  "Expected eight runs for each policy. Check ../examples/m15/scoring/report.json relative to M15Scoring.wl.",
  Darker[Red]];
panel[groups_List] := DynamicModule[{seed = 0},
  Column[{
    table[{"Policy", "Wins", "Total CPU (s)", "Wins / 100 CPU s", "Proposals", "Tables"},
      MapThread[Prepend[totals[#2], #1] &, {names, groups}]],
    Row[{Style["Presentation   ", Bold], SetterBar[Dynamic[seed], seeds]}],
    Dynamic[table[{"Policy", "Outcome", "CPU (s)", "Proposals", "Tables", "Winner proposed at"},
      MapThread[Prepend[detail[#2, seed], #1] &, {names, groups}]], TrackedSymbols :> {seed}]
  }, Spacings -> 1.5]
];

M15ScoringView[] := panel[readRuns[snapshot]];
End[];
EndPackage[];
