(* Offline inspection of the saved 1494 grouping comparison. *)
BeginPackage["OrbitEvolutionLab`GroupingPilot`"];
GroupingPilotView::usage = "GroupingPilotView[] compares the 1494 winners and traces inputs through their readers.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName], "..",
    "experiments", "groupings-1494", "verified", "view.json"}]];
arms = {"uniform", "directed", "random", "neutral", "evolution"};
names = {"Uniform", "Directed", "Random", "Neutral", "Evolution"};
seeds = Range[0, 7];
caps = {16, 32, 64};
runName[arm_, seed_] := arm <> "-" <> ToString[If[MemberQ[{"uniform","directed"}, arm], 0, seed]];
run[d_, arm_, seed_] := d["runs"][runName[arm, seed]];
champion[r_, cap_] := r["champions"][ToString[cap]];

validWinnerQ[d_, r_, cap_] := Module[{c = champion[r, cap], w, a},
  If[!AssociationQ[c], Return[False]];
  w = d["readers"][c["id"]];
  a = r["lineage"][c["id"]];
  AssociationQ[w] && AssociationQ[a] && a["attempt"] === c["attempt"] &&
    c["rate"] === w["rate"] && c["K"] === w["K"] && c["A"] === w["A"] &&
    Length[w["reader"]["step"]] == c["total"] <= cap && Length[w["cycle"]] > 0
];
validQ[d_] := AssociationQ[d] && d["code"] === 1494 && TrueQ[d["complete"]] &&
  MatchQ[d["scanner"], {Repeated[{0|1|2, 0|1}, {6}]}] &&
  AssociationQ[d["readers"]] && AssociationQ[d["runs"]] &&
  Sort[Keys[d["runs"]]] === Union[Flatten[Outer[runName, arms, seeds]]] &&
  And @@ Flatten[Table[validWinnerQ[d, r, cap], {r, Values[d["runs"]]}, {cap, caps}]];
readData[file_] := Quiet[Check[With[{d = Import[file, "RawJSON"]},
  If[TrueQ[validQ[d]], d, $Failed]], $Failed]];

(* The scanner reads two flush zeros and discards its first output.
   The reader consumes only the canonical input bits. All saved indices start at 0. *)
bits[0] = {};
bits[x_] := Reverse[IntegerDigits[x, 2]];
advance[scanner_, x_] := Module[{path},
  path = FoldList[scanner[[1 + 2 First[#1] + #2]] &, {0, 0}, Join[bits[x], {0, 0}]];
  FromDigits[Reverse[path[[3 ;;, 2]]], 2]
];
states[reader_, x_] := With[{step = reader["step"]},
  FoldList[step[[#1 + 1, #2 + 1]] &, 0, bits[x]]];
vertex[reader_, x_] := reader["label"][[Last[states[reader, x]] + 1]];
move[reader_, v_] := Switch[reader["moves"][[v + 1]], 1, "G", -2, "S", 0, "Z"];
ancestors[lineage_, uid_] := SortBy[
  FixedPoint[Union[#, Flatten[Lookup[Lookup[lineage, #], "parents"]]] &, {uid}],
  lineage[#]["attempt"] &];

table[labels_, rows_] := Grid[Prepend[rows, Style[#, Bold, RGBColor["#19364B"]] & /@ labels],
  Alignment -> {{Left, {Right}}, Center}, Spacings -> {1.5, .6},
  Dividers -> {None, {False, True}}, Background -> {None, {White, {RGBColor["#F1F6FA"], White}}}];
trail[list_] := Row[list, " → "];
comparison[d_, seed_, cap_, arm_] := table[
  {"Search", "Rate", "K", "A", "States", "Groups", "Edges", "Attempt"},
  MapThread[Prepend[Lookup[champion[run[d, #1, seed], cap],
    {"rate","K","A","total","vertices","edges","attempt"}],
    If[arm === #1, Style[#2, Bold, RGBColor["#006F6D"]], #2]] &, {arms, names}]];

trace[scanner_, reader_, input_] := Module[{xs, vs},
  If[!StringMatchQ[input, RegularExpression["[0-9]+"]],
    Return[Style["Enter a nonnegative decimal integer.", RGBColor["#904700"]]]];
  xs = NestList[advance[scanner, #] &, FromDigits[input], 6];
  vs = vertex[reader, #] & /@ xs;
  Column[{Row[{Style["Reader states   ", Bold], trail[states[reader, First[xs]]]}],
    table[{"x", "Group", "Move", "F(x)", "Next group"},
      Table[{xs[[i]], vs[[i]], move[reader, vs[[i]]], xs[[i+1]], vs[[i+1]]}, {i, 6}]]}]
];
grouping[reader_] := table[{"State", "On 0", "On 1", "Group", "Move"},
  Table[With[{v = reader["label"][[i]]},
    Join[{i-1}, reader["step"][[i]], If[v === Null, {"—","—"}, {v, move[reader, v]}]]],
    {i, Length[reader["step"]]}]];
history[d_, lineage_, uid_] := table[{"Attempt", "Origin", "Parent attempts", "Rate", "K", "States"},
  Table[With[{a = lineage[id], w = d["readers"][id]},
    {a["attempt"], a["kind"], Row[lineage[#]["attempt"] & /@ a["parents"], ", "],
      w["rate"], w["K"], Length[w["reader"]["step"]]}], {id, ancestors[lineage, uid]}]];

detail[d_, r_, cap_, input_] := Module[{uid = champion[r, cap]["id"], w, cycle},
  w = d["readers"][uid];
  cycle = w["cycle"];
  Column[{
    Row[{Style["Maximum mean cycle by group   ", Bold], trail[Append[cycle, First[cycle]]]}],
    trace[d["scanner"], w["reader"], input],
    OpenerView[{"Reader transitions and groups", grouping[w["reader"]]}],
    OpenerView[{"Winner and ancestors", history[d, r["lineage"], uid]}]
  }, Spacings -> 1.2]
];
panel[$Failed] := Style["Expected a complete 1494 comparison in verified/view.json.", Darker[Red]];
panel[d_Association] := DynamicModule[{seed = 2, cap = 32, arm = "evolution", input = "1"},
  Column[{
    Row[{Style["Seed   ", Bold], SetterBar[Dynamic[seed], seeds], Spacer[30],
         Style["State cap   ", Bold], SetterBar[Dynamic[cap], caps]}],
    Dynamic[comparison[d, seed, cap, arm], TrackedSymbols :> {seed, cap, arm}],
    Row[{Style["Inspect   ", Bold], PopupMenu[Dynamic[arm], Thread[arms -> names]], Spacer[30],
         Style["Input   ", Bold], InputField[Dynamic[input], String, FieldSize -> 20]}],
    Dynamic[detail[d, run[d, arm, seed], cap, input], TrackedSymbols :> {seed, cap, arm, input}]
  }, Spacings -> 1.4]
];
GroupingPilotView[] := panel[readData[snapshot]];
End[];
EndPackage[];
