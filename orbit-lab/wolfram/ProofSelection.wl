(* Loaded inside OrbitLab's private context. Only the two local example
   scanners are executed here. A saved experiment supplies data only. *)

(* Store the columns in scan order. Each base-six digit is twice the
   destination state plus the emission. Two zero wires flush both tables. *)
scanWires[code_, n_, x_] := Module[{digits, input, states, emissions},
  digits = Partition[Reverse[IntegerDigits[code, 6, 6]], 2];
  input = Join[Reverse[IntegerDigits[x, 2, n]], {0, 0}];
  states = Most[FoldList[Quotient[digits[[1 + #1, 1 + #2]], 2] &, 0, input]];
  emissions = MapThread[Mod[digits[[1 + #1, 1 + #2]], 2] &, {states, input}];
  <|"Input" -> input, "States" -> states, "Emissions" -> emissions,
    "Output" -> FromDigits[Reverse[Rest[emissions]], 2]|>
];

OrbitScanPair[n_Integer, x_Integer] /; 3 <= n <= 8 && 0 <= x < 2^n :=
  AssociationMap[Function[code, Join[scanWires[code, n, x], <|
    "Raised" -> scanWires[code, n + 1, x + 2^n]["Output"],
    "Trace" -> OrbitTrace[IntegerString[code], scanWires[code, bitWidth[#], #]["Output"] &, x, 16]|>]],
    {315, 321}];
OrbitScanPair[___] := bad["Choose a width from 3 to 8 and a nonnegative seed fitting those bits."];

scanGrid[pair_, n_] := Module[{emit, line, bit},
  emit = Lookup[Values[pair], "Emissions"];
  line[name_, values_] := Prepend[Reverse[values], label[name, 12, muted]];
  bit[i_, col_] := Item[mono[emit[[i, col]], 14, Which[col == 1, muted,
      emit[[1, col]] != emit[[2, col]], White, True, ink]],
    Background -> Which[col == 1, pale, emit[[1, col]] != emit[[2, col]], amber, True, White]];
  Grid[{
    line["Read from right", Join[Table[mono["x" <> IntegerString[j], 11, muted], {j, 0, n - 1}],
      {label["tail", 11, teal], label["tail", 11, teal]}]],
    line["Input bit", mono[#, 14, teal] & /@ pair[315]["Input"]],
    line["State before bit", mono[#, 13] & /@ pair[315]["States"]],
    line["315 emits", Table[bit[1, j], {j, n + 2}]],
    line["321 emits", Table[bit[2, j], {j, n + 2}]],
    line["Output wire", Prepend[Table[mono["y" <> IntegerString[j], 11, muted], {j, 0, n}],
      label["drop", 11, muted]]]},
    Alignment -> {{Left, {Center}}, Center}, ItemSize -> {{10, {2.6}}, 1.3},
    Spacings -> {.7, .3}, Dividers -> {None, {4 -> pale}}]
];

scanPanel[n_, x_, tick_] := Module[{pair, traces, window, row, panel},
  pair = OrbitScanPair[n, x];
  traces = #["Trace"]["States"] & /@ Values[pair];
  window = bitWindow[traces, tick, "Low"];
  row[code_] := With[{s = pair[code]},
    {label[IntegerString[code], 13, teal], mono[IntegerString[s["Output"], 2, n + 2], 13],
     mono[s["Output"], 13], mono[IntegerString[s["Raised"], 2, n + 2], 13], mono[s["Raised"], 13]}];
  panel[code_] := With[{values = pair[code]["Trace"]["States"]},
    Column[{Row[{label[IntegerString[code], 14, teal],
      mono[values[[tick + 1]], 14, amber], mono[IntegerString[values[[tick + 1]], 2], 12]}, Spacer[12]],
      bitChart[values, tick, window, 298]}, Spacings -> .25]];
  card[Column[{
    label["B    /    One tick, shared state transitions", 15, teal],
    scanGrid[pair, n],
    label["Orange marks a changed output. The gray emission is discarded.", 12, muted],
    label["G    /    Insert one input wire before the tail", 15, teal],
    Grid[Prepend[row /@ {315, 321}, label[#, 12, muted] & /@
      {"Scanner", "Bit 0    /    F(" <> IntegerString[x] <> ")", "Value",
       "Bit 1    /    F(" <> IntegerString[x + 2^n] <> ")", "Value"}],
      Alignment -> Right, Spacings -> {2.4, .5}, Dividers -> {None, {2 -> pale}}],
    label["O    /    Exact orbits from the original seed", 15, teal],
    Row[{panel[315], panel[321]}, Spacer[14]],
    label["Each row is one tick. Green marks ones, pale squares mark zeros and orange marks the selected tick.", 11, muted]
  }, Spacings -> .9]]
];

OrbitScanPair[] := DynamicModule[{n = 5, x = 21, tick = 1},
  Column[{
    Row[{label["Width"], Slider[Dynamic[n, (n = #; x = Mod[x, 2^n]) &], {3, 8, 1}, ImageSize -> 108],
      Dynamic[mono[n], TrackedSymbols :> {n}], label["Seed"],
      Dynamic[Slider[Dynamic[x], {0, 2^n - 1, 1}, ImageSize -> 162], TrackedSymbols :> {n}],
      Dynamic[mono[IntegerString[x] <> "   " <> IntegerString[x, 2, n], 13, teal], TrackedSymbols :> {x, n}],
      Button["Reset", n = 5; x = 21; tick = 1]}, Spacer[10]],
    Row[{label["Tick"], Slider[Dynamic[tick], {0, 16, 1}, ImageSize -> 220],
      Dynamic[mono[tick, 13, amber], TrackedSymbols :> {tick}]}, Spacer[10]],
    Dynamic[scanPanel[n, x, tick], TrackedSymbols :> {n, x, tick}]
  }, Spacings -> .9]];

(* Scores and labels live in different files. Selecting a folder never
   reads report.json. Project the score file onto the permitted fields. *)
proofViews = {"G", "B", "O", "GB", "GO", "BO", "GBO"};
proofCodeQ[c_] := natural[c] && c < 6^6;
proofTimeQ[t_] := MatchQ[t, _Integer | _Real] && t >= 0;
proofFamilyQ[id_] := StringQ[id] && StringMatchQ[id, RegularExpression["[0-5]{6}"]];
validPrediction[r_] := AssociationQ[r] && proofCodeQ[r["code"]] && proofFamilyQ[r["family"]] &&
  MemberQ[{"development", "evaluation"}, r["split"]] && AssociationQ[r["views"]] &&
  AllTrue[proofViews, Function[key, With[{v = r["views"][key]},
    AssociationQ[v] && MemberQ[{"C", "P"}, v["first"]] &&
    AllTrue[Lookup[v, {"C", "P"}], proofTimeQ[#] && # <= 1 &]]]];

ImportOrbitPredictions[path_String] := Module[{doc, rows, project},
  doc = Quiet[Check[Import[path, "RawJSON"], $Failed]];
  If[!AssociationQ[doc] || doc["format"] =!= "orbit-lab.predictions.v1" ||
     !ListQ[rows = doc["rows"]] || !AllTrue[rows, validPrediction] ||
     !DuplicateFreeQ[#["code"] & /@ rows],
    Return[bad["Check the version, unique scanner codes and view scores in predictions.json."]]];
  project[r_] := <|"Family" -> r["family"], "Split" -> r["split"],
    "Views" -> AssociationMap[KeyTake[r["views"][#], {"C", "P", "first"}] &, proofViews]|>;
  AssociationThread[#["code"] & /@ rows, project /@ rows]
];
ImportOrbitPredictions[___] := bad["Supply the path to predictions.json."];

proofOverlapKeys = {"C_only", "P_only", "both", "neither", "timeouts"};
validAttempts[r_, phase_, budget_] := AssociationQ[r] && proofCodeQ[r["code"]] &&
  proofFamilyQ[r["family"]] && r["split"] === phase &&
  AllTrue[Lookup[r, {"C", "P"}], AssociationQ[#] && proofTimeQ[#["seconds"]] &&
    MemberQ[{"checked", "exhausted", "timeout"}, #["status"]] &&
    (#["status"] =!= "checked" || #["seconds"] <= budget) &];
proofGroup[r_] := Switch[{r["C"]["status"], r["P"]["status"]},
  {"checked", "checked"}, "both", {"checked", _}, "C_only", {_, "checked"}, "P_only", _, "neither"];
proofOverlap[rows_] := Module[{groups, counts},
  groups = GroupBy[rows, proofGroup -> (#["family"] &)];
  counts = AssociationMap[Length[Lookup[groups, #, {}]] &, Most[proofOverlapKeys]];
  Join[counts, <|"timeouts" -> Count[{#["C"]["status"], #["P"]["status"]} & /@ rows, "timeout", {2}],
    "families" -> AssociationMap[Length[DeleteDuplicates[Lookup[groups, #, {}]]] &, Most[proofOverlapKeys]]|>]
];

ImportOrbitProofReport[path_String] := Module[{doc, rows, counts, methods, costs},
  doc = Quiet[Check[Import[path, "RawJSON"], $Failed]];
  If[!AssociationQ[doc] || doc["format"] =!= "orbit-lab.proof-report.v1" ||
     !MemberQ[{"controls", "development", "evaluation"}, doc["phase"]] ||
     !proofTimeQ[doc["budget_seconds"]] || doc["budget_seconds"] == 0 || !ListQ[rows = doc["rows"]] ||
     !AllTrue[rows, validAttempts[#, doc["phase"], doc["budget_seconds"]] &] || !DuplicateFreeQ[#["code"] & /@ rows],
    Return[bad["Expected a completed report.json with two valid attempts per scanner."]]];
  counts = proofOverlap[rows]; methods = doc["policies"];
  costs = KeyTake[doc, {"label_seconds", "observation_seconds", "training_seconds"}];
  If[!AssociationQ[doc["overlap"]] || Lookup[doc["overlap"], proofOverlapKeys] =!= Lookup[counts, proofOverlapKeys] ||
     !AllTrue[Values[costs], proofTimeQ] ||
     !AssociationQ[doc["overlap"]["families"]] ||
     Lookup[doc["overlap"]["families"], Most[proofOverlapKeys]] =!= Values[counts["families"]] ||
     !AssociationQ[methods] || !AllTrue[Values[methods], AssociationQ[#] &&
       natural[#["proved"]] && #["proved"] <= Length[rows] - counts["neither"] && proofTimeQ[#["seconds"]] &&
       (!KeyExistsQ[#, "first_hits"] || (natural[#["first_hits"]] && #["first_hits"] <= #["proved"])) &],
    Return[bad["Check the overlap counts, policies and times in report.json."]]];
  <|"Phase" -> doc["phase"], "Budget" -> doc["budget_seconds"], "Overlap" -> counts,
    "Attempts" -> AssociationThread[#["code"] & /@ rows, KeyTake[#, {"C", "P", "family"}] & /@ rows],
    "Policies" -> methods, "Costs" -> costs|>
];
ImportOrbitProofReport[___] := bad["Supply the path to report.json."];

loadProofPredictions[dir_] := With[{file = FileNameJoin[{dir, "predictions.json"}]},
  If[FileExistsQ[file], ImportOrbitPredictions[file], <||>]];
revealProof[dir_, scores_] := Module[{report = ImportOrbitProofReport[FileNameJoin[{dir, "report.json"}]]},
  If[FailureQ[report], Return[report]];
  If[!ContainsAll[Keys[report["Attempts"]], Keys[scores]] ||
     !AllTrue[Keys[scores], scores[#]["Split"] === report["Phase"] &&
          scores[#]["Family"] === report["Attempts"][#]["family"] &],
    Return[bad["The prediction codes, families or partition do not match this report."]]];
  report
];

proofTable[titles_, rows_] := Grid[Prepend[rows, label[#, 12, muted] & /@ titles],
  Alignment -> {{Left, {Right}}, Center}, Spacings -> {2, .4}, Dividers -> {None, {2 -> pale}}];
proofNumber[n_] := NumberForm[N[n], {8, 4}, NumberPadding -> {"", "0"}];
proofScores[r_] := Column[{
  Row[{label["Family", 12, muted], mono[r["Family"]], label[r["Split"], 12, muted]}, Spacer[10]],
  proofTable[{"View", "C score", "P score", "First try"},
    Table[With[{v = r["Views"][key]}, {mono[key], proofNumber[v["C"]],
      proofNumber[v["P"]], mono[v["first"], 13, teal]}], {key, proofViews}]]
}, Spacings -> .6];

proofSummary[report_, code_] := Module[{rows = report["Attempts"], methods = report["Policies"], attempt},
  attempt[key_] := With[{a = rows[code][key]}, {mono[key], label[a["status"], 12,
    Switch[a["status"], "checked", teal, "timeout", amber, _, ink]], proofNumber[a["seconds"]]}];
  Column[{
    Row[{label["Outcomes    /    " <> report["Phase"], 15, teal],
      label[IntegerString[Length[rows]] <> " scanners"], label["Budget (s)", 12, muted],
      proofNumber[report["Budget"]]}, Spacer[12]],
    If[code === None, Nothing, proofTable[{"Search", "This scanner", "Seconds"}, attempt /@ {"C", "P"}]],
    proofTable[{"Count", "C only", "P only", "Both", "Neither", "Timeouts"},
      {Prepend[Lookup[report["Overlap"], proofOverlapKeys], "Scanners"],
       Join[{"Families"}, Values[report["Overlap"]["families"]], {"-"}]}],
    label["Timeouts count individual attempts. Neither means neither returned a checked proof in time.", 11, muted],
    If[Length[report["Costs"]] > 0, Row[KeyValueMap[Row[{
        label[Switch[#1, "label_seconds", "Labels (s)", "observation_seconds", "Views (s)",
          "training_seconds", "Training (s)"], 12, muted], proofNumber[#2]}, Spacer[7]] &,
      report["Costs"]], Spacer[14]], Nothing],
    If[Length[methods] > 0, proofTable[{"Policy replay", "First hits", "Proved", "CPU seconds"},
      KeyValueMap[{mono[#1, 12, If[#1 == "GBO", teal, ink]], Lookup[#2, "first_hits", "-"],
        #2["proved"], proofNumber[#2["seconds"]]} &, methods]], Nothing]
  }, Spacings -> .75]
];

SetAttributes[proofPanel, HoldAll];
proofPanel[scores_, report_, selected_, group_] := Module[{ids, code},
  ids = If[AssociationQ[report], Keys[Select[report["Attempts"], group === "all" || proofGroup[#] === group &]],
    Keys[scores]];
  code = Replace[selected, Automatic :> If[ids === {}, None, First[ids]]];
  card[Column[{
    Row[{
      If[AssociationQ[report], PopupMenu[Dynamic[group, (group = #; selected = Automatic) &],
        {"all" -> "All scanners", "C_only" -> "C only", "P_only" -> "P only", "both" -> "Both",
          "neither" -> "Neither"}], Nothing],
      If[ids === {}, Nothing, With[{first = First[ids]},
        Row[{label["Scanner"], PopupMenu[Dynamic[Replace[selected, Automatic -> first], (selected = #) &], ids]},
          Spacer[10]]]]}, Spacer[12]],
    Which[ids === {} && AssociationQ[report], label["No scanners in this group.", 12, muted],
      KeyExistsQ[scores, code], proofScores[scores[code]],
      True, label["No saved predictions for this selection.", 12, muted]],
    Which[report === None, label["Outcomes are hidden. Reveal them to read report.json.", 12, muted],
      FailureQ[report], report, True, proofSummary[report, code]]
  }, Spacings -> 1]]
];

OrbitProofViewer[] := DynamicModule[{dir = "", scores = <||>, report = None, selected = Automatic, group = "all"},
  Column[{
    Row[{
      Button["Open M10 example", dir = FileNameJoin[{packageDir, "proofs"}]; report = None;
        selected = Automatic; group = "all"; scores = loadProofPredictions[dir], Method -> "Queued"],
      Button["Choose run...", Module[{folder = SystemDialogInput["Directory"]},
        If[StringQ[folder], dir = folder; report = None; selected = Automatic; group = "all";
          scores = loadProofPredictions[dir]]], Method -> "Queued"],
      Button["Reveal outcomes", report = revealProof[dir, scores],
        Enabled -> Dynamic[dir != "" && AssociationQ[scores] && !AssociationQ[report]], Method -> "Queued"],
      Button["Hide outcomes", report = None; selected = Automatic; group = "all", Enabled -> Dynamic[report =!= None]],
      Dynamic[If[dir === "", "", mono[FileNameTake[dir], 12, muted]], TrackedSymbols :> {dir}]
    }, Spacer[10]],
    Dynamic[Which[dir === "", label["Choose a saved M10 run to inspect its predictions offline.", 12, muted],
      FailureQ[scores], scores, True, proofPanel[scores, report, selected, group]],
      TrackedSymbols :> {dir, scores, report, selected, group}]
  }, Spacings -> 1.1], UnsavedVariables :> {dir, scores, report, selected, group}];
