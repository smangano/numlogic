BeginPackage["PricedReaders`"];
PricedReaderView::usage = "PricedReaderView[dir] shows the saved two-machine search comparison.";
Begin["`Private`"];

load[dir_, code_] := Module[{paths, files},
  paths = FileNameJoin[{dir, "results", # <> "-" <> ToString[code] <> ".json"}] & /@
    {"pool", "check", "trials"};
  files = Quiet[Check[Import[#, "RawJSON"], $Failed]] & /@ paths;
  If[AllTrue[files, AssociationQ], files, $Failed]
];

curve[runs_] := Module[{hits},
  hits = Length[#["path"]] & /@ Select[runs, IntegerQ[#["winner"]] &];
  Table[100. Count[hits, h_ /; h <= b]/Length[runs], {b, 64}]
];

table[head_, rows_] := Grid[Prepend[rows, Style[#, Bold] & /@ head],
  Alignment -> Left, Spacings -> {1.5, .6}, Dividers -> {None, {False, True}}];

panel[$Failed] := Style["Cannot read the pool, check and trials JSON files. Check the results folder beside the notebook.", Darker[Red]];
panel[{pool_, checks_, data_}] := Module[
  {methods = {"enumerate", "random", "evolution"}, labels = {"Enumeration", "Random", "Evolution"},
   summary = data["summary"], verified, accepted, costs, details},
  verified = Association @ Map[#["file"] -> #["cpu_seconds"] &,
    Select[checks["results"], TrueQ[#["accepted"]] &]];
  accepted = SortBy[Select[pool["rows"], KeyExistsQ[verified, Lookup[#, "file", None]] &],
    #["states"] &];
  costs = MapThread[Function[{m, name}, With[{s = summary["methods"][m]},
    {name, Row[{s["hits"]["64"], " / ", s["runs"]}], s["mean_spent"],
      s["mean_lp_cpu"], s["mean_check_cpu"]}]], {methods, labels}];
  details = Function[r, With[{s = r["spec"]},
    {r["id"], s[[1]], s[[2]], If[s[[4]] == 0, "none", Row[{s[[3]], " mod ", s[[4]]}]],
     r["states"], r["joint"], NumberForm[verified[r["file"]], {5, 2}]}]] /@ accepted;
  Column[{
    Row[{Length[accepted], " of ", Length[pool["rows"]], " readers verified.  First proof by enumeration at proposal ",
      summary["enumeration_first"], "."}],
    ListStepPlot[curve[data["trials"][#]] & /@ methods, Right,
      PlotStyle -> {GrayLevel[.35], RGBColor[.03, .38, .69], RGBColor[.81, .34, .06]},
      PlotLegends -> Placed[labels, Below], PlotRange -> {{1, 64}, {-2, 102}},
      Frame -> True, Axes -> False, FrameLabel -> {"Distinct proposals", "Runs with a proof (%)"},
      GridLines -> {{8, 16, 32}, {25, 50, 75}}, ImageSize -> 540],
    table[{"Search", "Wins", "Mean proposals", "Mean LP CPU", "Mean check CPU"}, costs],
    OpenerView[{"Verified readers by size", table[
      {"ID", "History", "Layers", "Counter", "States", "Triples", "Check CPU"}, details]}]
  }, Spacings -> 1.2]
];

PricedReaderView[dir_String] := DynamicModule[{code = 13815},
  Column[{Row[{"Machine   ", SetterBar[Dynamic[code], {13815, 40374}]}],
    Dynamic[panel[load[dir, code]], TrackedSymbols :> {code}]}]
];

End[];
EndPackage[];
