(* Exercise the notebook validator without a front end, in Mathics3 or Wolfram. *)
Get[FileNameJoin[{DirectoryName[ExpandFileName[$InputFileName]], "OrbitLab.wl"}]];

(* Try every answer for each observed prefix. An invalid report must accept none. *)
check[states_, deadline_, horizon_, bits_, reason_, witness_, expected_] := Module[
  {report, accepted},
  report = <|"Trace" -> OrbitTrace["Test", states], "Deadline" -> deadline,
    "Horizon" -> horizon, "MaxBits" -> bits, "Ticks" -> Length[states] - 1,
    "StopReason" -> reason, "Witness" -> witness|>;
  accepted = Select[{"yes", "no", "unknown"},
    TrueQ[OrbitLab`Private`validAnalysis[Append[report, "Answer" -> #]]] &];
  If[accepted =!= expected,
    Print["FAIL ", report, " accepted ", accepted, " expected ", expected]; Exit[1]]
];

descent = <|"Kind" -> "descent", "Tick" -> 4, "Value" -> 2|>;
cycle = <|"Kind" -> "repetition", "Tick" -> 3, "Value" -> 3, "EntryTick" -> 1, "Period" -> 2|>;
check[{3, 5, 8, 4, 2}, 4, 4, 4, "descent", descent, {"yes"}];
check[{3, 5, 8, 4, 2}, 3, 4, 4, "descent", descent, {"no"}];
check[{3, 5, 8, 4}, 3, 3, 4, "horizon", None, {"no"}];
check[{2, 3, 4, 3}, 32, 32, 3, "repetition", cycle, {"no"}];
check[{504, 1008, 2016}, 3, 4, 10, "bit_limit", None, {"unknown"}];
check[{504, 1008, 2016}, 2, 4, 10, "bit_limit", None, {"no"}];
check[{504, 1008, 2016}, 1, 4, 10, "bit_limit", None, {"no"}];
check[{504}, 0, 0, 8, "bit_limit", None, {"no"}];
check[{504}, 1, 1, 8, "bit_limit", None, {"unknown"}];

(* Reject an incorrect period, an earlier repeat and an earlier width breach. *)
check[{2, 3, 4, 3}, 32, 32, 3, "repetition", Append[cycle, "Period" -> 1], {}];
check[{2, 3, 3, 3}, 32, 32, 3, "repetition", cycle, {}];
check[{3, 5, 8, 4, 2}, 4, 4, 3, "descent", descent, {}];
Print["PASS Orbit Lab analysis validator"];
