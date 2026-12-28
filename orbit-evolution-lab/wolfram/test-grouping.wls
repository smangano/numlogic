(* Use -synthetic for checks before the local comparison is available. *)
here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "GroupingPilot.wl"}]];
If[Head[Get[FileNameJoin[{here, "GroupingPilot.nb"}]]] =!= Notebook, Exit[1]];
Begin["OrbitEvolutionLab`GroupingPilot`Private`"];
check[q_, msg_] := If[!TrueQ[q], Print["FAILED: ", msg]; Exit[1]];

sample = <|"step" -> {{0, 1}, {1, 0}}, "label" -> {0, 1}, "moves" -> {0, -2}|>;
sampleScanner = {{0, 0}, {1, 1}, {0, 1}, {1, 1}, {0, 0}, {0, 0}};
check[move[sample, 0] === "Z" && move[sample, 1] === "S", "move labels"];
check[states[sample, 0] === {0} && states[sample, 6] === {0, 0, 1, 0}, "reader bit order"];
check[advance[sampleScanner, 0] === 0 && advance[sampleScanner, 5] === 7, "flush and discard"];
check[Head[trace[sampleScanner, sample, "6"]] === Column &&
  Head[trace[sampleScanner, sample, "-6"]] === Style, "decimal input"];
sampleHistory = <|"b" -> <|"attempt" -> 2, "parents" -> {"a"}|>,
  "a" -> <|"attempt" -> 1, "parents" -> {}|>, "c" -> <|"attempt" -> 3, "parents" -> {"a","b"}|>|>;
check[ancestors[sampleHistory, "c"] === {"a","b","c"}, "shared ancestry"];
check[runName["directed", 7] === "directed-0" && runName["evolution", 7] === "evolution-7",
  "seed selection"];

If[!MemberQ[$ScriptCommandLine, "-synthetic"],
  data = readData[snapshot];
  check[AssociationQ[data], "incomplete or missing comparison"];
  check[Head[panel[data]] === DynamicModule, "interactive view"];
  Do[
    r = run[data, arm, seed];
    uid = champion[r, cap]["id"];
    w = data["readers"][uid];
    check[AllTrue[ancestors[r["lineage"], uid], KeyExistsQ[data["readers"], #] &], "lineage"];
    check[AllTrue[w["witnesses"], Function[edge,
      With[{x = Last[edge], reader = w["reader"]},
        Take[edge, 2] === {vertex[reader, x], vertex[reader, advance[data["scanner"], x]]}]]],
      {arm, seed, cap, "edge witnesses"}],
    {arm, arms}, {seed, seeds}, {cap, caps}];
  check[Head[comparison[data, 7, 64, "neutral"]] === Grid &&
    Head[detail[data, run[data, "evolution", 0], 16, "0"]] === Column, "render"]
];
Print["Grouping pilot view checks passed."];
End[];
Exit[0];
