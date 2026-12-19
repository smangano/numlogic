(* Evaluate the trusted generated cells in order. --frontend also renders the initial panel. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
failures = 0;
check[ok_, name_] := If[TrueQ[ok], Print["PASS   ", name],
  failures++; Print["FAIL   ", name]];

book = Get[FileNameJoin[{here, "OrbitLab.nb"}]];
inputs = Cases[book, Cell[BoxData[s_String], "Input", ___] :> s, Infinity];
results = Check[ToExpression[StringReplace[#, "NotebookDirectory[]" -> ToString[here, InputForm]]] & /@ inputs, $Failed];
check[Head[book] === Notebook && ListQ[results] && Count[results, _DynamicModule] == 3 &&
  MemberQ[results, {504, 504 2^96, True}] && FreeQ[results, _Failure | $Failed],
  "Generated notebook inputs in order"];

Get[FileNameJoin[{here, "OrbitLab.wl"}]];
trace = ImportOrbitTrace[FileNameJoin[{here, "3729-a.trace.json"}]];
check[trace["States"] === Table[504 2^t, {t, 0, 96}], "Exact sample including values above 64 bits"];
ruleStates[i_] := With[{e = OrbitLab`Private`examples[[i]]}, OrbitTrace[e[[1]], e[[4]], e[[2]], 96]["States"]];
check[ruleStates[1] === trace["States"] && Take[ruleStates[2], 4] === {504, 0, 0, 0}, "One edit"];
check[FirstPosition[ruleStates[3], _?(# < 27 &)] === {60}, "27 first descends at tick 59"];
check[ruleStates[4][[9]] === 1466 && Length[DeleteDuplicates[Take[ruleStates[4], 8]]] == 8, "Cycle length 8"];
check[FirstPosition[ruleStates[5], _?(# < 1008 &)] === {87}, "Delayed descent at tick 86"];
check[Take[ruleStates[6], 4] === {1225, 19705, 315385, 5046265}, "Growing block"];
check[AllTrue[{OrbitTrace["x", {}], OrbitTrace["x", {1.2}], OrbitTrace["x", {1, -1}],
    OrbitTrace["x", (-# &), 2, 3], OrbitFrame[trace, 97]}, FailureQ], "Invalid states, rules and ticks"];
tmp = CreateFile[];
wide = OrbitTrace["Wide", {0, 2^128 + 1, 2^257}];
check[StringQ[ExportOrbitTrace[tmp, wide]] && ImportOrbitTrace[tmp] === wide,
  "Lossless decimal-string round trip"];
badFile[digits_, schema_:"orbit-lab.trace.v1"] := (
  Export[tmp, <|"format" -> schema, "rule" -> "test", "states" -> digits|>, "RawJSON"];
  FailureQ[ImportOrbitTrace[tmp]]);
check[And @@ (badFile /@ {{1}, {"01"}, {"-1"}, {}, {"1.5"}, {"1+1"}, {" 4"}, {"1;Exit[]"}}) &&
  badFile[{"1"}, "unknown"], "Reject invalid JSON values and schemas without evaluation"];
DeleteFile[tmp];
only = OrbitTrace["Zero", Identity, 0, 0];
check[only["States"] === {0} && Head[ToBoxes[OrbitView[only, 100]]] === DynamicModuleBox,
  "Seed-only playback"];
Do[boxes = Check[ToBoxes[OrbitFrame[item[[1]], item[[2]], item[[3]]]], $Failed];
   check[Count[boxes, _GraphicsBox, Infinity] == 2, "Two static charts at tick " <> ToString[item[[2]]]],
   {item, {{only, 0, "Low"}, {trace, 96, "High"}, {trace, 33, "Low"}}}];
check[Head[ToBoxes[OrbitExplorer[]]] === DynamicModuleBox, "Interactive explorer"];
(* A command-line front end has no dynamic link back to a notebook kernel.
   Resolve both display bodies at their initial settings before typesetting. *)
initialPanel = OrbitExplorer[] //. {
  HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals, body],
  HoldPattern[Dynamic[expr_, TrackedSymbols :> _]] :> expr};
check[Count[ToBoxes[initialPanel], _GraphicsBox, Infinity] == 2, "Initial explorer state"];
args = Join[$ScriptCommandLine, $CommandLine];
If[MemberQ[args, "--frontend"],
  picture = UsingFrontEnd[Rasterize[initialPanel, "Image", ImageResolution -> 96]];
  check[ImageQ[picture] && Min[ImageDimensions[picture]] > 500, "Front-end rendering"];
  If[failures == 0 && MemberQ[args, "--preview"],
    Export[FileNameJoin[{here, "preview.png"}], picture]]];
Exit[Min[failures, 1]];
