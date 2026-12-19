(* Evaluate the trusted generated cells in order. --frontend also renders the initial panel. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
failures = 0;
check[ok_, name_] := If[TrueQ[ok], Print["PASS   ", name],
  failures++; Print["FAIL   ", name]];

args = Join[$ScriptCommandLine, $CommandLine];
book = Get[FileNameJoin[{here, "OrbitLab.nb"}]];
inputs = Cases[book, Cell[BoxData[s_String], "Input", opts___] :>
  {s, MemberQ[{opts}, CellTags -> "PythonDriver"]}, Infinity];
evaluateCell[s_] := ToExpression[StringReplace[s, "NotebookDirectory[]" -> ToString[here, InputForm]]];
results = Check[evaluateCell /@ Cases[inputs, {s_, False} :> s], $Failed];
check[Head[book] === Notebook && ListQ[results] && Count[results, _DynamicModule] == 4 &&
  MemberQ[results, {504, 504 2^96, True}] && FreeQ[results, _Failure | $Failed],
  "Standalone notebook inputs in order"];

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
check[Head[ToBoxes[OrbitRunner[]]] === DynamicModuleBox &&
  FailureQ[RunOrbitTrace["invalid", -1, 2]], "Python controls and argument validation"];
If[MemberQ[args, "--driver"],
  check[(evaluateCell /@ Cases[inputs, {s_, True} :> s]) === {True} && driverTrace === trace,
    "Python notebook cell agrees with all 97 saved states"];
  (* Run the saved button action at its initial settings without opening a dialog. *)
  buttonRuns = Cases[book, DynamicModuleBox[locals_, body_, ___] :>
    Module[locals, Cases[body, ButtonBox["\"Run Python\"", ButtonFunction :> action_, ___] :>
      action, Infinity]], Infinity];
  check[Flatten[buttonRuns] === {trace}, "Saved Run Python button reproduces the trace"];
  check[RunOrbitTrace["examples/3729-b.json", 504, 3]["States"] === {504, 0, 0, 0} &&
    RunOrbitTrace["examples/shortcut.json", 27, 96]["States"] === ruleStates[3],
    "Python repeated zero and shortcut traces"];
  check[RunOrbitTrace["examples/shortcut.json", 2^257, 0]["States"] === {2^257},
    "Python exact seed with no updates"];
  tempRule = FileNameJoin[{CreateDirectory[], "a rule with spaces.json"}];
  Export[tempRule, <|"format" -> "orbit-lab.rule.v1", "name" -> "Double",
    "expr" -> {"shl", "x", 1}|>, "RawJSON"];
  check[RunOrbitTrace[tempRule, 2^100, 1]["States"] === {2^100, 2^101},
    "Absolute rule path with spaces"];
  DeleteFile[tempRule]; DeleteDirectory[DirectoryName[tempRule]];
  failed = RunOrbitTrace[tempRule, 504, 3];
  check[FailureQ[failed] && IntegerQ[failed["ExitCode"]] && failed["ExitCode"] != 0 &&
    StringLength[failed["StandardError"]] > 0, "Missing rule preserves Python exit and stderr"];
  check[FailureQ[RunOrbitTrace["examples/3729-a.json", 504, 3, "PythonExecutable" -> tempRule]] &&
    ImportOrbitTrace[FileNameJoin[{here, "3729-a.trace.json"}]] === trace,
    "Local trace still works without Python"]];
(* A command-line front end has no dynamic link back to a notebook kernel.
   Resolve both display bodies at their initial settings before typesetting. *)
initialPanel = OrbitExplorer[] //. {
  HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals, body],
  HoldPattern[Dynamic[expr_, TrackedSymbols :> _]] :> expr};
check[Count[ToBoxes[initialPanel], _GraphicsBox, Infinity] == 2, "Initial explorer state"];
If[MemberQ[args, "--frontend"],
  picture = UsingFrontEnd[Rasterize[initialPanel, "Image", ImageResolution -> 96]];
  check[ImageQ[picture] && Min[ImageDimensions[picture]] > 500, "Front-end rendering"];
  If[failures == 0 && MemberQ[args, "--preview"],
    Export[FileNameJoin[{here, "preview.png"}], picture]]];
Exit[Min[failures, 1]];
