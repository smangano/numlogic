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
check[Head[book] === Notebook && ListQ[results] && Count[results, _DynamicModule] == 5 &&
  MemberQ[results, {504, 504 2^96, True}] && FreeQ[results, _Failure | $Failed],
  "Standalone notebook inputs in order"];

Get[FileNameJoin[{here, "OrbitLab.wl"}]];
trace = ImportOrbitTrace[FileNameJoin[{here, "3729-a.trace.json"}]];
check[trace["States"] === Table[504 2^t, {t, 0, 96}], "Exact sample including values above 64 bits"];
ruleStates[i_] := With[{e = OrbitLab`Private`examples[[i]]}, OrbitTrace[e[[1]], e[[4]], e[[2]], 96]["States"]];
check[ruleStates[1] === trace["States"] && Take[ruleStates[2], 4] === {504, 0, 0, 0}, "One edit"];
zeroFrame = OrbitFrame[OrbitTrace["3729 B", Take[ruleStates[2], 2]], 1];
check[!FreeQ[zeroFrame, "1 bit"] && !FreeQ[zeroFrame, Point[{1, 1}]] &&
  Count[zeroFrame, {OrbitLab`Private`pale, Rectangle[{_, y_}, _]} /; y < -1, Infinity] == 1,
  "3729 B at tick one shows a one-bit zero in the label and both charts"];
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
tooMany = RunOrbitTrace["examples/3729-a.json", 504, 9600000, "PythonExecutable" -> "missing-python"];
tooWide = RunOrbitTrace["examples/3729-a.json", 504, 0, "MaxBits" -> 8];
check[FailureQ[tooMany] && StringContainsQ[tooMany["MessageTemplate"], "MaxSteps"] &&
  FailureQ[tooWide] && StringContainsQ[tooWide["MessageTemplate"], "MaxBits"],
  "Step and seed limits checked before launching Python"];
check[AllTrue[{RunOrbitTrace["x", 1, 0, "MaxBits" -> 0],
  RunOrbitTrace["x", 1, 0, "MaxSteps" -> -1], RunOrbitTrace["x", 1, 0, "MaxBits" -> 1.5]},
  FailureQ], "Reject invalid trace limits"];

(* Execute saved button actions at their initial settings without opening a dialog. *)
buttonRuns[boxes_, name_:"Run Python"] := With[{title = ToString[name, InputForm]},
  Flatten[Cases[boxes, DynamicModuleBox[locals_, body_, ___] :>
    Module[locals, Cases[body, ButtonBox[title, ButtonFunction :> action_, ___] :>
      action, Infinity]], {0, Infinity}]]];
check[Head[ToBoxes[OrbitAnalyzer[]]] === DynamicModuleBox &&
  AllTrue[{OrbitAnalyzer["MaxBits" -> 1.5], OrbitAnalyzer["MaxSteps" -> -1],
    RunOrbitAnalysis["x", 1, -1], RunOrbitAnalysis["x", 1, 3, "Horizon" -> 2],
    RunOrbitAnalysis["x", 1, 3, "MaxBits" -> 0]}, FailureQ] &&
  MatchQ[buttonRuns[ToBoxes[OrbitAnalyzer["MaxSteps" -> 95]], "Analyze"], {_Failure}],
  "Analysis controls and limit checks"];
report = <|"Trace" -> OrbitTrace["Test", {1, 2, 3, 2}], "Deadline" -> 4, "Horizon" -> 5,
  "MaxBits" -> 2, "Ticks" -> 3, "Answer" -> "no", "StopReason" -> "repetition",
  "Witness" -> <|"Kind" -> "repetition", "Tick" -> 3, "Value" -> 2, "EntryTick" -> 1, "Period" -> 2|>|>;
repeatBoxes = ToBoxes[OrbitAnalysisView[report]];
check[buttonRuns[repeatBoxes, "Entry 1"] === {1} && buttonRuns[repeatBoxes, "Repeat 3"] === {3} &&
  buttonRuns[repeatBoxes, "Deadline 4"] === {}, "Jump to nonzero entry and repeat, never to an unobserved tick"];
check[AllTrue[{<|"Answer" -> "yes"|>, <|"Ticks" -> 4|>, <|"Trace" -> OrbitTrace["Test", {1, 2, 2, 2}]|>,
    <|"Witness" -> Append[report["Witness"], "Period" -> 3]|>},
  FailureQ[OrbitAnalysisView[Join[report, #]]] &], "Reject inconsistent reports"];
raw = <|"format" -> "orbit-lab.analysis.v1", "rule" -> "Test", "seed" -> "1", "deadline" -> 1,
  "horizon" -> 1, "max_bits" -> 8, "ticks" -> 1, "last_state" -> "0", "answer" -> "yes",
  "stop_reason" -> "descent", "witness" -> <|"kind" -> "descent", "tick" -> 1, "value" -> "0"|>,
  "trace" -> <|"format" -> "orbit-lab.trace.v1", "rule" -> "Test", "states" -> {"1", "0"}|>|>;
decodeTest[data_] := OrbitLab`Private`decodeAnalysis[data, 1, 1, 1, 8];
check[decodeTest[raw]["Answer"] === "yes" &&
  AllTrue[{<|"format" -> "unknown"|>, <|"seed" -> "01"|>, <|"horizon" -> 2|>, <|"last_state" -> "1"|>,
    <|"rule" -> "Other"|>, <|"witness" -> Null|>, <|"witness" -> Append[raw["witness"], "value" -> 0]|>},
    FailureQ[decodeTest[Join[raw, #]]] &], "Check analysis schema, request and witness against the trace"];
cutoffReport = Join[report, <|"Trace" -> OrbitTrace["Test", {1, 4}], "Ticks" -> 1,
  "Answer" -> "unknown", "StopReason" -> "bit_limit", "Witness" -> None|>];
answerColors[a_] := With[{title = ToString[ToUpperCase[a["Answer"]], InputForm]},
  Cases[ToBoxes[OrbitAnalysisView[a]], StyleBox[title, ___, FontColor -> c_, ___] :> c, Infinity]];
check[answerColors[decodeTest[raw]] === {OrbitLab`Private`teal} &&
  answerColors[report] === {OrbitLab`Private`amber} && answerColors[cutoffReport] === {OrbitLab`Private`muted},
  "Displayed answers distinguish YES, NO and UNKNOWN by text and color"];
If[MemberQ[args, "--driver"],
  check[(evaluateCell /@ Cases[inputs, {s_, True} :> s]) === {True} && driverTrace === trace,
    "Python notebook cell agrees with all 97 saved states"];
  check[buttonRuns[book] === {trace}, "Saved Run Python button reproduces the trace"];
  check[MatchQ[buttonRuns[ToBoxes[OrbitRunner["MaxSteps" -> 95]]], {_Failure}] &&
    MatchQ[buttonRuns[ToBoxes[OrbitRunner["MaxBits" -> 9]]], {Failure["OrbitDriver", _]}],
    "Run Python button forwards step and state limits"];
  files = Keys[OrbitLab`Private`pythonRules];
  check[Length[files] == Length[OrbitLab`Private`examples] == 6, "All six local examples have Python rules"];
  Do[With[{file = files[[i]], seed = OrbitLab`Private`examples[[i, 2]]},
    check[RunOrbitTrace[file, seed, 96]["States"] === ruleStates[i],
      "Python agrees with Wolfram on all 97 states for " <> file]], {i, Length[files]}];
  check[RunOrbitTrace["examples/3729-b.json", 0, 0, "MaxBits" -> 1, "MaxSteps" -> 0]["States"] === {0} &&
    RunOrbitTrace["examples/3729-a.json", 504, 1, "MaxBits" -> 10, "MaxSteps" -> 1]["States"] === {504, 1008},
    "Inclusive step and state limits"];
  check[RunOrbitTrace["examples/shortcut.json", 2^257, 0]["States"] === {2^257},
    "Python exact seed with no updates"];
  delayed = RunOrbitAnalysis["examples/5638.json", 1008, 64, "Horizon" -> 96];
  check[buttonRuns[book, "Analyze"] === {delayed} && delayed["Answer"] === "no" &&
    delayed["Trace"]["States"] === Take[ruleStates[5], 87] && delayed["Trace"]["States"][[65]] === 16470176169984 &&
    delayed["Witness"] === <|"Kind" -> "descent", "Tick" -> 86, "Value" -> 0|>,
    "Saved Analyze button reports both the tick-64 miss and the descent at 86"];
  delayedBoxes = ToBoxes[OrbitAnalysisView[delayed]];
  check[buttonRuns[delayedBoxes, "Deadline 64"] === {64} && buttonRuns[delayedBoxes, "Descent 86"] === {86},
    "Jump between the deadline and delayed descent"];
  repeated = RunOrbitAnalysis["examples/15043.json", 1466, 64];
  check[repeated["Answer"] === "no" && repeated["Witness"]["Period"] === 8 &&
    buttonRuns[ToBoxes[OrbitAnalysisView[repeated]], "Repeat 8"] === {8}, "Jump to cycle return"];
  cutoff[d_] := RunOrbitAnalysis["examples/3729-a.json", 504, d, "Horizon" -> 96, "MaxBits" -> 10];
  early = cutoff[64];
  check[early["Answer"] === "unknown" && early["Trace"]["States"] === {504, 1008, 2016} &&
    early["Witness"] === None && buttonRuns[ToBoxes[OrbitAnalysisView[early]], "Cutoff 2"] === {2} &&
    cutoff[2]["Answer"] === "no" && cutoff[1]["Answer"] === "no",
    "Cutoff before, at and after the deadline"];
  initialCut = RunOrbitAnalysis["examples/shortcut.json", 2^257, 1, "MaxBits" -> 1];
  check[initialCut["Answer"] === "unknown" && initialCut["Trace"]["States"] === {2^257} &&
    buttonRuns[ToBoxes[OrbitAnalysisView[initialCut]], "Cutoff 0"] === {0}, "Exact over-budget seed"];
  horizon = RunOrbitAnalysis["examples/shortcut.json", 3, 3];
  check[horizon["Answer"] === "no" && buttonRuns[ToBoxes[OrbitAnalysisView[horizon]], "Horizon 3"] === {3} &&
    RunOrbitAnalysis["examples/shortcut.json", 3, 4]["Answer"] === "yes", "Horizon versus inclusive descent"];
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
initialView[panel_] := panel //. {
  HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals, body],
  HoldPattern[Dynamic[expr_, TrackedSymbols :> _]] :> expr};
initialPanel = initialView[OrbitExplorer[]];
check[Count[ToBoxes[initialPanel], _GraphicsBox, Infinity] == 2, "Initial explorer state"];
If[MemberQ[args, "--frontend"],
  picture = UsingFrontEnd[Rasterize[initialPanel, "Image", ImageResolution -> 96]];
  check[ImageQ[picture] && Min[ImageDimensions[picture]] > 500, "Front-end rendering"];
  If[MemberQ[args, "--driver"],
    analysisPanel = initialView[OrbitAnalysisView[delayed]];
    analysisPicture = UsingFrontEnd[Rasterize[analysisPanel, "Image", ImageResolution -> 96]];
    check[ImageQ[analysisPicture] && Min[ImageDimensions[analysisPicture]] > 500 &&
      Count[ToBoxes[analysisPanel], _GraphicsBox, Infinity] == 2, "Front-end report rendering"]];
  If[failures == 0 && MemberQ[args, "--preview"],
    Export[FileNameJoin[{here, "preview.png"}], picture]]];
Exit[Min[failures, 1]];
