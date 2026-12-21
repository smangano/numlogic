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
check[Head[book] === Notebook && ListQ[results] && Count[results, _DynamicModule] == 13 &&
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
check[Head[ToBoxes[OrbitComparer[]]] === DynamicModuleBox &&
  AllTrue[{OrbitComparer["MaxCutoff" -> 2], RunOrbitComparison["a", "b", 4097, 1],
    RunOrbitComparison["a", "b", 2, 1], RunOrbitComparison["a", "b", 3, 1, "FocusSeed" -> 3],
    RunOrbitComparison["a", "b", 3, 1, "Horizon" -> 0], OrbitComparisonView[<||>]}, FailureQ] &&
  MatchQ[buttonRuns[ToBoxes[OrbitComparer["MaxCutoff" -> 256]], "Compare"], {_Failure}],
  "Comparison controls enforce the exclusive cutoff, focus and horizon"];
two = {{2, 2^47 + 1}, {2, 2^41 + 1}};
bitLabels[chart_] := Cases[chart, Text[Style[b_Integer, ___], {_, y_}] /; y > 0 :> b, Infinity];
pairCharts[traces_, tick_, side_] := Cases[
  OrbitLab`Private`comparisonFrame[traces, tick, side], _Graphics, Infinity];
check[bitLabels /@ pairCharts[two, 1, "High"] === ConstantArray[{47, 44, 40, 36, 32, 28}, 2] &&
  bitLabels /@ pairCharts[two, 1, "Low"] === ConstantArray[{19, 16, 12, 8, 4, 0}, 2],
  "High and low bit labels agree across unequal widths"];
shortSide = Last[pairCharts[{{504, 1008, 2016}, {504, 0}}, 2, "Low"]];
check[Count[shortSide, "no state", Infinity] == 1 &&
  Count[shortSide, {OrbitLab`Private`pale, Rectangle[{_, y_}, _]} /; -2 < y < -1, Infinity] == 1 &&
  FreeQ[shortSide, {_, Rectangle[{_, y_}, _]} /; y < -2 && y > -3],
  "A measured zero occupies one bit and the following missing state has no data tiles"];
(* A command-line front end has no dynamic link back to a notebook kernel.
   Resolve display bodies at their initial settings before typesetting. *)
initialView[panel_] := panel //. {
  HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals, body],
  HoldPattern[Dynamic[expr_, TrackedSymbols :> _]] :> expr};

(* Run these with only the wolfram folder, before any Python calls. *)
scan = OrbitScanPair[5, 21];
check[scan[315]["States"] === {0, 2, 0, 2, 0, 2, 0} && scan[315]["States"] === scan[321]["States"] &&
    scan[315]["Emissions"] === {0, 0, 0, 0, 0, 0, 1} && scan[321]["Emissions"] === {1, 0, 1, 0, 1, 0, 1} &&
    Lookup[Values[scan], "Output"] === {32, 42} && scan[315]["Trace"]["States"][[15]] === 921 &&
    Last[scan[321]["Trace"]["States"]] === 63 && AllTrue[
      {OrbitScanPair[5, 32], OrbitScanPair[2, 0], OrbitScanPair[9, 0], OrbitScanPair[5, -1]}, FailureQ],
    "Exact 315 and 321 emissions, discarded low bit and unbounded-width playback"];
scanValue[n_, x_, key_] := Lookup[Values[OrbitScanPair[n, x]], key];
check[And @@ Table[With[{x = 2^n - 2},
      scanValue[n, x, "Output"] === scanValue[n + 1, x, "Output"] &&
      scanValue[n, x, "Raised"] === scanValue[n + 1, x + 2^n, "Output"]], {n, 3, 7}] &&
    scanValue[5, 5, "Raised"] === {56, 58} &&
    Count[ToBoxes[initialView[OrbitScanPair[]]], _GraphicsBox, Infinity] === 2,
    "Extending each circuit with a zero or one and rendering the two tick grids"];

(* Synthetic run schema. The prediction reader must work without labels. *)
proofDir = CreateDirectory[];
scorePath = FileNameJoin[{proofDir, "predictions.json"}];
reportPath = FileNameJoin[{proofDir, "report.json"}];
forecast = <|"code" -> 71, "family" -> "031422", "split" -> "development",
  "views" -> AssociationMap[<|"C" -> 0.25, "P" -> 0.75, "first" -> "P"|> &,
     {"G", "B", "O", "GB", "GO", "BO", "GBO"}]|>;
scoreFile[rows_] := Export[scorePath, <|"format" -> "orbit-lab.predictions.v1", "rows" -> rows|>, "RawJSON"];
scoreFile[{forecast}];
forecasts = OrbitLab`Private`loadProofPredictions[proofDir];
chosen = Automatic; revealed = None; proofFilter = "all";
proofDisplay[] := OrbitLab`Private`proofPanel[forecasts, revealed, chosen, proofFilter];
check[forecasts[71]["Views"]["GBO"]["first"] === "P" && !FreeQ[proofDisplay[], "GBO"] &&
    FreeQ[proofDisplay[], "C only"] && FailureQ[OrbitLab`Private`revealProof[proofDir, forecasts]],
    "Display all seven views before the report exists"];
scoreFile[{forecast, forecast}];
check[FailureQ[ImportOrbitPredictions[scorePath]], "Reject duplicate prediction codes"];
scoreFile[{ReplacePart[forecast, {"views", "G", "C"} -> 1.1]}];
check[FailureQ[ImportOrbitPredictions[scorePath]], "Reject scores outside the probability range"];
proofRow[i_, a_, b_] := <|"code" -> i, "family" -> "031422", "split" -> "development",
  "C" -> <|"status" -> a, "seconds" -> 0.01|>, "P" -> <|"status" -> b, "seconds" -> 0.02|>|>;
proofCounts = <|"C_only" -> 1, "P_only" -> 1, "both" -> 1, "neither" -> 1|>;
proofDoc = <|"format" -> "orbit-lab.proof-report.v1", "phase" -> "development", "budget_seconds" -> 1.0,
  "overlap" -> Join[proofCounts, <|"timeouts" -> 2, "families" -> proofCounts|>],
  "policies" -> <|"GBO" -> <|"first_hits" -> 1, "proved" -> 2, "seconds" -> 0.1|>|>,
  "rows" -> {proofRow[71, "checked", "exhausted"], proofRow[72, "checked", "checked"],
    proofRow[73, "exhausted", "checked"], proofRow[74, "timeout", "timeout"]}|>;
Export[reportPath, proofDoc, "RawJSON"];
revealed = OrbitLab`Private`revealProof[proofDir, forecasts];
check[revealed["Overlap"]["timeouts"] === 2 && !FreeQ[proofDisplay[], "C only"] &&
    !FreeQ[proofDisplay[], "exhausted"] && !FreeQ[proofDisplay[], "First hits"] && !FreeQ[proofDisplay[], "Proved"] &&
    FailureQ[OrbitLab`Private`revealProof[proofDir, ReplacePart[forecasts, {Key[71], "Family"} -> "000000"]]],
    "Reveal both attempts, count timeouts per method and check family matching"];
proofFilter = "neither";
check[!FreeQ[proofDisplay[], "timeout"] && FreeQ[proofDisplay[], "checked"],
    "Filter the selected scanner while keeping the full report counts"];
proofFilter = "all";
badProof[change_] := (Export[reportPath, ReplacePart[proofDoc, change], "RawJSON"];
  FailureQ[ImportOrbitProofReport[reportPath]]);
check[AllTrue[{{"overlap", "C_only"} -> 2, {"overlap", "families", "both"} -> 0,
      {"rows", 1, "C", "seconds"} -> 1.1, {"rows", 1, "P", "status"} -> "error",
      {"policies", "GBO", "proved"} -> 9, {"policies", "GBO", "first_hits"} -> 3}, badProof],
    "Reject invalid proof attempts, counts and deadlines"];
scoreFile[{}]; DeleteFile[reportPath];
check[OrbitLab`Private`loadProofPredictions[proofDir] === <||> &&
    (DeleteFile[scorePath]; OrbitLab`Private`loadProofPredictions[proofDir] === <||>),
    "A run without training may have empty or absent predictions"];
DeleteDirectory[proofDir];
exampleScores = First[buttonRuns[book, "Open M10 example"]];
exampleProofs = OrbitLab`Private`revealProof[FileNameJoin[{here, "proofs"}], exampleScores];
check[Length[exampleScores] > 0 && AssociationQ[exampleProofs] &&
    exampleProofs["Phase"] === "development" && IntegerQ[exampleProofs["Policies"]["GBO"]["first_hits"]],
    "Bundled M10 button loads predictions offline and the separate report matches"];
If[MemberQ[args, "--proof-run"],
  runFolder = ExpandFileName[args[[First[FirstPosition[args, "--proof-run"]] + 1]]];
  runScores = OrbitLab`Private`loadProofPredictions[runFolder];
  runResults = OrbitLab`Private`revealProof[runFolder, runScores];
  check[AssociationQ[runScores] && AssociationQ[runResults] &&
      !FreeQ[OrbitLab`Private`proofPanel[runScores, runResults, chosen, proofFilter], "C only"],
    "Read M10 prediction data and match recomputed overlap to the Python report"];
  If[AssociationQ[runResults], Print[runResults["Phase"], "  ", runResults["Overlap"]]]];

exportFile = FileNameJoin[{here, "3729.export.json"}];
record = ImportOrbitExport[exportFile];
savedPair = record["Comparison"];
check[AssociationQ[record] && buttonRuns[book, "Open example"] === {record} &&
  record["Index"] === 0 && record["Manifest"]["seed_range"] === {2, 512} &&
  record["Baseline"]["outcome"] === "both_pass" && record["Hit"] === True &&
  savedPair["Outcome"] === "one_pass" && savedPair["Seed"] === 504,
  "Offline example button imports the indexed pair, manifest and both test outcomes"];
check[savedPair["Focus"]["Parent"]["Trace"] === trace &&
  Lookup[savedPair["Focus"]["Parent"], {"Deadline", "Ticks", "StopReason", "Witness"}] ===
    {32, 96, "horizon", None} && savedPair["Focus"]["Child"]["Trace"]["States"] === {504, 0} &&
  savedPair["Focus"]["Child"]["Witness"] === <|"Kind" -> "descent", "Tick" -> 1, "Value" -> 0|>,
  "Embedded M01 traces retain tick zero, all 105 bits of the last state and M02 events"];
offlineBoxes = ToBoxes[OrbitLab`Private`exportPanel[record]];
check[buttonRuns[offlineBoxes, "Start"] === {0} && buttonRuns[offlineBoxes, "Descent 1"] === {1} &&
  buttonRuns[offlineBoxes, "Deadline 32"] === {32} && buttonRuns[offlineBoxes, "Horizon 96"] === {96},
  "Offline playback jumps to the original seed, descent, deadline and horizon"];
json = Import[exportFile, "RawJSON"];
check[AssociationQ[OrbitLab`Private`decodeExport[MapAt[Reverse, json,
  {Key["comparison"], Key["focus"], Key["parent"]}]]], "Ignore JSON field order in duplicated evidence"];
invalidCopy[change_] := FailureQ[OrbitLab`Private`decodeExport[ReplacePart[json, change]]];
check[AllTrue[{{Key["format"]} -> "unknown", {Key["sha256"]} -> "invalid", {Key["index"]} -> 1,
    {Key["manifest"], Key["budgets"], Key["deadline"]} -> 33,
    {Key["manifest"], Key["budgets"], Key["focus_seed"]} -> 2,
    {Key["manifest"], Key["source"], Key["parent"], Key["name"]} -> "Other",
    {Key["comparison"], Key["baseline"], Key["outcome"]} -> "one_pass",
    {Key["comparison"], Key["hit"]} -> False,
    {Key["comparison"], Key["parent"], Key["misses"], 1, Key["ticks"]} -> 32,
    {Key["comparison"], Key["focus"], Key["parent"], Key["trace"], Key["states"], 1} -> "503",
    {Key["comparison"], Key["focus"], Key["child"], Key["witness"], Key["value"]} -> "1"}, invalidCopy] &&
  FailureQ[ImportOrbitExport[FileNameJoin[{here, "3729-a.trace.json"}]]] &&
  FailureQ[ImportOrbitExport[FileNameJoin[{here, "missing-export.json"}]]],
  "Reject inconsistent exports, missing files and single traces"];

historyFile = FileNameJoin[{here, "historical.json"}];
history = ImportOrbitHistory[historyFile];
check[AssociationQ[history] && buttonRuns[book, "Open history"] === {history} &&
  Lookup[history["Quick"], {"eligible", "proposals", "hits", "threshold", "feasible"}] === {128, 781, 1, 8, False} &&
  Lookup[history["Counts"], {"eligible", "proposals", "hits", "flagged_hits", "false_positives",
    "missed_hits", "persist_64", "filtered"}] === {20000, 144383, 80, 59, 2, 21, 16, 9},
  "Open historical summary offline, preserving the failed quick screen and all selection counts"];
(* Exercise both popup setters and the resulting comparison controls. *)
filter = "all"; selected = Automatic;
historyView[] := OrbitLab`Private`historyPanel[history, filter, selected];
menus[] := Cases[historyView[], PopupMenu[Dynamic[_, setter_], items_] :> {setter, items}, Infinity];
check[Length[menus[][[2, 2]]] === 82 &&
  (Length[Select[history["Pairs"], #]] & /@ Values[OrbitLab`Private`historyFilters]) === {80, 59, 2, 21, 16, 9},
  "All 82 saved pairs filter by hit, probe, deadline and fixed-seed tests"];
menus[][[1, 1]]["filtered"];
check[menus[][[2, 2]] === {3533, 3729, 5638, 13991, 15043, 15761, 16813, 17145, 19737} &&
  Counts[Map[#["Followup"]["kind"] &, Lookup[history["Pairs"], menus[][[2, 2]]]]] ===
    <|"growth" -> 2, "delayed_descent" -> 2, "cycle" -> 5|>,
  "Follow-up keeps original one-based numbers and distinguishes all nine longer outcomes"];
menus[][[2, 1]][3729];
history3729 = historyView[];
historicalPair = history["Pairs"][selected]["Comparison"];
check[selected === 3729 && !FreeQ[history3729, "Proposal  25823"] && !FreeQ[history3729, "Focus seed  504"] &&
  !FreeQ[history3729, "4,000-bit limit at tick 3992    /    separate growth argument"] &&
  !FreeQ[history3729, "python3 -B -m orbitlab explain --pair 3729 --output case-3729"] &&
  historicalPair["Parent"]["status"] === "pass" && historicalPair["Child"]["minimum_failure"] === "504" &&
  historicalPair["Focus"]["Parent"]["Trace"]["States"] === {504, 0} &&
  historicalPair["Focus"]["Child"]["Trace"]["States"] === Take[trace["States"], 33] &&
  buttonRuns[ToBoxes[history3729], "Deadline 32"] === {32},
  "Selecting pair 3729 recovers the edit order B to A and both prefixes from 504"];
snapshot = history3729 /. HoldPattern[PopupMenu[Dynamic[expr_, _], choices_]] :> PopupMenu[expr, choices];
menus[][[1, 1]]["false_positives"];
check[selected === Automatic && menus[][[2, 2]] === {2571, 19093} && !FreeQ[historyView[], "BOTH FAIL"] &&
  FreeQ[historyView[], "Focus seed  504"], "New filter resets selection and shows only the two false positives"];
historyJSON = Import[historyFile, "RawJSON"];
badHistory[change_] := FailureQ[OrbitLab`Private`decodeHistory[ReplacePart[historyJSON, change]]];
idx = First[FirstPosition[Keys[history["Pairs"]], 3729]];
check[AllTrue[{{Key["format"]} -> "unknown", {Key["manifest"], Key["seed"]} -> 5,
    {Key["counts"], Key["hits"]} -> 79, {Key["quick"], Key["feasible"]} -> True,
    {Key["rows"], 2, Key["number"]} -> 24, {Key["rows"], 2, Key["proposal"]} -> 100,
    {Key["rows"], idx, Key["followup"]} -> Null, {Key["rows"], idx, Key["flagged"]} -> True,
    {Key["rows"], idx, Key["followup"], Key["growth_argument"]} -> Null,
    {Key["rows"], idx, Key["comparison"], Key["child"], Key["minimum_failure"]} -> "505",
    {Key["rows"], idx, Key["comparison"], Key["focus"], Key["child"], Key["trace"], Key["states"], 1} -> "503"},
    badHistory] && FailureQ[ImportOrbitHistory[exportFile]], "Reject inconsistent summary metadata, filters and witnesses"];
(* M07 reconstructs every step independently, including gaps in long files. *)
cases = AssociationMap[ImportOrbitWitness[OrbitLab`Private`witnessPath[#]] &, {15043, 5638, 16813, 3729, 3533}];
check[AllTrue[Values[cases], AssociationQ] && buttonRuns[book, "Open witness"] === {cases[15043]} &&
  FailureQ[ImportOrbitObservations[OrbitLab`Private`witnessPath[15043]]] &&
  FailureQ[ImportOrbitWitness[historyFile]] && FailureQ[OrbitWitnessView[cases[15043], 3]],
  "Open the five witness files offline, separate from blind observations"];
witnessRun[n_, i_] := cases[n]["Traces"][[i]];
cyclePanel = OrbitWitnessView[cases[15043]];
check[witnessRun[15043, 1]["Trace"]["States"] === Take[ruleStates[4], 9] &&
  !FreeQ[cyclePanel, "Period 8     /     187735  \[RightArrow]  1466     /     tick 8 returns to tick 0"] &&
  !FreeQ[cyclePanel, "10110111010"] && FreeQ[cyclePanel, _Dynamic] &&
  Count[ToBoxes[cyclePanel], _GraphicsBox, Infinity] === 1,
  "Static cycle report with the closing edge, seed bits and exact period"];
check[witnessRun[5638, 1]["Trace"]["States"] === Take[ruleStates[5], 87] &&
  !FreeQ[OrbitWitnessView[cases[5638]], Point[{86, 0}]] &&
  Lookup[cases[16813]["Sweeps"], "child"] === {561, 4009, Null} &&
  Lookup[cases[16813]["Traces"], "Ticks"] === {1, 33, 1, 78} &&
  !FreeQ[OrbitWitnessView[cases[16813], 4], "First descent at tick 78 to 1447"],
  "Separate a seed's late descent from the later deadlines over all seeds"];
check[witnessRun[3729, 2]["Trace"]["States"] === Table[504 2^t, {t, 0, 3992}] &&
  witnessRun[3533, 2]["Trace"]["States"] === NestList[OrbitLab`Private`examples[[6, 4]], 1225, 998] &&
  witnessRun[3729, 2]["Proof"]["kind"] === "checked_doubling" &&
  Lookup[witnessRun[3533, 2]["Proof"], {"kind", "checker"}] ===
    {"checked_blocks", "orbitlab.historical_evidence.certifies_3533_blocks"} &&
  !FreeQ[OrbitWitnessView[cases[3533]], "Growing block with checked bit conditions"] &&
  AllTrue[{3729, 3533}, !FreeQ[OrbitWitnessView[cases[#]], witnessRun[#, 2]["Proof"]["source"]] &],
  "Reconstruct 4,001-bit and 4,003-bit states and distinguish the two growth arguments"];
rawWitness[n_] := Import[OrbitLab`Private`witnessPath[n], "RawJSON"];
rejectWitness[data_, change_] := FailureQ[OrbitLab`Private`decodeWitness[ReplacePart[data, change]]];
blockFile = rawWitness[3533];
oldBlockFile = ReplacePart[blockFile, {Key["traces"], 2, Key["proof"]} -> OrbitLab`Private`written3533];
oldBlock = OrbitLab`Private`decodeWitness[oldBlockFile];
check[oldBlock["Traces"][[2]]["Proof"]["checker"] === Null &&
    oldBlock["Traces"][[2]]["Trace"] === witnessRun[3533, 2]["Trace"] &&
    !FreeQ[OrbitWitnessView[oldBlock], "Written growing-block argument"] &&
    FreeQ[OrbitWitnessView[oldBlock], "Growing block with checked bit conditions"],
  "Read the original 3533 hand argument without upgrading its evidence"];
check[AllTrue[{oldBlockFile, blockFile}, Function[file,
      rejectWitness[file, {Key["traces"], 2, Key["proof"], Key["argument"], 1} -> "unverified"] &&
      rejectWitness[file, {Key["traces"], 2, Key["proof"], Key["source"]} -> "unverified"]]] &&
    rejectWitness[oldBlockFile, {Key["traces"], 2, Key["proof"], Key["kind"]} -> "checked_blocks"] &&
    rejectWitness[blockFile, {Key["traces"], 2, Key["proof"], Key["checker"]} -> Null],
  "Reject altered sources, arguments and checker labels in both 3533 records"];
cycleFile = rawWitness[15043];
check[AllTrue[{
    {Key["traces"], 1, Key["cycle"], Key["period"]} -> 7,
    {Key["traces"], 1, Key["states"], 1, Key["binary"]} -> "01011101101",
    {Key["traces"], 1, Key["states"], 2} -> <|"tick" -> 1, "value" -> "2913", "binary" -> "101101100001"|>,
    {Key["traces"], 1, Key["states"], 4, Key["tick"]} -> 4,
    {Key["pair"], Key["edit"], Key["before"]} -> 4,
    {Key["sweeps"], 3, Key["parent"]} -> Null}, rejectWitness[cycleFile, #] &],
  "Reject a wrong period, reversed bits, changed transition, wrong tick, edit or sweep"];
check[AllTrue[{3729, 3533}, Function[n, Module[{file = rawWitness[n], withoutProof},
    withoutProof = OrbitLab`Private`decodeWitness[ReplacePart[file, {
      {Key["replay"]} -> file["replay"] <> " --no-proof", {Key["traces"], 2, Key["proof"]} -> Null}]];
    withoutProof["Traces"][[2]] === ReplacePart[witnessRun[n, 2], Key["Proof"] -> Null] &&
    FreeQ[OrbitWitnessView[withoutProof], _Hyperlink] &&
    rejectWitness[file, {Key["traces"], 2, Key["proof"], Key["source"]} -> "unverified"] &&
    rejectWitness[file, {Key["traces"], 2, Key["states"], -1, Key["value"]} -> "1"]]]],
  "Withholding the argument keeps the observed cutoff. A changed source or wide state fails."];
If[MemberQ[args, "--witnesses"],
  allDir = args[[First[FirstPosition[args, "--witnesses"]] + 1]];
  countViews[n_] := Module[{r = ImportOrbitWitness[FileNameJoin[{allDir, IntegerString[n] <> ".json"}]]},
    If[AssociationQ[r] && r["Number"] === n && AllTrue[Range[Length[r["Traces"]]],
       Count[ToBoxes[OrbitWitnessView[r, #]], _GraphicsBox, Infinity] === 1 &], Length[r["Traces"]], 0]];
  views = countViews /@ Keys[history["Pairs"]];
  check[Min[views] >= 2 && Total[views] === 174, "Import all 82 M05 witnesses and build 174 static views"]];

(* The blind samples and the outcome table are disjoint file formats. *)
gallery[name_] := FileNameJoin[{here, "observers", name <> ".json"}];
smallObs = ImportOrbitObservations[gallery["small"]];
largeObs = ImportOrbitObservations[gallery["probes"]];
outcomes = ImportOrbitOutcomes[gallery["outcomes"]];
check[AllTrue[{smallObs, largeObs, outcomes}, AssociationQ] &&
    buttonRuns[book, "Small orbits"] === {smallObs} && buttonRuns[book, "Larger probes"] === {largeObs} &&
    buttonRuns[book, "Show outcomes"] === {outcomes} && FreeQ[OrbitObserver[], "outcomes.json"] &&
    FailureQ[ImportOrbitObservations[gallery["outcomes"]]] && FailureQ[ImportOrbitOutcomes[gallery["small"]]],
    "Open each observer sample independently and keep outcomes in a separate panel"];
members[doc_] := Flatten[Lookup[Values[doc["Pairs"]], "Sides"], 1];
check[{Length[smallObs["Starts"]], Length[largeObs["Starts"]]} === {64, 24} &&
    Length[smallObs["Pairs"]] == 64 && Length[largeObs["Pairs"]] == 64 &&
    AllTrue[{smallObs, largeObs}, Function[doc, AllTrue[members[doc], Function[m,
      With[{s = m["Trace"]["States"]}, Length[s] == 33 && MemberQ[doc["Starts"], First[s]] &&
        IntegerLength[Max[s], 2] == m["Summary"]["peak_bits"]]]]]] &&
    Max[Lookup[Lookup[members[smallObs], "Trace"], "States"]] >= 256 &&
    Max[Lookup[Lookup[members[largeObs], "Trace"], "States"]] > 2^64,
    "Permitted peak traces retain every tick, large states and exact integers"];
obsPage = 1; choice = Automatic; hori = "flip_changes"; vert = "peak_bits";
obsView[] := OrbitLab`Private`observerPanel[smallObs, obsPage, choice, hori, vert];
pointList = Lookup[Lookup[members[smallObs], "Summary"], {hori, vert}];
coords = Cases[obsView[], Point[p_List] :> p, Infinity];
check[coords === DeleteDuplicates[pointList] && Length[coords] < Length[pointList] &&
    FreeQ[obsView[], _String?(StringStartsQ[#, "family.v1:"] &)],
    "Plot one selectable point per distinct pair of measured coordinates, without lineage"];
clicks[] := Cases[ToBoxes[obsView[]], HoldPattern["MouseClicked" :> action_] :> Hold[action], Infinity];
tie = FirstPosition[coords, p_List /; Count[pointList, p] > 1, None, {1}][[1]];
ReleaseHold[clicks[][[tie]]]; firstChoice = choice;
ReleaseHold[clicks[][[tie]]];
check[choice =!= firstChoice && pointList[[choice]] === pointList[[firstChoice]] === coords[[tie]] &&
    !FreeQ[obsView[], members[smallObs][[choice]]["Trace"]["Rule"]] &&
    !FreeQ[obsView[], members[smallObs][[choice]]["Trace"]["States"]],
    "The graphics click handler cycles through coincident members and plays the selected trace"];
obsMenu = FirstCase[obsView[], PopupMenu[Dynamic[_, setter_], ids_] :> {setter, ids}, None, Infinity];
obsMenu[[1]][Last[obsMenu[[2]]]];
FirstCase[obsView[], SetterBar[Dynamic[_, setter_], {1 -> "Left", 2 -> "Right"}] :> setter[2], None, Infinity];
check[choice === Length[pointList] && !FreeQ[obsView[], Last[members[smallObs]]["Trace"]["Rule"]],
    "The case and side selectors reach the last member on the page"];
smallJSON = Import[gallery["small"], "RawJSON"];
badObs[change_] := FailureQ[OrbitLab`Private`decodeObservations[ReplacePart[smallJSON, change]]];
check[AllTrue[{{Key["access"]} -> "probes", {Key["ticks"]} -> 31, {Key["starts"], 1} -> 256,
    {Key["rows"], 1, Key["id"]} -> "Pair 3729", {Key["rows"], 1, Key["score"]} -> 99,
    {Key["rows"], 1, Key["sides"], 1, Key["states"], 1} -> "256",
    {Key["rows"], 1, Key["sides"], 1, Key["summary"], Key["flip_pairs"]} -> 78}, badObs] &&
    FailureQ[OrbitLab`Private`decodeObservations[Append[smallJSON, "hit" -> True]]] &&
    AllTrue[{{Key["rows"], 1}, {Key["rows"], 1, Key["sides"], 1},
      {Key["rows"], 1, Key["sides"], 1, Key["summary"]}},
      FailureQ[OrbitLab`Private`decodeObservations[MapAt[Append[#, "hit" -> True] &, smallJSON, #]]] &],
    "Reject extra hidden fields at every level, changed budgets, scores and uncharged traces"];
outPage = 1; outChoice = Automatic;
outView[] := OrbitLab`Private`outcomePanel[outcomes, outPage, outChoice];
check[Lookup[outcomes["Overall"], {"pairs", "hits", "probe_hits", "probe_false_positives"}] ===
     {20000, 80, 59, 2} && Sort[Keys[outcomes["Pairs"]]] ===
       Union[Keys[smallObs["Pairs"]], Keys[largeObs["Pairs"]]],
    "Post-evaluation sample covers the union of both galleries and reports full-pool probe counts"];
outID = First[Keys[outcomes["Pairs"]]];
check[!FreeQ[outView[], outcomes["Pairs"][outID]["family_id"]] &&
    AllTrue[{smallObs, largeObs}, Function[doc, AllTrue[Keys[doc["Pairs"]],
      doc["Pairs"][#]["Score"] === outcomes["Pairs"][#]["scores"][doc["Access"]] &]]],
    "Each blind case score agrees with the matching ID in the separate outcomes view"];
rawOutcomes = Import[gallery["outcomes"], "RawJSON"];
summary = outcomes["Overall"];
check[summary["top_1pct"] === 200 &&
    Lookup[summary["top_1pct_hits"], {"small", "probes", "source", "random"}] === {17, 60, 12, 0} &&
    Abs[summary["expected_top_hits"]["source"] - 20 (11/132)] < 10^-10 &&
    Abs[summary["expected_top_1pct_hits"]["random"] - 200 (80/20000)] < 10^-10 &&
    Round[1000 Lookup[summary["auc"], {"small", "probes", "source", "random"}]] === {676, 869, 566, 500} &&
    !FreeQ[outView[], "AUC"] && !FreeQ[outView[], "Top 1% (200)"],
    "Show saved and tie-averaged hits at both cuts and full-pool AUC"];
legacyPost = OrbitLab`Private`decodeOutcomes[MapAt[
    KeyDrop[#, {"top_1pct", "top_1pct_hits", "expected_top_hits", "expected_top_1pct_hits", "auc"}] &,
    rawOutcomes, {Key["overall"]}]];
check[legacyPost["Pairs"] === outcomes["Pairs"] &&
    FreeQ[OrbitLab`Private`outcomePanel[legacyPost, outPage, outChoice], "AUC"],
    "Open original v1 outcomes without inventing absent metrics"];
badMetric[change_] := FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawOutcomes, change]]];
check[FailureQ[OrbitLab`Private`decodeOutcomes[MapAt[KeyDrop[#, "auc"] &, rawOutcomes, {Key["overall"]}]]] &&
    AllTrue[{{Key["overall"], Key["top_1pct"]} -> 199,
      {Key["overall"], Key["top_1pct_hits"], Key["probes"]} -> 0,
      {Key["overall"], Key["expected_top_hits"], Key["small"]} -> 20.1,
      {Key["overall"], Key["expected_top_1pct_hits"], Key["random"]} -> 0.9,
      {Key["overall"], Key["auc"], Key["probes"]} -> Null,
      {Key["overall"], Key["auc"], Key["small"]} -> 1.1,
      {Key["overall"], Key["auc"], Key["source"]} -> 0.5}, badMetric],
    "Reject partial metrics, impossible totals and inconsistent source or random baselines"];
noHits = ReplacePart[rawOutcomes, {{Key["rows"]} -> Select[rawOutcomes["rows"], !#["hit"] &],
    {Key["overall"]} -> Join[summary, <|"hits" -> 0, "probe_hits" -> 0, "source_hits" -> 0,
      "probe_false_positives" -> 61, "source_false_positives" -> 132|>,
      Map[Map[0 &, #] &, KeyTake[summary, {"top_hits", "top_1pct_hits", "expected_top_hits", "expected_top_1pct_hits"}]],
      <|"auc" -> Map[Null &, summary["auc"]]|>]}];
check[AssociationQ[OrbitLab`Private`decodeOutcomes[noHits]] &&
    FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[noHits, {Key["overall"], Key["auc"], Key["random"]} -> 0.5]]],
    "AUC must be undefined without both classes, including for random"];
check[FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawOutcomes,
    {Key["overall"], Key["probe_hits"]} -> 0]]] &&
    FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawOutcomes,
    {Key["overall"], Key["top_hits"], Key["probes"]} -> 0]]],
    "Reject post-evaluation totals contradicted by the probe gallery"];
If[MemberQ[args, "--driver"],
  observerDir = CreateDirectory[];
  observed = FileNameJoin[{observerDir, "observer run"}];
  runObs = RunProcess[{"python3", "-B", "-m", "orbitlab", "observe", "--quick", "--output", observed},
    All, ProcessDirectory -> DirectoryName[here]];
  fresh = ImportOrbitObservations[FileNameJoin[{observed, "small.json"}]];
  freshPost = ImportOrbitOutcomes[FileNameJoin[{observed, "outcomes.json"}]];
  rawPost = Import[FileNameJoin[{observed, "outcomes.json"}], "RawJSON"];
  DeleteDirectory[observerDir, DeleteContents -> True];
  check[runObs["ExitCode"] === 0 && Length[fresh["Pairs"]] === 128 &&
    Keys[fresh["Pairs"]] === Keys[freshPost["Pairs"]] && freshPost["Overall"]["hits"] === 1 &&
    freshPost["Overall"]["top_1pct"] === 2 && Length[OrbitLab`Private`pageIDs[fresh["Pairs"], 2]] === 64,
    "Open a fresh quick pool and reach its second page without rerunning observed orbits"];
  check[FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawPost,
      {Key["overall"], Key["hits"]} -> 2]]] &&
    FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawPost,
      {Key["overall"], Key["source_false_positives"]} -> 1]]],
    "Check exact hit and flag counts when all cases are present"];
  check[FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawPost,
      {Key["overall"], Key["expected_top_hits"], Key["small"]} -> 0.1]]] &&
    FailureQ[OrbitLab`Private`decodeOutcomes[ReplacePart[rawPost,
      {Key["overall"], Key["auc"], Key["probes"]} -> 0.9]]],
    "Recompute tie expectations and AUC when every score and label is present"];
  quickDir = CreateDirectory[];
  quickFile = FileNameJoin[{quickDir, "quick summary.json"}];
  quickRun = RunProcess[{"python3", "-B", "-m", "orbitlab", "historical", "--quick", "--output", quickFile},
    All, ProcessDirectory -> DirectoryName[here]];
  quickSummary = ImportOrbitHistory[quickFile];
  DeleteDirectory[quickDir, DeleteContents -> True];
  check[quickRun["ExitCode"] === 0 && quickSummary["Quick"] === history["Quick"] &&
    Keys[quickSummary["Pairs"]] === {24} && quickSummary["Pairs"][24]["Proposal"] === 123 &&
    !FreeQ[OrbitLab`Private`historyPanel[quickSummary, "filtered", Automatic], "No pairs match this filter."],
    "Open a fresh quick summary and handle a filter with no matching pairs"];
  (* Create real exports in isolation, then remove the databases before decoding. *)
  exported[id_, options___] := Module[{folder = CreateDirectory[], db, cmd, run, saved},
    db = FileNameJoin[{folder, "test.sqlite"}];
    cmd[args___] := RunProcess[{"python3", "-B", "-m", "orbitlab", args}, All,
      ProcessDirectory -> DirectoryName[here]];
    run = cmd["run", db, Sequence @@ OrbitLab`Private`pairFiles[id], options];
    saved = If[run["ExitCode"] === 0, cmd["export", db, "--index", "0"], run];
    DeleteDirectory[folder, DeleteContents -> True];
    If[saved["ExitCode"] =!= 0, Print[saved["StandardError"]]; Exit[1]];
    ImportString[saved["StandardOutput"], "RawJSON"]];
  compact = exported["16813", "--cutoff", "4096", "--small-cutoff", "256", "--deadline", "64",
    "--horizon", "96", "--focus-seed", "4015", "--evidence-limit", "1"];
  compactView = OrbitLab`Private`decodeExport[compact]["Comparison"];
  check[compactView["EvidenceLimit"] === 1 && compactView["Parent"]["miss_count"] === 4 &&
    First[compactView["Parent"]["misses"]]["seed"] === "4009" && compactView["Seed"] === 4015 &&
    compactView["Focus"]["Parent"]["Ticks"] === 78 &&
    !FreeQ[OrbitComparisonView[compactView], "Evidence limit per list   1     /     counts include every tested seed"],
    "Compact export preserves a focused miss outside the retained list"];
  stopped = exported["3729", "--cutoff", "4096", "--small-cutoff", "512", "--deadline", "32",
    "--stop-on-reject", "--evidence-limit", "1"];
  rejected = OrbitLab`Private`decodeExport[stopped];
  rejectedPanel = OrbitLab`Private`exportPanel[rejected];
  check[rejected["Comparison"]["BaselineOnly"] === True && rejected["Comparison"]["Cutoff"] === 512 &&
    rejected["Manifest"]["budgets"]["cutoff"] === 4096 && rejected["Hit"] === False &&
    !FreeQ[rejectedPanel, "BASELINE ONLY"] && !FreeQ[rejectedPanel, "Larger test skipped"],
    "Early rejection shows only the measured range and labels the skipped test"];
  unresolved = exported["3729", "--cutoff", "16", "--small-cutoff", "8", "--deadline", "32",
    "--max-bits", "1", "--focus-seed", "3", "--stop-on-reject", "--evidence-limit", "1"];
  u = OrbitLab`Private`decodeExport[unresolved]["Comparison"];
  check[u["Outcome"] === "inconclusive" && u["BaselineOnly"] === False &&
    !FreeQ[OrbitComparisonView[u], "0 of 14 passed     /     14 unresolved"],
    "Unresolved baseline continues the sweep and shows the full count for a capped list"];
  check[AllTrue[{ReplacePart[stopped, {Key["manifest"], Key["budgets"], Key["stop_on_reject"]} -> False],
      ReplacePart[stopped, {Key["comparison"], Key["outcome"]} -> "one_pass"],
      ReplacePart[compact, {Key["manifest"], Key["budgets"], Key["evidence_limit"]} -> 2],
      ReplacePart[compact, {Key["comparison"], Key["parent"], Key["misses"]} -> {}]},
      FailureQ[OrbitLab`Private`decodeExport[#]] &], "Reject inconsistent early-stop or capped evidence"];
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
  compare[id_, args___] := RunOrbitComparison[Sequence @@ OrbitLab`Private`pairFiles[id], args];
  pair = compare["3729", 512, 32];
  check[buttonRuns[book, "Compare"] === {pair} && pair["Outcome"] === "one_pass" &&
    pair["Seed"] === 504 && pair["Parent"]["minimum_failure"] === "504" &&
    pair["Parent"]["minimum_width"] === 9 && pair["Focus"]["Child"]["Trace"]["States"] === {504, 0} &&
    Lookup[pair["Pair"]["edit"], {"before", "after", "path"}] === {"xor", "add", {1, 2, 0}} &&
    compare["3729", 256, 32]["Outcome"] === "both_pass",
    "Saved Compare button shows the nine-bit split with minimum 504 after two eight-bit passes"];
  pairView = OrbitComparisonView[pair];
  pairBoxes = ToBoxes[pairView];
  finalView = initialView[pairView /. {HoldPattern[Set[s_Symbol, 1]] :> Set[s, 32],
    HoldPattern[Set[s_Symbol, "Low"]] :> Set[s, "High"]}];
  check[buttonRuns[pairBoxes, "Deadline 32"] === {32} && buttonRuns[pairBoxes, "Descent 1"] === {1} &&
    buttonRuns[pairBoxes, "Start"] === {0} && buttonRuns[pairBoxes, "End"] === {32} &&
    Count[pairView, _Slider, Infinity] === 1 && Count[pairView, _SetterBar, Infinity] === 1 &&
    !FreeQ[finalView, "No state after tick 1"] && !FreeQ[finalView, "2164663517184"] &&
    (bitLabels /@ Cases[finalView, _Graphics, Infinity]) === ConstantArray[{40, 36, 32, 28, 24}, 2],
    "Shared playback jumps between both events"];
  check[AllTrue[{<|"Seed" -> 503|>, <|"Outcome" -> "both_pass"|>, <|"Focus" -> <||>|>,
      <|"SameValuesBelow" -> 4|>, <|"FirstDifferentInput" -> None|>,
      <|"Pair" -> Append[pair["Pair"], "edit" -> Append[pair["Pair"]["edit"], "path" -> {0}]]|>,
      <|"Parent" -> Append[pair["Parent"], "minimum_failure" -> Null]|>,
      <|"Parent" -> Append[pair["Parent"], "miss_count" -> 2]|>,
      <|"Child" -> Append[pair["Child"], "passed" -> 509]|>},
    FailureQ[OrbitComparisonView[Join[pair, #]]] &], "Reject comparisons with inconsistent summaries or focus"];
  unknownPair = compare["3729", 80, 32, "MaxBits" -> 10];
  obscured = compare["3533", 8, 2, "MaxBits" -> 3];
  check[unknownPair["Outcome"] === "inconclusive" && unknownPair["Seed"] === 79 &&
    obscured["Parent"]["first_failure"] === "4" && obscured["Parent"]["minimum_failure"] === Null &&
    !FreeQ[OrbitComparisonView[obscured], "First miss 4 observed, minimum unknown"],
    "An unresolved start prevents a claimed pass or an unverified minimum"];
  late = compare["5638", 1009, 64, "Horizon" -> 96, "FocusSeed" -> 2];
  check[late["Seed"] === 2 && First[late["Parent"]["misses"]]["witness"]["tick"] === 86 &&
    compare["16813", 562, 64, "FocusSeed" -> 561]["Focus"]["Parent"]["Ticks"] === 33 &&
    compare["15043", 1467, 64]["Focus"]["Parent"]["Witness"]["Period"] === 8,
    "Focused playback preserves off-screen evidence and the other supplied pairs"];
  zeroHorizon = compare["3729", 3, 0];
  check[zeroHorizon["Outcome"] === "both_fail" &&
    MatchQ[RunOrbitComparison[First[files], First[files], 3, 1], Failure["OrbitDriver", _]],
    "Zero deadline and Python rejection of identical rules"];
  shift[i_] := "examples/shift-" <> IntegerString[i] <> ".json";
  belowEight = RunOrbitComparison[shift[2], shift[3], 8, 32];
  split = RunOrbitComparison[shift[2], shift[3], 16, 32];
  agreement[r_] := Lookup[r, {"SameValuesBelow", "FirstDifferentInput"}];
  check[agreement[pair] === {3, 3} && agreement[split] === {8, 8} &&
    agreement[belowEight] === {8, None} && agreement[zeroHorizon] === {0, None} &&
    agreement[compare["3729", 8, 2, "MaxBits" -> 1]] === {2, None} &&
    agreement[compare["3729", 8, 2, "MaxBits" -> 2^53 - 1]] === {3, 3},
    "One-step agreement distinguishes a mismatch, full coverage and truncated checks"];
  check[RunOrbitComparison[shift[1], shift[2], 16, 32]["Outcome"] === "both_pass" &&
    belowEight["Outcome"] === "both_pass" &&
    split["Outcome"] === "one_pass" && split["Child"]["minimum_failure"] === "8" &&
    split["Focus"]["Child"]["Trace"]["States"] === {8, 12, 14, 15, 15} &&
    buttonRuns[ToBoxes[OrbitComparisonView[split]], "Entry 3"] === {3},
    "Three supplied shift rules and the child cycle at seed eight"];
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
initialPanel = initialView[OrbitExplorer[]];
check[Count[ToBoxes[initialPanel], _GraphicsBox, Infinity] == 2, "Initial explorer state"];
If[MemberQ[args, "--frontend"],
  picture = UsingFrontEnd[Rasterize[initialPanel, "Image", ImageResolution -> 96]];
  check[ImageQ[picture] && Min[ImageDimensions[picture]] > 500, "Front-end rendering"];
  scanPicture = UsingFrontEnd[Rasterize[initialView[OrbitScanPair[]], "Image", LightDark -> "Light", ImageResolution -> 96]];
  check[ImageQ[scanPicture] && Min[ImageDimensions[scanPicture]] > 500, "Scanner comparison rendering"];
  If[failures == 0 && MemberQ[args, "--proof-preview"],
    Export[FileNameJoin[{here, "scan-preview.png"}], scanPicture]];
  offlinePanel = initialView[OrbitExportViewer[] /. {
    HoldPattern[Set[s_Symbol, None]] :> Set[s, record],
    HoldPattern[Set[s_Symbol, ""]] :> Set[s, "3729.export.json"]}];
  offlinePicture = UsingFrontEnd[Rasterize[offlinePanel, "Image", ImageResolution -> 96]];
  check[ImageQ[offlinePicture] && Min[ImageDimensions[offlinePicture]] > 500 &&
    !FreeQ[offlinePanel, IntegerString[504 2^96]] && !FreeQ[offlinePanel, "No state after tick 1"] &&
    Count[ToBoxes[offlinePanel], _GraphicsBox, Infinity] == 2, "Offline export rendering at tick 96"];
  If[failures == 0 && MemberQ[args, "--export-preview"],
    Export[FileNameJoin[{here, "export-preview.png"}], offlinePicture]];
  historyPanel = initialView[snapshot];
  historyPicture = UsingFrontEnd[Rasterize[historyPanel, "Image", ImageResolution -> 96]];
  check[ImageQ[historyPicture] && Min[ImageDimensions[historyPicture]] > 500 &&
    Count[ToBoxes[historyPanel], _GraphicsBox, Infinity] === 2 &&
    !FreeQ[historyPanel, "0"] && !FreeQ[historyPanel, "1008"], "Historical comparison rendering at tick 1"];
  If[failures == 0 && MemberQ[args, "--history-preview"],
    Export[FileNameJoin[{here, "history-preview.png"}], historyPicture]];
  witnessPicture = UsingFrontEnd[Rasterize[cyclePanel, "Image", LightDark -> "Light", ImageResolution -> 96]];
  check[ImageQ[witnessPicture] && Min[ImageDimensions[witnessPicture]] > 500,
    "Static witness report rendering"];
  If[failures == 0 && MemberQ[args, "--witness-preview"],
    Export[FileNameJoin[{here, "witness-preview.png"}], witnessPicture]];
  choice = Automatic;
  observerPicture = UsingFrontEnd[Rasterize[initialView[obsView[]] /.
    HoldPattern[Dynamic[expr_, ___]] :> expr, "Image", LightDark -> "Light", ImageResolution -> 96]];
  check[ImageQ[observerPicture] && Min[ImageDimensions[observerPicture]] > 500 &&
    Count[ToBoxes[initialView[obsView[]]], _GraphicsBox, Infinity] === 3, "Observer scatter and trace rendering"];
  outcomePicture = UsingFrontEnd[Rasterize[outView[], "Image", LightDark -> "Light", ImageResolution -> 96]];
  check[ImageQ[outcomePicture] && Min[ImageDimensions[outcomePicture]] > 300,
    "Post-evaluation ranking table rendering"];
  If[failures == 0 && MemberQ[args, "--observer-preview"],
    Export[FileNameJoin[{here, "observer-preview.png"}], observerPicture]];
  If[MemberQ[args, "--driver"],
    analysisPanel = initialView[OrbitAnalysisView[delayed]];
    analysisPicture = UsingFrontEnd[Rasterize[analysisPanel, "Image", ImageResolution -> 96]];
    check[ImageQ[analysisPicture] && Min[ImageDimensions[analysisPicture]] > 500 &&
      Count[ToBoxes[analysisPanel], _GraphicsBox, Infinity] == 2, "Front-end report rendering"];
    comparisonPanel = initialView[OrbitComparer[] /. HoldPattern[Set[s_Symbol, None]] :> Set[s, pair]];
    comparisonPicture = UsingFrontEnd[Rasterize[comparisonPanel, "Image", ImageResolution -> 96]];
    check[ImageQ[comparisonPicture] && Min[ImageDimensions[comparisonPicture]] > 500 &&
      Count[ToBoxes[comparisonPanel], _GraphicsBox, Infinity] == 2, "Front-end comparison rendering"];
    If[failures == 0 && MemberQ[args, "--preview"],
      Export[FileNameJoin[{here, "comparison-preview.png"}], comparisonPicture]]];
  If[failures == 0 && MemberQ[args, "--preview"],
    Export[FileNameJoin[{here, "preview.png"}], picture]]];
Exit[Min[failures, 1]];
