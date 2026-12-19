(* Wolfram Notebook interface for exact Orbit Lab traces. *)
BeginPackage["OrbitLab`"];

OrbitTrace::usage = "OrbitTrace[name, states] wraps exact nonnegative states starting at tick zero. OrbitTrace[name, step, seed, ticks] computes a local example.";
ImportOrbitTrace::usage = "ImportOrbitTrace[path] reads an orbit-lab.trace.v1 JSON file into an association.";
RunOrbitTrace::usage = "RunOrbitTrace[file, seed, steps] runs a Python rule from the Orbit Lab directory. Options include PythonExecutable, MaxSteps and MaxBits.";
OrbitRunner::usage = "OrbitRunner[] gives notebook controls for running a Python rule and viewing the result. It accepts the same options as RunOrbitTrace.";
RunOrbitAnalysis::usage = "RunOrbitAnalysis[file, seed, deadline] checks for descent by the inclusive deadline. Set the Horizon option to observe later events.";
OrbitAnalysisView::usage = "OrbitAnalysisView[report] displays a deadline answer and lets you jump to recorded events.";
OrbitAnalyzer::usage = "OrbitAnalyzer[] gives notebook controls for analyzing one Python rule and seed.";
ExportOrbitTrace::usage = "ExportOrbitTrace[path, trace] writes a portable JSON trace with exact decimal strings.";
OrbitFrame::usage = "OrbitFrame[trace, tick, side] draws the trace at one tick. Use Low or High as a string to choose the bit window.";
OrbitView::usage = "OrbitView[trace] opens interactive playback of a trace.";
OrbitExplorer::usage = "OrbitExplorer[] lets you change the rule, seed and number of steps in the reference examples.";

Begin["`Private`"];

format = "orbit-lab.trace.v1";
projectDir = DirectoryName[ExpandFileName[$InputFileName], 2];
bad[why_] := Failure["OrbitTrace", <|"MessageTemplate" -> why|>];
natural[n_] := IntegerQ[n] && n >= 0;
(* IntegerLength[0, 2] is zero. The display represents zero by its one digit. *)
bitWidth[n_] := Max[1, IntegerLength[n, 2]];
decimal[s_] := StringQ[s] && StringMatchQ[s, RegularExpression["0|[1-9][0-9]*"]];
valid[t_] := AssociationQ[t] && StringQ[t["Rule"]] && StringLength[t["Rule"]] > 0 &&
  ListQ[t["States"]] && Length[t["States"]] > 0 && AllTrue[t["States"], natural];

OrbitTrace[name_String, values_List] := With[{t = <|"Rule" -> name, "States" -> values|>},
  If[valid[t], t, bad["Supply a rule name and at least one nonnegative integer state."]]];
OrbitTrace[name_String, step_, seed_?natural, ticks_?natural] := Catch[
  OrbitTrace[name, NestList[Function[x, With[{y = step[x]},
    If[natural[y], y, Throw[bad["The step returned an invalid state."], invalidStep]]]],
    seed, ticks]], invalidStep];
OrbitTrace[___] := bad["Use a name and states, or a name, step function, nonnegative seed and tick count."];

decodeTrace[data_] := Module[{digits},
  If[!AssociationQ[data] || data["format"] =!= format || !StringQ[data["rule"]],
    Return[bad["Expected an Orbit Lab trace in format orbit-lab.trace.v1."]]];
  digits = data["states"];
  If[!ListQ[digits] || !AllTrue[digits, decimal],
    Return[bad["Each state must be a decimal string without a sign or extra leading zeros."]]];
  OrbitTrace[data["rule"], FromDigits /@ digits]
];

ImportOrbitTrace[path_String] := decodeTrace[Quiet[Check[Import[path, "RawJSON"], $Failed]]];

runDriver[command_, file_, seed_, steps_, python_, maxSteps_, maxBits_, args_] := Module[{response},
  If[!StringQ[python] || python == "" || file == "",
    Return[bad["Supply a Python executable and a rule file."]]];
  If[!natural[maxSteps] || !natural[maxBits] || maxBits == 0,
    Return[bad["MaxSteps must be a nonnegative integer and MaxBits a positive integer."]]];
  If[steps > maxSteps,
    Return[bad["The requested step count exceeds MaxSteps (" <> IntegerString[maxSteps] <> ")."]]];
  (* In an analysis, an over-budget seed is itself a recorded stop at tick zero. *)
  If[command == "trace" && bitWidth[seed] > maxBits,
    Return[bad["The seed exceeds MaxBits (" <> IntegerString[maxBits] <> ")."]]];
  If[!FileExistsQ[FileNameJoin[{projectDir, "orbitlab", "__main__.py"}]],
    Return[bad["The Python driver is missing. Keep the wolfram folder inside orbit-lab."]]];
  response = Quiet[RunProcess[Join[
    {python, "-B", "-m", "orbitlab", command, "--seed", IntegerString[seed]},
    If[command == "analyze", {"--max-steps", IntegerString[maxSteps]}, {}],
    args, {"--max-bits", IntegerString[maxBits], "--", file}],
    All, ProcessDirectory -> projectDir]];
  If[!AssociationQ[response],
    Return[bad["Could not start " <> python <> ". Check the PythonExecutable option."]]];
  If[response["ExitCode"] =!= 0,
    Return[Failure["OrbitDriver", <|"MessageTemplate" -> "Python exited with code `1`. `2`",
      "MessageParameters" -> {response["ExitCode"], StringTrim[response["StandardError"]]},
      "ExitCode" -> response["ExitCode"], "StandardError" -> response["StandardError"]|>]]];
  Quiet[Check[ImportString[response["StandardOutput"], "RawJSON"], bad["Invalid Python output."]]]
];

Options[RunOrbitTrace] = {"PythonExecutable" -> "python3", "MaxSteps" -> 4096, "MaxBits" -> 8192};
RunOrbitTrace[file_String, seed_?natural, steps_?natural, OptionsPattern[]] := Module[{data, trace},
  data = runDriver["trace", file, seed, steps, OptionValue["PythonExecutable"],
    OptionValue["MaxSteps"], OptionValue["MaxBits"], {"--steps", IntegerString[steps]}];
  If[FailureQ[data], Return[data]];
  trace = decodeTrace[data];
  If[FailureQ[trace], Return[trace]];
  If[Length[trace["States"]] =!= steps + 1 || First[trace["States"]] =!= seed,
    Return[bad["The driver returned a different seed or number of ticks."]]];
  trace
];
RunOrbitTrace[___] := bad["Supply a rule file, a nonnegative integer seed and a nonnegative tick count."];

(* Check the report against its observed prefix. Never extend a stopped trace to a deadline. *)
validAnalysis[a_] := Module[{states, seed, last, tick, before, d, h, bits, reason, w},
  If[!AssociationQ[a] || !valid[a["Trace"]], Return[False]];
  states = a["Trace"]["States"]; seed = First[states]; last = Last[states];
  tick = Length[states] - 1; before = Most[states];
  d = a["Deadline"]; h = a["Horizon"]; bits = a["MaxBits"];
  If[!AllTrue[{d, h, bits}, natural] || d > h || bits < 1 || tick > h || a["Ticks"] =!= tick ||
     Length[DeleteDuplicates[before]] =!= tick ||
     !AllTrue[before, # >= seed && bitWidth[#] <= bits &], Return[False]];
  reason = a["StopReason"]; w = a["Witness"];
  If[a["Answer"] =!= Which[reason === "descent" && tick <= d, "yes",
       reason === "bit_limit" && tick < d, "unknown", True, "no"], Return[False]];
  If[reason === "bit_limit", Return[w === None && bitWidth[last] > bits]];
  If[bitWidth[last] > bits, Return[False]];
  If[reason === "horizon", Return[w === None && tick == h && last >= seed && FreeQ[before, last]]];
  AssociationQ[w] && w["Tick"] === tick && w["Value"] === last && w["Kind"] === reason &&
    Switch[reason,
      "descent", last < seed,
      "repetition", natural[w["EntryTick"]] && w["EntryTick"] < tick &&
        w["Period"] === tick - w["EntryTick"] && states[[w["EntryTick"] + 1]] === last,
      _, False]
];

decodeAnalysis[data_, seed_, d_, h_, bits_] := Module[{trace, w, a},
  If[!AssociationQ[data] || data["format"] =!= "orbit-lab.analysis.v1" ||
     Lookup[data, {"seed", "deadline", "horizon", "max_bits"}] =!= {IntegerString[seed], d, h, bits},
    Return[bad["Expected an analysis with the requested seed and limits."]]];
  trace = decodeTrace[data["trace"]];
  If[FailureQ[trace] || trace["Rule"] =!= data["rule"] || First[trace["States"]] =!= seed ||
     IntegerString[Last[trace["States"]]] =!= data["last_state"],
    Return[bad["The analysis and its trace disagree."]]];
  w = data["witness"];
  If[w =!= Null && (!AssociationQ[w] || !decimal[w["value"]]),
    Return[bad["Invalid analysis witness."]]];
  a = <|"Trace" -> trace, "Deadline" -> d, "Horizon" -> h, "MaxBits" -> bits,
    "Ticks" -> data["ticks"], "Answer" -> data["answer"], "StopReason" -> data["stop_reason"],
    "Witness" -> If[w === Null, None,
      Join[<|"Kind" -> w["kind"], "Tick" -> w["tick"], "Value" -> FromDigits[w["value"]]|>,
        If[w["kind"] === "repetition", <|"EntryTick" -> w["entry_tick"], "Period" -> w["period"]|>, <||>]]]|>;
  If[validAnalysis[a], a, bad["The deadline answer or stop event disagrees with the trace."]]
];

Options[RunOrbitAnalysis] = Append[Options[RunOrbitTrace], "Horizon" -> Automatic];
RunOrbitAnalysis[file_String, seed_?natural, d_?natural, OptionsPattern[]] := Module[
  {h = Replace[OptionValue["Horizon"], Automatic -> d], bits = OptionValue["MaxBits"], data},
  If[!natural[h] || h < d, Return[bad["The horizon must be an integer at least as large as the deadline."]]];
  data = runDriver["analyze", file, seed, h, OptionValue["PythonExecutable"],
    OptionValue["MaxSteps"], bits, {"--deadline", IntegerString[d], "--horizon", IntegerString[h], "--include-trace"}];
  If[FailureQ[data], data, decodeAnalysis[data, seed, d, h, bits]]
];
RunOrbitAnalysis[___] := bad["Supply a rule file, a nonnegative integer seed and a nonnegative deadline."];

ExportOrbitTrace[path_String, t_] := If[valid[t],
  Quiet[Check[Export[path, <|"format" -> format, "rule" -> t["Rule"],
    "states" -> (IntegerString /@ t["States"])|>, "RawJSON"], bad["Unable to write trace."]]],
  bad["Supply a valid trace."]];

ink = RGBColor["#153248"]; teal = RGBColor["#007C76"]; amber = RGBColor["#CF5B21"];
muted = RGBColor["#496675"]; pale = RGBColor["#E1EAF0"];
label[s_, size_:12, color_:ink] := Style[s, FontFamily -> "Helvetica", FontSize -> size, FontColor -> color];
mono[s_, size_:12, color_:ink] := Style[s, FontFamily -> "Menlo", FontSize -> size, FontColor -> color];
card[body_] := Framed[body, FrameStyle -> pale, Background -> White, FrameMargins -> 14, RoundingRadius -> 5];

(* All positions are zero-based. Empty leading positions are distinct from zero bits. *)
bitChart[states_, tick_, side_] := Module[
  {n = Length[states], rows, start, width, cols, offset, x, bit, y, value, shade},
  rows = Min[13, n];
  start = Clip[tick - 6, {0, n - rows}];
  width = Max[bitWidth /@ states[[start + 1 ;; start + rows]]];
  cols = Min[32, Max[12, width]];
  offset = If[side === "High", Max[0, width - cols], 0];
  Graphics[{
    Text[label["tick", 11, muted], {-2.3, .7}],
    Table[bit = offset + cols - 1 - x;
      If[Mod[bit, 4] == 0 || x == 0 && Mod[bit, 4] >= 2,
        Text[mono[bit, 11, muted], {x + .5, .7}], Nothing], {x, 0, cols - 1}],
    Table[
      y = -r - 1; value = states[[start + r + 1]];
      shade = If[start + r == tick, amber, teal];
      {Text[mono[start + r, 12, If[start + r == tick, amber, muted]], {-2.3, y + .5}],
       Table[bit = offset + cols - 1 - x;
         {Which[bit >= bitWidth[value], GrayLevel[.975], BitGet[value, bit] == 1, shade, True, pale],
          Rectangle[{x + .055, y + .055}, {x + .945, y + .945}]}, {x, 0, cols - 1}],
       If[start + r == tick, {EdgeForm[Directive[amber, AbsoluteThickness[1.3]]],
         FaceForm[None], Rectangle[{0, y}, {cols, y + 1}]}, Nothing]},
      {r, 0, rows - 1}]},
    PlotRange -> {{-3.8, cols + .2}, {-rows - .25, 1.4}},
    ImageSize -> {620, 17 (rows + 2)}, AspectRatio -> Full, Background -> White]
];

widthChart[states_, tick_, deadline_] := Module[{widths, last, top, pts, marks},
  widths = bitWidth /@ states;
  last = Length[states] - 1; top = Max[2, Max[widths]];
  pts = Transpose[{Range[0, last], widths}];
  marks = DeleteDuplicates[Round[Subdivide[0, last, 4]]];
  Graphics[{
    {pale, Line[{{0, First[widths]}, {Max[1, last], First[widths]}}]},
    If[natural[deadline] && deadline <= last && deadline != tick,
      {muted, Dashed, Line[{{deadline, 0}, {deadline, top}}]}, Nothing],
    {teal, AbsoluteThickness[2], If[last > 0, Line[pts], Nothing]},
    {amber, Line[{{tick, 0}, {tick, top}}], AbsolutePointSize[8], Point[pts[[tick + 1]]]}},
    Frame -> {{True, False}, {True, False}}, FrameStyle -> muted,
    FrameTicks -> {{DeleteDuplicates[Round[Subdivide[0, top, 3]]], None}, {marks, None}},
    PlotRange -> {{0, Max[1, last]}, {0, top}}, PlotRangePadding -> Scaled[.035],
    ImageSize -> {620, 120}, AspectRatio -> Full, Background -> White]
];

render[t_, tick_, side_, deadline_:None] := Module[{states = t["States"], v, digits, status},
  v = states[[tick + 1]]; digits = IntegerString[v];
  status = Which[tick == 0, "initial state", v < First[states], "below seed",
    v == First[states], "equal to seed", True, "above seed"];
  Column[{
    Row[{label["Tick  " <> ToString[tick], 15, amber], Spacer[20],
      label[ToString[bitWidth[v]] <> If[v <= 1, " bit", " bits"], 14], Spacer[20],
      label[status, 13, muted]}],
    Pane[mono[digits, 14], {620, 38}, Scrollbars -> {Automatic, False}],
    label["Bit length by tick", 13], widthChart[states, tick, deadline],
    label["Binary states    /    one in color, zero in gray, unused positions blank", 12, muted],
    If[bitWidth[v] > 32, label["Showing a 32-bit window. Switch between low and high bits above.", 11, muted], Nothing],
    bitChart[states, tick, side]}, Spacings -> .55]
];

OrbitFrame[t_, tick_:0, side_:"Low"] := If[
  valid[t] && natural[tick] && tick < Length[t["States"]] && MemberQ[{"Low", "High"}, side],
  card[Column[{label[t["Rule"], 16, teal], render[t, tick, side]}]],
  bad["Check the trace, tick range and bit window."]];

saveTrace[t_] := Module[{path = SystemDialogInput["FileSave", "orbit.json"], result},
  If[StringQ[path], result = ExportOrbitTrace[path, t];
    If[FailureQ[result], MessageDialog["Could not save this trace."]]]];

(* The report remains fixed. Jump buttons only move the same cursor as the slider. *)
SetAttributes[analysisSummary, HoldFirst];
analysisSummary[pos_, a_] := With[
  {d = a["Deadline"], k = a["Ticks"], w = a["Witness"], answer = a["Answer"],
   reason = a["StopReason"], seed = First[a["Trace"]["States"]]},
  Column[{
    Row[{label["Seed", 12, muted],
      If[IntegerLength[seed] <= 18, mono[IntegerString[seed]],
        Pane[mono[IntegerString[seed]], {205, 35}, Scrollbars -> {Automatic, False}]],
      Spacer[10], label["Horizon", 12, muted], mono[IntegerString[a["Horizon"]]],
      Spacer[10], label["Bit limit", 12, muted], mono[IntegerString[a["MaxBits"]]]}, Spacer[7]],
    Row[{label["Below seed by tick " <> IntegerString[d] <> "?   ", 14],
      label[ToUpperCase[answer], 14, Switch[answer, "yes", teal, "no", amber, "unknown", muted]], Spacer[20],
      label[Switch[reason,
        "descent", "First descent at tick " <> IntegerString[k],
        "repetition", "Repeat at tick " <> IntegerString[k] <> "    /    period " <> IntegerString[w["Period"]],
        "bit_limit", "Bit limit exceeded at tick " <> IntegerString[k],
        "horizon", "Observation ended at tick " <> IntegerString[k]], 14]}],
    Row[{label["Jump to   ", 12, muted],
      If[d <= k, Button["Deadline " <> IntegerString[d], pos = d], Nothing],
      If[reason === "repetition", Button["Entry " <> IntegerString[w["EntryTick"]], pos = w["EntryTick"]], Nothing],
      Button[Switch[reason, "descent", "Descent ", "repetition", "Repeat ",
        "bit_limit", "Cutoff ", "horizon", "Horizon "] <> IntegerString[k], pos = k]}, Spacer[6]]
  }, Spacings -> .55]
];

playback[t_, initial_, report_:None] := With[
  {last = Length[t["States"]] - 1, deadline = If[report === None, None, report["Deadline"]]},
    DynamicModule[{pos = Min[initial, last], side = "Low"},
      card[Column[{
        Row[{Pane[label[t["Rule"], 16, teal], 478],
          Button["Save trace...", saveTrace[t], Method -> "Queued"]}],
        If[report === None, Nothing, analysisSummary[pos, report]],
        Row[{If[last > 0, Row[{
          Button["<", pos = Max[0, pos - 1], ImageSize -> 32],
          Slider[Dynamic[pos], {0, last, 1}, ImageSize -> 230],
          Button[">", pos = Min[last, pos + 1], ImageSize -> 32],
          Spacer[10], Button["Start", pos = 0], Button["End", pos = last]}],
          label["Seed only", 12, muted]], Spacer[20],
          SetterBar[Dynamic[side], {"Low" -> "Low bits", "High" -> "High bits"}]}],
        Dynamic[render[t, pos, side, deadline], TrackedSymbols :> {pos, side}]}, Spacings -> .9]]]];

OrbitView[t_, initial_:0] := If[valid[t] && natural[initial], playback[t, initial],
  bad["Supply a trace and a nonnegative initial tick."]];

OrbitAnalysisView[a_] := If[validAnalysis[a], playback[a["Trace"], a["Ticks"], a],
  bad["Supply a valid report from RunOrbitAnalysis."]];

(* Local controls only. These functions do not parse or execute a source file. *)
examples = {
  {"3729 A   /   six ones", 504, 6, BitAnd[2 #, BitXor[64 #, # + 7]] &},
  {"3729 B   /   one edit", 504, 1, 0 &},
  {"Shortcut Collatz", 27, 59, If[OddQ[#], Quotient[3 # + 1, 2], Quotient[#, 2]] &},
  {"15043   /   cycle", 1466, 8, If[OddQ[#], BitShiftRight[#, 7], 7 + BitXor[BitShiftRight[#, 5], 2 #]] &},
  {"5638   /   delayed descent", 1008, 86, If[OddQ[#],
      BitAnd[64 #, 4 BitShiftRight[#, 1]], BitOr[7, #, BitShiftRight[#, 6] + BitXor[#, 7]]] &},
  {"3533   /   growing block", 1225, 8, If[OddQ[#],
      BitOr[BitAnd[#, BitShiftRight[#, 7]], 16 BitXor[6, #]], BitXor[BitAnd[#, 5], 1]] &}
};

OrbitExplorer[] := DynamicModule[{choice = 1, seed = "504", ticks = 96},
  Column[{
    Grid[{{"Rule", PopupMenu[Dynamic[choice, (choice = #; seed = IntegerString[examples[[#, 2]]]) &],
        MapIndexed[First[#2] -> First[#1] &, examples]],
      "Seed", InputField[Dynamic[seed], String, FieldSize -> 11, ContinuousAction -> False],
      Button["Reset", seed = IntegerString[examples[[choice, 2]]]; ticks = 96]},
      {"Steps", SetterBar[Dynamic[ticks], {16, 32, 64, 96, 128}], SpanFromLeft, SpanFromLeft, SpanFromLeft}},
      Alignment -> Left, Spacings -> {1, .8}],
    Dynamic[If[decimal[seed],
      With[{example = examples[[choice]]},
        OrbitView[OrbitTrace[example[[1]], example[[4]], FromDigits[seed], ticks], example[[3]]]],
      label["Enter a nonnegative decimal integer and press Return.", 13, amber]],
      TrackedSymbols :> {choice, seed, ticks}]}, Spacings -> 1.1]];

(* Only the Run button invokes Python. Moving the tick slider reuses the result. *)
pythonRules = {"examples/3729-a.json" -> "3729 A", "examples/3729-b.json" -> "3729 B",
  "examples/shortcut.json" -> "Shortcut Collatz", "examples/15043.json" -> "15043",
  "examples/5638.json" -> "5638", "examples/3533.json" -> "3533"};
exampleSeeds = AssociationThread[Keys[pythonRules], examples[[All, 2]]];
SetAttributes[rulePicker, HoldAll];
rulePicker[file_, seed_] := Row[{
  SetterBar[Dynamic[file, (file = #; seed = IntegerString[exampleSeeds[#]]) &], pythonRules],
  Spacer[12], Button["Choose rule...", Module[{p = SystemDialogInput["FileOpen"]},
    If[StringQ[p], file = p]], Method -> "Queued"]}];

Options[OrbitRunner] = Options[RunOrbitTrace];
OrbitRunner[OptionsPattern[]] := With[{python = OptionValue["PythonExecutable"],
    maxSteps = OptionValue["MaxSteps"], maxBits = OptionValue["MaxBits"]},
  DynamicModule[{file = "examples/3729-a.json", seed = "504", ticks = "96", output = None},
    Column[{
      rulePicker[file, seed],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}],
      Row[{"Seed  ", InputField[Dynamic[seed], String, FieldSize -> 15],
        Spacer[16], "Steps  ", InputField[Dynamic[ticks], String, FieldSize -> 7], Spacer[16],
        Button["Run Python", output = If[decimal[seed] && decimal[ticks],
          RunOrbitTrace[file, FromDigits[seed], FromDigits[ticks], "PythonExecutable" -> python,
            "MaxSteps" -> maxSteps, "MaxBits" -> maxBits],
          bad["Enter whole nonnegative numbers without leading zeros."]], Method -> "Queued"]}],
      Dynamic[Which[output === None, label["Select a rule and run it to see the trace.", 12, muted],
        FailureQ[output], output,
        True, Column[{label["Last run    /    seed " <> IntegerString[First[output["States"]]] <>
            "    /    " <> IntegerString[Length[output["States"]] - 1] <> " steps", 12, muted],
          OrbitView[output]}]], TrackedSymbols :> {output}]
    }, Spacings -> 1.1]]];

Options[OrbitAnalyzer] = Options[RunOrbitTrace];
OrbitAnalyzer[OptionsPattern[]] := With[{python = OptionValue["PythonExecutable"],
    maxSteps = OptionValue["MaxSteps"], maxBits = OptionValue["MaxBits"]},
  If[!natural[maxSteps] || !natural[maxBits] || maxBits == 0,
    Return[bad["MaxSteps must be a nonnegative integer and MaxBits a positive integer."]]];
  DynamicModule[{file = "examples/5638.json", seed = "1008", deadline = "64", horizon = "96",
      bits = IntegerString[maxBits], output = None},
    Column[{
      rulePicker[file, seed],
      Dynamic[mono[file, 12, muted], TrackedSymbols :> {file}],
      Grid[{Append[label[#, 12, muted] & /@ {"Seed", "Deadline", "Horizon", "Bit limit"}, ""],
        {InputField[Dynamic[seed], String, FieldSize -> 11], InputField[Dynamic[deadline], String, FieldSize -> 5],
        InputField[Dynamic[horizon], String, FieldSize -> 5], InputField[Dynamic[bits], String, FieldSize -> 6],
        Button["Analyze", output = Which[
          !AllTrue[{seed, deadline, horizon, bits}, decimal], bad["Enter whole numbers without signs or leading zeros."],
          FromDigits[bits] > maxBits, bad["Choose a bit limit at most " <> IntegerString[maxBits] <> "."],
          True, RunOrbitAnalysis[file, FromDigits[seed], FromDigits[deadline], "Horizon" -> FromDigits[horizon],
            "PythonExecutable" -> python, "MaxSteps" -> maxSteps, "MaxBits" -> FromDigits[bits]]],
          Method -> "Queued"]}}, Alignment -> Left, Spacings -> {1, .25}],
      Dynamic[Which[output === None, label["Click Analyze to test the deadline and inspect the stopping tick.", 12, muted],
        FailureQ[output], output, True, OrbitAnalysisView[output]], TrackedSymbols :> {output}]
    }, Spacings -> 1.1]]];

End[];
EndPackage[];
