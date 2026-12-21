(* Public calibration data for the planning notebook. No experiment is run. *)
BeginPackage["OrbitEvolutionLab`"];
RediscoveryExample::usage = "RediscoveryExample[] explores four published examples and their deliberately altered claims.";
EvolutionRoadmap::usage = "EvolutionRoadmap[] browses planned milestones and their acceptance checks.";
PilotBudget::usage = "PilotBudget[] estimates local CPU allowances for the proposed rediscovery trial.";
Begin["`Private`"];

ink = RGBColor["#19364B"];
accent = RGBColor["#006F6D"];
muted = RGBColor["#4C6475"];
pale = RGBColor["#E9F4F3"];
orange = RGBColor["#994616"];
title[s_] := Style[s, 15, Bold, ink];
label[s_] := Style[s, 12, muted];
body[s_] := Pane[Style[s, 13, ink], 608];
frame[contents_] := Framed[Column[contents, Alignment -> Left, Spacings -> 1],
  Background -> White, FrameStyle -> RGBColor["#D4E2E6"], FrameMargins -> 16];

(* Values from the four linked notes. These measurements are part of the answer key. *)
examples = <|
  321 -> {{16,24,44,86,171,254,171}, {4,3,2,1,1,1,1}, "Longest zero run",
    "The seed has a run of four zeros. Is it already on a two-cycle by tick 3?",
    "At tick 3 we have 86. Two ticks later we have 254. The two-cycle starts at tick 4, when 171 first appears. A single zero can persist."},
  25902 -> {{16,56,124,254,511,1023,1023}, {4,3,2,1,0,0,0}, "Longest zero run",
    "Is the first word with no zeros necessarily fixed?",
    "At tick 4, 511 consists of nine ones. The next tick adds a tenth one. Only then is the word fixed. The proof needs the final length adjustment."},
  17169 -> {{200,492,990,891,2028,1758,507,108}, {22,30,40,40,40,40,40,20}, "Window score",
    "Can we compare scores two ticks apart from the very start?",
    "Tick 0 costs 22 and tick 2 costs 40. The comparison fails. From tick 2 onward the known proof compares even ticks with even ticks and odd ticks with odd ticks."},
  17262 -> {{5,13,5,13,5}, {2,2,2,2,2}, "Zero position cost",
    "Does the cost have to fall whenever it is positive?",
    "5 and 13 alternate. Each has one zero at position 1, costing 2. Both are already periodic. The proof requires a decrease only outside the terminal set."}
|>;

(* Right-aligned bit columns show leading growth without inventing padding zeros. *)
bitStrip[n_, width_] := With[{bits = IntegerDigits[n, 2]},
  Graphics[MapIndexed[Function[{bit, index},
    With[{x = width - Length[bits] + First[index] - 1},
      {If[bit == 1, accent, RGBColor["#E1EBF1"]], Rectangle[{x,0},{x+.91,1}],
       Text[Style[ToString[bit], 12, Bold, If[bit == 1, White, ink]], {x+.455,.5}]}]],
    bits], PlotRange -> {{0,width},{0,1}}, ImagePadding -> 0, ImageSize -> {20 width,20}]];

exampleFrame[code_, t_, reveal_] := Module[{item = examples[code], states, scores, width, rows},
  states = item[[1]]; scores = item[[2]]; width = Max[IntegerLength[states, 2]];
  rows = MapIndexed[Function[{n, index}, With[{i = First[index]},
    {Style[i-1, 13, Bold, If[i == t+1, orange, muted]], Style[n, 13, ink],
     bitStrip[n, width], If[reveal, Style[scores[[i]], 13, Bold, accent], label["?"]]}]], states];
  Column[{
    body[item[[4]]],
    Grid[Prepend[rows, label /@ {"Tick", "Value", "Binary word", If[reveal, item[[3]], "Measure"]}],
      Alignment -> {{Center, Right, Center, Center}, Center}, ItemSize -> {{4,7,20,14},1.55},
      Spacings -> {1.2,.27}, Background -> {None,{1 -> pale, (t+2) -> RGBColor["#FCEBD9"]}}],
    If[reveal, Column[{Style["Why the altered claim fails", 13, Bold, orange], body[item[[5]]]}],
      label["Reveal the measurement and compare it with the highlighted row."]]
  }, Spacings -> .8]
];

RediscoveryExample[] := DynamicModule[{code = 321, t = 4, reveal = False},
  frame[{
    title["Four public examples"],
    SetterBar[Dynamic[code, (code = #; t = 0; reveal = False) &], Thread[Keys[examples] -> (IntegerString /@ Keys[examples])]],
    Row[{Button["Previous", t = Max[0,t-1]],
      Button["Next", t = Min[Length[examples[code][[1]]]-1,t+1]],
      Dynamic[Style[Row[{"Tick ", t}], 13, Bold, ink], TrackedSymbols :> {t}],
      Checkbox[Dynamic[reveal]], label["Reveal reference"]}, Spacer[10]],
    Dynamic[exampleFrame[code,t,reveal], TrackedSymbols :> {code,t,reveal}]
  }]
];

stages = {
  {"M11","Referee","Check known arguments before asking a search to find them.",
    "Accept four intact proofs and reject each flawed version. Stop on a failed control."},
  {"M12","Candidate programs","Generate, mutate and compose programs over words and exact integers.",
    "Reconstruct the references with generic operations. Check deterministic replay and isolation."},
  {"M13","Rediscovery","Compare five local methods on the same four tasks. Report AI proposals separately.",
    "Publish all attempts, including misses, costs and independent checks of every accepted result."},
  {"M14","Delayed reuse","Protect unused helpers before revealing the next tasks. Test a mixed curriculum.",
    "Compare nominations, random recall, immediate rewards and ordinary search. Replay both partners separately and together."},
  {"M15","Language growth","Introduce one new capability and keep the original language available.",
    "Cross the old and new languages with and without inherited helpers. Identify which change helped."},
  {"M16","Fresh families","Test on groups unseen by breeders and reviewers.",
    "Audit related machines and compare against direct methods under the full cost allowance."},
  {"M17","Evolving fitness","Use errors to propose new measurements, scoring programs and challenges.",
    "Check what improves independently verified outcomes when each change is tested separately."},
  {"M18","Long runs","Scale a reviewed method to a bounded campaign with durable checkpoints.",
    "Demonstrate recovery, cost controls and independent replay before scaling."}
};

stageFrame[i_] := With[{s = stages[[i]]},
  Column[{title[s[[1]] <> "   " <> s[[2]]], body[s[[3]]], Style["Acceptance", 12, Bold, accent],
    body[s[[4]]], label[Which[i == 1, "Next implementation", i <= 3, "Planned", True, "Conditional on review and earlier results"]]},
    Spacings -> .7]];
EvolutionRoadmap[] := DynamicModule[{i = 1}, frame[{
  SetterBar[Dynamic[i], Thread[Range[Length[stages]] -> stages[[All,1]]]],
  Dynamic[stageFrame[i], TrackedSymbols :> {i}]}]];

budget[seeds_, seconds_] := With[{slots = 5 * 4 * 4 * seeds}, {slots, slots * seconds}];
budgetFrame[seeds_, seconds_] := With[{b = budget[seeds,seconds]},
  Column[{Row[{Style[b[[1]], 22, Bold, accent], label[" task slots    "],
    Style[b[[2]], 22, Bold, accent], label[" CPU seconds    "],
    Style[NumberForm[N[b[[2]]/3600], {5,2}], 22, Bold, accent], label[" CPU hours"]}],
    body["Five local methods, four task orders and four targets. This allowance excludes setup, independent audits, overruns and any separate AI comparison. It does not predict elapsed time."]}, Spacings -> 1]];
PilotBudget[] := DynamicModule[{seeds = 3, seconds = 30}, frame[{
  title["Local search allowance"],
  Grid[{{label["Seeds per order"], SetterBar[Dynamic[seeds], {1,2,3,5,10}]},
    {label["CPU seconds per slot"], SetterBar[Dynamic[seconds], {5,15,30,60,120}]}}, Alignment -> Left],
  Dynamic[budgetFrame[seeds,seconds], TrackedSymbols :> {seeds,seconds}]}]];
End[];
EndPackage[];
