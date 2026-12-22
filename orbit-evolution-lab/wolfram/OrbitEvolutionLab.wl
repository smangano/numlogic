(* Public calibration data for the planning notebook. No experiment is run. *)
BeginPackage["OrbitEvolutionLab`"];
RediscoveryExample::usage = "RediscoveryExample[] explores four published examples and their deliberately altered claims.";
EvolutionRoadmap::usage = "EvolutionRoadmap[] browses planned milestones and their acceptance checks.";
PilotBudget::usage = "PilotBudget[] explores the twelve schedules and separate CPU allowances for primary and transfer tasks.";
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
  17262 -> {{5,13,5,13,5}, {2,2,2,2,2}, "Zero mask",
    "If the zero mask does not decrease, must the word be fixed?",
    "5 and 13 alternate. Flip each bit in the shortest binary word. Both masks have value 2. A return after two ticks works here. Demanding a return after one tick fails."}
|>;

route[321 | 25902] = "The shared proof procedure must discover an induction over the scanner's counters. This remains open.";
route[17169] = "The existing weighted proof generator builds a table of inequalities. The pilot must reproduce it from the proposed weights alone.";
route[17262] = "A general checker must combine the mask comparison and the two-tick return test. The published checks cover these separately.";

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
    If[reveal, Column[{Style["Why the altered claim fails", 13, Bold, orange], body[item[[5]]],
        Style["What would prove the general claim?", 13, Bold, accent], body[route[code]]}],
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
  {"M11","Generate and check proofs","Start with a candidate and withhold the proof. Generate evidence and check it independently.",
    "Reproduce all four arguments, try each procedure on another scanner and reject broken controls. Pause on a missing procedure."},
  {"M12","Candidate programs","Measure program sizes, counts and verification costs. Can the search reach the checker in time?",
    "Require both successes and misses on supported calibration cases. Freeze the language and one proposed extension before M13."},
  {"M13","Rediscovery","Compare five methods across three families. Score reuse on the other zero-run machine separately.",
    "Audit 180 primary and 60 transfer slots. Report costs and replay each accepted result."},
  {"M14","Delayed reuse","Protect up to 12 helpers before revealing later tasks. Record every release.",
    "Compare nominations, random recall, immediate rewards and ordinary search. Replay both partners separately and together."},
  {"M15","Language growth","Activate only the extension frozen at M12. Keep the original language available.",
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

(* Each family order is paired across the two zero-run representatives. *)
zeroRuns = {321, 25902};
orders = Permutations[{"Z",17169,17262}];
schedule[i_, rep_] := Append[orders[[i]] /. "Z" -> rep, First[DeleteCases[zeroRuns,rep]]];
scheduleFrame[i_, rep_] := With[{row = schedule[i,rep]},
  Column[{
    Grid[{label /@ {"First","Second","Third","Transfer only"},
      MapIndexed[Style[IntegerString[#1], 15, Bold, If[First[#2] == 4, orange, ink]] &, row]},
      ItemSize -> {10,1.8}, Spacings -> {.3,.3},
      Background -> {{pale,pale,pale,RGBColor["#FCEBD9"]},None}],
    body["Search seed " <> ToString[10+i] <> ". Count one point per family in the first three tasks. The fourth tests reuse within the zero-run family."]
  }, Spacings -> .6]];

budget[passes_, seconds_] := With[{transfer = 5 Length[orders] Length[zeroRuns] passes},
  {3 transfer, transfer, 4 transfer, 4 transfer seconds}];
budgetFrame[passes_, seconds_] := With[{b = budget[passes,seconds]},
  Column[{Row[{Style[b[[1]], 20, Bold, accent],label[" primary    "],
    Style[b[[2]], 20, Bold, orange],label[" transfer    "],
    Style[b[[3]], 20, Bold, ink],label[" total slots"]}],
    Row[{Style[b[[4]], 18, Bold, ink],label[" CPU seconds    "],
      Style[NumberForm[N[b[[4]]/3600],{6,2}],18,Bold,ink],label[" CPU hours"]}],
    body["One pass runs five local methods on all twelve schedules. Each slot includes proof generation and checking. Setup, separate audits, overruns and AI reviews are extra."]}, Spacings -> .65]];
PilotBudget[] := DynamicModule[{i = 1, rep = 321, passes = 1, seconds = 30}, frame[{
  title["Explore one schedule"],
  Grid[{{label["Family order"], SetterBar[Dynamic[i], Thread[Range[6] -> {"A","B","C","D","E","F"}]]},
    {label["Zero-run representative"], SetterBar[Dynamic[rep], Thread[zeroRuns -> (IntegerString /@ zeroRuns)]]}}, Alignment -> Left],
  Dynamic[scheduleFrame[i,rep], TrackedSymbols :> {i,rep}],
  title["Budget for all schedules"],
  Grid[{{label["Complete passes"], SetterBar[Dynamic[passes], {1,2,3,5,10}]},
    {label["CPU seconds per slot"], SetterBar[Dynamic[seconds], {5,15,30,60,120}]}}, Alignment -> Left],
  Dynamic[budgetFrame[passes,seconds], TrackedSymbols :> {passes,seconds}]}]];
End[];
EndPackage[];
