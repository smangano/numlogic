(* Public calibration data and read-only inspection of M11 records. *)
BeginPackage["OrbitEvolutionLab`"];
RediscoveryExample::usage = "RediscoveryExample[] explores four published examples and their deliberately altered claims.";
ReadProofReview::usage = "ReadProofReview[] checks the bundled review snapshot. ReadProofReview[path] reads a local JSON file and returns an Association or Failure.";
ProofReview::usage = "ProofReview[] compares M11 verdicts and lets you step through recorded counterexamples. ProofReview[path] uses a local review snapshot.";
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

route[321 | 25902] = "Check that the longest zero run shrinks above a floor. Check the return condition separately for every word at or below that floor.";
route[17169] = "Derive a table of inequalities from the proposed weights. Check that the score bounds word length and cannot grow indefinitely.";
route[17262] = "Compare the masks and check the two-tick return condition together. Every word must pass at least one of these tests.";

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
    body[s[[4]]], label[Which[i == 1, "Implemented for calibration. Inspect the saved evidence in section 2.", i <= 3, "Planned", True, "Conditional on review and earlier results"]]},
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

(* Read the referee's public summary. No candidate or proof text is evaluated. *)
reviewFile = FileNameJoin[{DirectoryName[ExpandFileName[$InputFileName]], "..", "examples", "review.json"}];
reviewError[reason_] := Failure["ProofReview", <|"MessageTemplate" -> reason|>];
keysQ[a_, names_] := AssociationQ[a] && Sort[Keys[a]] === Sort[names];
textQ[s_] := StringQ[s] && 0 < StringLength[StringTrim[s]] && StringLength[s] <= 4096;
decimalQ[s_] := StringQ[s] && StringLength[s] <= 1024 &&
  StringMatchQ[s,RegularExpression["0|[1-9][0-9]*"]];
obligationQ[o_] := keysQ[o,{"name","status","detail"}] && textQ[o["name"]] &&
  MemberQ[{"passed","failed","pending"},o["status"]] && textQ[o["detail"]];

(* The third zero must emit zero starting from every state. *)
scannerQ[s_] := decimalQ[s] && FromDigits[s] < 6^6 && Module[{zero,next},
  zero[q_] := Mod[Quotient[FromDigits[s],6^(2 q)],6];
  next[q_] := Quotient[zero[q],2];
  AllTrue[{0,1,2},EvenQ[zero[next[next[#]]]] &]];
(* Read the shortest word low bit first, flush with two zeros, then drop the
   first emission. Zero itself has no input bits. *)
scannerTick[code_, x_] := Module[{state = 0, digit, output = 0},
  Do[
    digit = Mod[Quotient[code, 6^(2 state + BitGet[x,i])],6];
    state = Quotient[digit,2];
    output += Mod[digit,2] 2^i,
    {i,0,If[x == 0,0,IntegerLength[x,2]] + 1}];
  Quotient[output,2]];
traceQ[code_, xs_] := ListQ[xs] && 2 <= Length[xs] <= 256 && AllTrue[xs,decimalQ] &&
  With[{values = FromDigits /@ xs}, (scannerTick[code,#]& /@ Most[values]) === Rest[values]];

verdictQ[c_] := With[{statuses = Lookup[c["obligations"],"status"], k = c["checker"]},
  If[c["verdict"] =!= "refuted" && c["trace"] =!= {},Return[False]];
  Switch[c["verdict"],
    "verified", MemberQ[{"finite","lean"},k] && AllTrue[statuses,# === "passed" &],
    "refuted", k === "witness" && MemberQ[statuses,"failed"] &&
      traceQ[FromDigits[c["machine"]],c["trace"]],
    "invalid", k === "none" && MemberQ[statuses,"failed"],
    "unsupported", k === "none" && MemberQ[statuses,"pending"],
    "conditional", k === "finite" && MemberQ[statuses,"pending"],
    _, False]];
caseQ[c_] := keysQ[c,{"id","machine","method","verdict","checker","production_ms",
    "checking_ms","obligations","trace","detail"}] &&
  textQ[c["id"]] && StringMatchQ[c["id"],RegularExpression["[A-Za-z0-9][A-Za-z0-9_.-]{0,95}"]] &&
  scannerQ[c["machine"]] && textQ[c["detail"]] &&
  MemberQ[{"counter","binary","weighted","projection"},c["method"]] &&
  AllTrue[{c["production_ms"],c["checking_ms"]}, IntegerQ[#] && 0 <= # < 2^53 &] &&
  ListQ[c["obligations"]] && 1 <= Length[c["obligations"]] <= 256 && AllTrue[c["obligations"],obligationQ] &&
  verdictQ[c];

parseReview[json_String] := Module[{rules, data, cases, index},
  (* RawJSON alone silently keeps the last occurrence of a duplicate key. *)
  rules = Quiet[Check[ImportString[json,"JSON"],$Failed]];
  If[rules === $Failed || !FreeQ[rules, r:{__Rule} /; !DuplicateFreeQ[First /@ r]],
    Return[reviewError["Malformed JSON or duplicate object key."]]];
  data = Quiet[Check[ImportString[json,"RawJSON"],$Failed]];
  If[!keysQ[data,{"format","cases"}] || data["format"] =!= "oel.review.v1",
    Return[reviewError["Expected an oel.review.v1 snapshot."]]];
  cases = data["cases"];
  If[!ListQ[cases] || !Between[Length[cases],{1,256}],
    Return[reviewError["Expected a list of 1 to 256 cases."]]];
  index = FirstPosition[caseQ /@ cases,Except[True],None,{1},Heads -> False];
  If[index =!= None, Return[reviewError["Invalid fields, verdict or counterexample in case " <>
    ToString[First[index]] <> "."]]];
  If[DuplicateFreeQ[Lookup[cases,"id"]], data, reviewError["Case IDs must be unique."]]];

ReadProofReview[path_:Automatic] := Module[{file = Replace[path,Automatic -> reviewFile], text},
  If[!StringQ[file] || !TrueQ[Quiet[Check[FileType[file] === File && FileByteCount[file] <= 2^21, False]]],
    Return[reviewError["Choose a local review JSON file of at most 2 MiB."]]];
  text = Quiet[Check[ReadString[File[file]],$Failed]];
  If[StringQ[text],parseReview[text],reviewError["Could not read the local snapshot."]]];

tone["verified"|"passed"] = accent;
tone["refuted"|"failed"|"invalid"] = orange;
tone[_] = muted;
checker = <|"lean" -> "Lean", "finite" -> "Exact finite", "witness" -> "Witness", "none" -> "None"|>;
verdictRow[c_] := {Style[c["id"],12,ink], Style[c["verdict"],12,Bold,tone[c["verdict"]]],
  label[checker[c["checker"]]], label[Row[{Count[c["obligations"], o_ /; o["status"] === "passed"],
    " / ",Length[c["obligations"]]}]], label[c["production_ms"]],label[c["checking_ms"]]};

traceFrame[trace_] := DynamicModule[{t = 0},
  Column[{
    Row[{Style["Counterexample",13,Bold,orange],
      Button["Previous",t = Max[0,t-1]], Button["Next",t = Min[Length[trace]-1,t+1]],
      Dynamic[label[Row[{"Tick ",t," of ",Length[trace]-1}]],TrackedSymbols :> {t}]},Spacer[10]],
    Dynamic[With[{n = FromDigits[trace[[t+1]]]},
      If[n == 0, label["0    Empty input word"],
        If[IntegerLength[n,2] <= 24,
          Row[{Style[n,15,Bold,ink],bitStrip[n,IntegerLength[n,2]]},Spacer[12]],
          Pane[Style[trace[[t+1]],13,ink],608]]]],TrackedSymbols :> {t}]
  }, Spacings -> .65]];

(* A non-passing verdict repeats its last obligation in the case summary.
   Keep that text in the evidence table and show the changed premise above. *)
caseSummary[c_] := StringTrim[StringReplace[c["detail"],
  Last[c["obligations"]]["detail"] ~~ EndOfString -> ""]];
caseFrame[rows_,i_] := Module[{c = rows[[i]],accepted,summary},
  accepted = Select[rows,#["method"] === c["method"] && #["verdict"] === "verified" &];
  summary = caseSummary[c];
  Column[{
    Grid[Prepend[verdictRow /@ rows, label /@ {"Case","Verdict","Checker","Passed","Build ms","Check ms"}],
      Alignment -> {{Left,Left,Left,Right,Right,Right},Center}, Spacings -> {1.2,.65},
      Background -> {None,{1 -> pale,(i+1) -> RGBColor["#FCEBD9"]}}],
    Row[{Style[Capitalize[c["method"]]<>" procedure",13,Bold,ink],label[c["id"]]},Spacer[12]],
    If[summary === "",Nothing,body[summary]],
    If[c["verdict"] === "refuted" && Length[accepted] === 1,
      Pane[Style[Row[{First[accepted]["id"],"    ",caseSummary[First[accepted]]}],12,accent],608],Nothing],
    Grid[Prepend[({Pane[Style[#["name"],12,Bold,ink],145],
          Style[#["status"],12,Bold,tone[#["status"]]],Pane[Style[#["detail"],12,ink],352]} & /@
          c["obligations"]),label /@ {"Obligation","Status","Evidence"}],
        Alignment -> {Left,Top}, Spacings -> {1.2,.65}, Background -> {None,{1 -> pale}}],
    If[c["trace"] === {},Nothing,traceFrame[c["trace"]]]
  }, Spacings -> 1]];

caseBrowser[rows_] := DynamicModule[{i = First[FirstPosition[Lookup[rows,"verdict"],"refuted",{1}]]},
  Column[{Row[{label["Inspect case"],PopupMenu[Dynamic[i],Thread[Range[Length[rows]] -> Lookup[rows,"id"]]]},Spacer[10]],
    Dynamic[caseFrame[rows,i], TrackedSymbols :> {i}]},Spacings -> .75]];
reviewView[f_Failure] := Column[{Style["Cannot display proof review",13,Bold,orange],body[f["MessageTemplate"]]}];
reviewView[data_Association] := With[{groups = GroupBy[data["cases"],#["machine"]&]},
  DynamicModule[{machine = First[Keys[groups]]},
    Column[{Row[{label["Machine"],PopupMenu[Dynamic[machine], Keys[groups]],
        label[Row[{Length[data["cases"]]," saved cases across ",Length[groups]," machines"}]]},Spacer[10]],
      Dynamic[caseBrowser[groups[machine]], TrackedSymbols :> {machine}]},Spacings -> .65]]];
ProofReview[path_:Automatic] := DynamicModule[{reload = 0},
  frame[{Row[{title["M11   Saved evidence"],Button["Reload snapshot",reload++,Method -> "Queued"]},Spacer[16]],
    Dynamic[reload;reviewView[ReadProofReview[path]], TrackedSymbols :> {reload}]}]];
End[];
EndPackage[];
