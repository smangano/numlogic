(* Public examples and read-only inspection of M11 through M14 records. *)
BeginPackage["OrbitEvolutionLab`"];
RediscoveryExample::usage = "RediscoveryExample[] explores four published examples and their deliberately altered claims.";
ReadProofReview::usage = "ReadProofReview[] checks the bundled review snapshot. ReadProofReview[path] reads a local JSON file and returns an Association or Failure.";
ProofReview::usage = "ProofReview[] compares M11 verdicts and lets you step through recorded counterexamples. ProofReview[path] uses a local review snapshot.";
ReadCalibration::usage = "ReadCalibration[] validates the saved M12 calibration. ReadCalibration[path] reads a local JSON file and returns an Association or Failure.";
ProgramTrace::usage = "ProgramTrace[] compares the typed trees and per-bit registers before and after an edit. ProgramTrace[path] opens a saved M12 calibration.";
CalibrationReview::usage = "CalibrationReview[] compares expression counts with development throughput. CalibrationReview[path] opens a saved M12 calibration.";
ReadDiscovery::usage = "ReadDiscovery[] validates the bundled M13 discovery snapshot. ReadDiscovery[path] reads a local JSON file and returns an Association or Failure.";
DiscoveryReview::usage = "DiscoveryReview[] explores M13 by group, outcome, scanner and method. DiscoveryReview[path] opens a local snapshot.";
ReadRediscovery::usage = "ReadRediscovery[] loads the M14 summary and checks its links to the generated readers. ReadRediscovery[path] opens a local summary.";
RediscoveryReview::usage = "RediscoveryReview[] inspects M14 proof searches and illustrates each reader on a chosen seed. RediscoveryReview[path] opens a local summary.";
EvolutionRoadmap::usage = "EvolutionRoadmap[] browses planned milestones and their acceptance checks.";
PilotBudget::usage = "PilotBudget[] revisits the twelve schedules and CPU budget of the superseded M13 design.";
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
  {"M13","Discovery first","Give five methods 20 CPU seconds each on each of 19 unresolved machines. Can any method establish eventual repetition for every input?",
    "Report all 95 slots. Stop for review on a candidate proof. If all miss, stop this configuration. Leave the separate inheritance comparison on hold."},
  {"M14","Recover four known proofs","Can the same deterministic procedure generate checked proofs from four scanner tables alone?",
    "Verify each generated claim. Explain any missing capability. Keep delayed reuse and the value of evolution separate from this check."},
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
    body[s[[4]]], label[Which[i == 1, "Implemented for calibration. Inspect the saved evidence in section 2.",
      i == 2, "See sections 3 and 4 for the program trace and calibration decision.",
      i == 3, "Inspect the discovery pass in section 5.",
      i == 4, "Inspect the four controls in section 8.", True, "Conditional on review and earlier results"]]},
    Spacings -> .7]];
EvolutionRoadmap[] := DynamicModule[{i = 1}, frame[{
  SetterBar[Dynamic[i], Thread[Range[Length[stages]] -> stages[[All,1]]]],
  Dynamic[stageFrame[i], TrackedSymbols :> {i}]}]];

(* Historical M13 calculator. The original family labels overlap on 25902. *)
zeroRuns = {321, 25902};
orders = Permutations[{"Z",17169,17262}];
schedule[i_, rep_] := Append[orders[[i]] /. "Z" -> rep, First[DeleteCases[zeroRuns,rep]]];
scheduleFrame[i_, rep_] := With[{row = schedule[i,rep]},
  Column[{
    Grid[{label /@ {"First","Second","Third","Transfer only"},
      MapIndexed[Style[IntegerString[#1], 15, Bold, If[First[#2] == 4, orange, ink]] &, row]},
      ItemSize -> {10,1.8}, Spacings -> {.3,.3},
      Background -> {{pale,pale,pale,RGBColor["#FCEBD9"]},None}],
    body["Search seed " <> ToString[10+i] <> ". The old plan scored the first three tasks together and reserved the fourth for reuse within the zero-run family."]
  }, Spacings -> .6]];

budget[passes_, seconds_] := With[{transfer = 5 Length[orders] Length[zeroRuns] passes},
  {3 transfer, transfer, 4 transfer, 4 transfer seconds}];
budgetFrame[passes_, seconds_] := With[{b = budget[passes,seconds]},
  Column[{Row[{Style[b[[1]], 20, Bold, accent],label[" primary    "],
    Style[b[[2]], 20, Bold, orange],label[" transfer    "],
    Style[b[[3]], 20, Bold, ink],label[" total slots"]}],
    Row[{Style[b[[4]], 18, Bold, ink],label[" CPU seconds    "],
      Style[NumberForm[N[b[[4]]/3600],{6,2}],18,Bold,ink],label[" CPU hours"]}],
    body["One pass would run five methods on all twelve schedules. Each slot covers proof generation and checking. The estimate excludes setup, separate audits, overruns and AI reviews."]}, Spacings -> .65]];
PilotBudget[] := DynamicModule[{i = 1, rep = 321, passes = 1, seconds = 30}, frame[{
  title["Historical planner   •   Superseded M13 design"],
  body["25902 admits both a zero-run proof and a zero-mask proof. The old families overlap. The revised plan keeps all four examples as regression checks."],
  Grid[{{label["Original order"], SetterBar[Dynamic[i], Thread[Range[6] -> {"A","B","C","D","E","F"}]]},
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

readJSON[json_String] := Module[{rules, data},
  (* RawJSON alone silently keeps the last occurrence of a duplicate key. *)
  rules = Quiet[Check[ImportString[json,"JSON"],$Failed]];
  If[rules === $Failed || !FreeQ[rules, r:{__Rule} /; !DuplicateFreeQ[First /@ r]],
    Return[$Failed]];
  data = Quiet[Check[ImportString[json,"RawJSON"],$Failed]];
  data];
parseReview[json_String] := Module[{data = readJSON[json], cases, index},
  If[data === $Failed, Return[reviewError["Malformed JSON or duplicate object key."]]];
  If[!keysQ[data,{"format","cases"}] || data["format"] =!= "oel.review.v1",
    Return[reviewError["Expected an oel.review.v1 snapshot."]]];
  cases = data["cases"];
  If[!ListQ[cases] || !Between[Length[cases],{1,256}],
    Return[reviewError["Expected a list of 1 to 256 cases."]]];
  index = FirstPosition[caseQ /@ cases,Except[True],None,{1},Heads -> False];
  If[index =!= None, Return[reviewError["Invalid fields, verdict or counterexample in case " <>
    ToString[First[index]] <> "."]]];
  If[DuplicateFreeQ[Lookup[cases,"id"]], data, reviewError["Case IDs must be unique."]]];

readSnapshot[file_, parse_, error_] := Module[{text},
  If[!StringQ[file] || !TrueQ[Quiet[Check[FileType[file] === File && FileByteCount[file] <= 2^21, False]]],
    Return[error["Choose a local JSON file of at most 2 MiB."]]];
  text = Quiet[Check[ReadString[File[file]],$Failed]];
  If[StringQ[text],parse[text],error["Could not read the local snapshot."]]];
ReadProofReview[path_:Automatic] := readSnapshot[Replace[path, Automatic -> reviewFile], parseReview, reviewError];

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

(* M12. Keep the public demonstration narrow enough to check independently.
   Parse a tree only as JSON. Never evaluate a node supplied in the file. *)
calibrationFile = FileNameJoin[{DirectoryName[ExpandFileName[$InputFileName]], "..", "examples", "calibration.json"}];
calibrationError[reason_] := Failure["Calibration", <|"MessageTemplate" -> reason|>];
methodNames = {"Fixed","Random","Directed","Reset","Inherit"};
smallQ[n_] := IntegerQ[n] && 0 <= n < 2^53;
positiveQ[n_] := smallQ[n] && n > 0;
demoBits[demo_] := With[{n = FromDigits[demo["seed"]]}, If[n == 0, {}, Reverse[IntegerDigits[n,2]]]];
runTrace[bits_, target_] := FoldList[Function[{state,bit},
  With[{run = If[bit === target, First[state]+1, 0]}, {run,Max[run, Last[state]]}]], {0,0},bits];
demoTree[mark_] := {"main",{"split",{"fold",{"pair",{"n",0},{"n",0}},
  {"if",{"eqb",{"bit"},{"b",mark}},{"add",{"u"},{"n",1}},{"n",0}},
  {"max",{"v"},{"new"}},{"v"}},{"n",1},{"n",2},{"n",1}}};
treeCost[{"n",n_}] := 1 + If[n == 0,0,IntegerLength[n,2]];
treeCost[{"b",_}] = 2;
treeCost[{"push",i_,tail_}] := treeCost[{"n",i}] + treeCost[tail];
treeCost[tree_List] := 1 + Total[treeCost /@ Rest[tree]];
demoQ[program_, bits_, target_] := keysQ[program,{"tree","type","cost","verdict","trace"}] &&
  textQ[program["tree"]] && readJSON[program["tree"]] === demoTree[target] &&
  program["type"] === "claim" && program["cost"] === treeCost[demoTree[target]] &&
  program["verdict"] === If[target == 1,"refuted","verified"] &&
  program["trace"] === runTrace[bits,target];
referenceQ[r_] := keysQ[r,{"machine","cost","count","type"}] && scannerQ[r["machine"]] &&
  positiveQ[r["cost"]] && r["cost"] <= 384 && decimalQ[r["count"]] && r["count"] =!= "0" && r["type"] === "claim";
methodQ[r_] := keysQ[r,{"name","tried","checked","solved","slots","cpu_ms"}] &&
  MemberQ[methodNames,r["name"]] && positiveQ[r["slots"]] &&
  AllTrue[Lookup[r,{"tried","checked","solved","cpu_ms"}],smallQ] &&
  r["tried"] >= r["checked"] >= r["solved"] && r["slots"] >= r["solved"];
parseCalibration[json_String] := Module[{data = readJSON[json],demo,refs,methods,bits,totals,evolution},
  If[data === $Failed,Return[calibrationError["Malformed JSON or duplicate object key."]]];
  If[!keysQ[data,{"format","decision","reason","demo","references","methods"}] ||
      data["format"] =!= "oel.calibration.v1" || !MemberQ[{"go","pause"},data["decision"]] || !textQ[data["reason"]],
    Return[calibrationError["Expected an oel.calibration.v1 snapshot with a decision."]]];
  {demo,refs,methods} = Lookup[data,{"demo","references","methods"}];
  If[!keysQ[demo,{"machine","seed","edit","before","after"}] || demo["machine"] =!= "321" ||
      !textQ[demo["edit"]] || !decimalQ[demo["seed"]] || FromDigits[demo["seed"]] >= 2^16,
    Return[calibrationError["Expected the 321 demonstration and a seed of at most 16 bits."]]];
  bits = demoBits[demo];
  If[!demoQ[demo["before"],bits,1] || !demoQ[demo["after"],bits,0],
    Return[calibrationError["A program tree, cost, verdict or register trace disagrees with the demonstration."]]];
  If[!ListQ[refs] || Length[refs] != 4 || !AllTrue[refs,referenceQ] ||
      Sort[Lookup[refs,"machine"]] =!= Sort[IntegerString /@ Keys[examples]],
    Return[calibrationError["Expected a syntax count and cost for each public reference."]]];
  totals = SortBy[refs,#["cost"]&];
  If[!OrderedQ[FromDigits /@ Lookup[totals,"count"]] ||
     !AllTrue[GatherBy[totals,#["cost"]&],SameQ@@Lookup[#,"count"]&],
    Return[calibrationError["The cumulative counts disagree with the order of the costs."]]];
  If[!ListQ[methods] || Length[methods] != 5 || !AllTrue[methods,methodQ] ||
      Sort[Lookup[methods,"name"]] =!= Sort[methodNames],
    Return[calibrationError["Expected consistent slot totals for all five methods."]]];
  evolution = Select[methods,MemberQ[{"Reset","Inherit"},#["name"]]&];
  If[data["decision"] === "go" && !(0 < Total[Lookup[evolution,"solved"]] < Total[Lookup[evolution,"slots"]]),
    Return[calibrationError["A go decision requires both successes and misses across the evolutionary methods."]]];
  data];
ReadCalibration[path_:Automatic] :=
  readSnapshot[Replace[path, Automatic -> calibrationFile], parseCalibration, calibrationError];

(* Layout follows the validated tree in child order. The b literal is the
   only changed leaf. Space children by their number of terminal nodes. *)
treeChildren[tree_] := If[MemberQ[{"b","n"},First[tree]],{},Rest[tree]];
leafCount[tree_] := Max[1,Total[leafCount /@ treeChildren[tree]]];
natFill = RGBColor["#E2EDF6"];
bitFill = RGBColor["#FCEBD9"];
pairFill = RGBColor["#ECE7F8"];
boolFill = RGBColor["#F7E5EC"];
nodeColor["main"|"split"] = pale;
nodeColor["bit"|"b"] = bitFill;
nodeColor["pair"] = pairFill;
nodeColor["eqb"] = boolFill;
nodeColor[_] = natFill;
nodeLabel[{"n",n_},tag_] := If[tag === "", ToString[n], tag<>"="<>ToString[n]];
nodeLabel[{"b",bit_},_] := "b"<>ToString[bit];
nodeLabel[tree_,_] := First[tree];
programTree[tree_] := Module[{draw,step = 608/leafCount[tree]},
  draw[t_, left_, y_, tag_] := Module[{point,children = treeChildren[t],offset = left,edges,subtrees,w},
    point = {left+step leafCount[t]/2,y};
    edges = Map[Function[child, With[{dx = step leafCount[child]},
      offset += dx; Line[{point,point-{0,17},{offset-dx/2,y-17},{offset-dx/2,y-34}}]]],children];
    offset = left;
    subtrees = MapIndexed[Function[{child,index},
      With[{x = offset, field = If[First[t] === "split",{"","k","p","f"}[[First[index]]],""]},
        offset += step leafCount[child]; draw[child,x,y-34,field]]],children];
    w = If[leafCount[t] > 1,28,19];
    {{RGBColor["#A2BAC6"],AbsoluteThickness[1.2],edges},subtrees,
      EdgeForm[If[First[t] === "b", Directive[orange,AbsoluteThickness[2]],None]],
      nodeColor[First[t]],Rectangle[point-{w,10},point+{w,10},RoundingRadius->4],
      Text[Style[nodeLabel[t,tag],12,Bold,If[First[t] === "b",orange,ink]],point]}];
  Graphics[draw[tree,0,188,""],PlotRange->{{0,608},{0,202}},ImagePadding->0,ImageSize->{608,202}]];
treeKey[] := Row[MapThread[Row[{Graphics[{#1,Rectangle[]},ImageSize->11],label[#2]},Spacer[4]]&,
  {{pale,natFill,pairFill,bitFill,boolFill},{"Claim","Integer","Pair","Bit","Boolean"}}], Spacer[20]];

(* Apply the displayed split at this seed. Its failure can refute the claim,
   while success here cannot verify any other input. *)
splitAtSeed[demo_,key_] := Module[{x,code,y,mark,r,s,z},
  {x,code} = FromDigits /@ Lookup[demo,{"seed","machine"}];
  y = scannerTick[code,x]; mark = If[key === "before",1,0];
  r = Last[Last[demo[key]["trace"]]];
  If[r > 1,
    s = Last[Last[runTrace[If[y == 0,{},Reverse[IntegerDigits[y,2]]],mark]]];
    {s < r,Row[{"Above floor 1. R(",x,") = ",r," and R(",y,") = ",s,". ",If[s<r,"Strict descent.","No strict descent."]}]},
    z = Nest[scannerTick[code,#]&,y,2];
    {y == z,Row[{"R(",x,") = ",r," at or below 1. Ticks 1 and 3 give ",y," and ",z,"."}]}]];

registerGrid[demo_,step_] := Module[{bits = demoBits[demo],runRows,rows},
  runRows[p_,name_,color_] := With[{trace = Transpose[demo[p]["trace"]]},
    {{Style[name<>"   u",12,Bold,color],Sequence@@trace[[1]]},
     {Style["Best   v",12,color],Sequence@@trace[[2]]}}];
  rows = Join[{{label["Position"],label["Start"],Sequence@@(label /@ Range[0,Length[bits]-1])},
               {label["Bit read"],label["–"],Sequence@@(Style[#,13,Bold,ink]& /@ bits)}},
    runRows["before","Ones",orange], runRows["after","Zeros",accent]];
  Grid[rows,ItemSize->{{8,4,{If[Length[bits] <= 10,3,1.45]}},1.2},
    Alignment->{{Left,{Center}},Center},Spacings->{.55,.35},
    Background->{{(step+2)->bitFill},{1->pale,5->RGBColor["#F3F9F9"],6->RGBColor["#F3F9F9"]}}]];
editFrame[demo_,key_] := With[{p = demo[key],test = splitAtSeed[demo,key]},
  Column[{
    Row[{label["Type"],Style[p["type"],13,Bold,ink],label["Cost"],Style[p["cost"],13,Bold,ink],
      label["Saved verdict"],Style[p["verdict"],13,Bold,tone[p["verdict"]]]},Spacer[10]],
    Pane[Style[Last[test],12,If[First[test],accent,orange]],608],
    programTree[readJSON[p["tree"]]],treeKey[]},Spacings->.55]];
calibrationFailure[f_] := Column[{Style["Cannot display calibration",13,Bold,orange],body[f["MessageTemplate"]]}];
programView[f_Failure] := calibrationFailure[f];
programView[data_Association] := With[{demo = data["demo"],n = Length[demoBits[data["demo"]]]},
  DynamicModule[{step = Min[3,n], key = "before"},
    Column[{
      Row[{label["Machine"],title[demo["machine"]],label["Input"],title[demo["seed"]],
        Button["Start",step=0], Button["Previous",step=Max[0,step-1]], Button["Next",step=Min[n,step+1]],
        Dynamic[label[Row[{step," / ",n," bits"}]],TrackedSymbols:>{step}]},Spacer[10]],
      Dynamic[registerGrid[demo,step],TrackedSymbols:>{step}],
      body[demo["edit"]],
      SetterBar[Dynamic[key],{"before"->"Before    ·    ones","after"->"After    ·    zeros"}],
      Dynamic[editFrame[demo,key],TrackedSymbols:>{key}]
    },Spacings->.8]]];
ProgramTrace[path_:Automatic] := DynamicModule[{reload = 0},
  frame[{Row[{title["M12   Trace a program edit"],Button["Reload snapshot",reload++,Method->"Queued"]},Spacer[16]],
    Dynamic[reload;programView[ReadCalibration[path]],TrackedSymbols:>{reload}]}]];

(* Compare program counts with the average number of candidates completed in
   one development slot. This calculation counts repeated proposals too. *)
rate[m_] := m["checked"]/m["slots"];
slotsAtRate[r_,m_] := If[m["checked"] == 0,Infinity,Ceiling[FromDigits[r["count"]]/rate[m]]];
countLabel[n_Integer] := If[n < 10^8, IntegerString[n],
  Row[{"at least ",Superscript["10",IntegerLength[n]-1]}]];
chunks[s_] := StringRiffle[StringJoin /@ Partition[Characters[s],UpTo[56]],"\n"];
methodRow[m_] := {Style[m["name"],12,Bold,ink], label[m["tried"]], label[m["checked"]],
  label[Row[{m["solved"]," / ",m["slots"]}]],label[m["cpu_ms"]],
  If[m["name"] === "Fixed",label["–"],Style[NumberForm[N[rate[m]],{14,2}],12,Bold,accent]]};
capacityFrame[methods_,reference_,name_] := Module[{names = Lookup[methods,"name"],i,t,count},
  i = First[FirstPosition[names,name]];
  t = slotsAtRate[reference,methods[[i]]]; count = FromDigits[reference["count"]];
  Column[{
    Grid[Prepend[methodRow /@ methods, label /@ {"Method","Started","Finished","Wins / slots","CPU ms","Per slot"}],
      Alignment->{{Left,Right,Right,Right,Right,Right},Center},Spacings->{1.2,.65},
      Background->{None,{1->pale,(i+1)->bitFill}}],
    label["Finished includes proposals rejected by probes. Fixed uses a separate search space."],
    body["Reset and Inherit start empty on each control. These timings measure capacity. A small timing change can flip a win near the deadline, so the table cannot establish which method is better."],
    Grid[{{label["Reference"],label["Root type"],label["Cost"],label["Trees through cost"]},
      {title[reference["machine"]],title[reference["type"]],title[reference["cost"]],title[countLabel[count]]}},
      Alignment->Left,Spacings->{2,.45}],
    OpenerView[{label["Exact count"],Style[chunks[reference["count"]],12,ink]}],
    If[t === Infinity, body["No proposals finished for this method. A pace estimate is unavailable."],
      Column[{Row[{Style[name,13,Bold,ink],label["   Slots to match the count at this pace   "],
          Style[countLabel[t],16,Bold,accent]}],
        body["The estimate assumes every completed proposal is a different tree within the cost limit. Repeats and larger trees reduce coverage. A search can succeed long before it visits every tree."]},
        Spacings->.55]]
  },Spacings->.9]];
calibrationView[f_Failure] := calibrationFailure[f];
calibrationView[data_Association] := With[{refs = Association[(#["machine"] -> # &) /@ data["references"]],
    methods = data["methods"]},
  DynamicModule[{code = "321",name = "Random"},
    Column[{
      Row[{Style[ToUpperCase[data["decision"]],16,Bold,If[data["decision"] === "go",accent,orange]],
        label["M12 decision on development controls"]},Spacer[12]],
      body[data["reason"]],
      Grid[{{label["Reference"],SetterBar[Dynamic[code],Keys[refs]]},
        {label["Typed method"],SetterBar[Dynamic[name],Rest[methodNames]]}},Alignment->Left],
      Dynamic[capacityFrame[methods,refs[code],name],TrackedSymbols:>{code,name}]
    },Spacings->.8]]];
CalibrationReview[path_:Automatic] := DynamicModule[{reload = 0},
  frame[{Row[{title["M12   How much fits in one slot?"],Button["Reload snapshot",reload++,Method->"Queued"]},Spacer[16]],
    Dynamic[reload;calibrationView[ReadCalibration[path]],TrackedSymbols:>{reload}]}]];

(* M13. Bind every visible slot to the common order in the frozen plan.
   Discovery and the deferred inheritance comparison have separate scopes. *)
discoveryFile = FileNameJoin[{DirectoryName[reviewFile],"discovery.json"}];
discoveryPlan = FileNameJoin[{DirectoryName[reviewFile],"..","protocol","discovery.json"}];
discoveryError[reason_] := Failure["Discovery", <|"MessageTemplate" -> reason|>];
taskFields = {"position","machine","group","cohort","seed"};
taskQ[t_] := keysQ[t,taskFields] && scannerQ[t["machine"]] &&
  StringQ[t["group"]] && StringMatchQ[t["group"],RegularExpression["[0-5]{6}"]] &&
  MemberQ[{"rapid","growing"},t["cohort"]] && smallQ[t["seed"]] && t["seed"] < 2^31;
attemptCounts = {"completed","screened","audited","unsupported","refuted","late",
  "distinct_trees","signatures","claims","score_prefixes","weighted","beyond_window_range","distinct_beyond"};
slotCounts = Join[attemptCounts,{"attempted","library_in","library_out","imported_uses"}];
slotFields = Join[taskFields,slotCounts,{"method","verdict","cpu_ms","overrun_ms","witness","detail","checker",
   "outcomes","claim_kinds","unsupported_by_reason","edits","phases"}];
phaseKeys = {"generation_ms","sample_ms","production_ms","checking_ms","library_ms"};
millisQ[t_] := (IntegerQ[t] || Head[t] === Real) && 0 <= t < 2^53;
countsQ[c_,names_] := AssociationQ[c] && ContainsAll[names,Keys[c]] && AllTrue[Values[c],smallQ];
totalsQ[s_] := With[{results = s["outcomes"], kinds = s["claim_kinds"], reasons = s["unsupported_by_reason"],
    edits = s["edits"], phases = s["phases"], fixed = s["method"] === "Fixed"},
  countsQ[results,{"screened","refuted","verified","unsupported","resource","timeout"}] &&
  Total[Values[results]] == s["attempted"] && s["completed"] == s["attempted"]-Lookup[results,"timeout",0] &&
  Lookup[results,"verified",0] == Boole[s["verdict"] === "verified"] &&
  Lookup[results,{"unsupported","refuted"},0] === Lookup[s,{"unsupported","refuted"}] &&
  countsQ[kinds,If[fixed,{"width","corrected","weighted"},{"binary","counter","weighted"}]] &&
  s["claims"] <= Total[Values[kinds]] <= s["attempted"] && Lookup[kinds,"weighted",0] == s["weighted"] &&
  s["distinct_beyond"] <= s["beyond_window_range"] <= s["weighted"] && s["score_prefixes"] <= s["signatures"] &&
  countsQ[reasons,If[fixed,{"width","corrected","weighted"},
    {"helper","predicate","zero interval","other untranslated","producer"}]] &&
  Total[Values[reasons]] == s["unsupported"] &&
  countsQ[edits,{"fresh","exchange","mutate","compose"}] &&
  Total[Values[edits]] == If[fixed,0,s["attempted"]] &&
  keysQ[phases,phaseKeys] && AllTrue[Values[phases],millisQ] && Total[Values[phases]] <= s["cpu_ms"] + .01];
slotQ[s_,schedule_] := keysQ[s,slotFields] && IntegerQ[s["position"]] && Between[s["position"],{1,19}] &&
  Lookup[s,taskFields] === Lookup[schedule[[s["position"]]],taskFields] &&
  MemberQ[methodNames,s["method"]] && MemberQ[{"verified","timeout","exhausted"},s["verdict"]] &&
  AllTrue[Lookup[s,slotCounts],smallQ] && Max[Lookup[s,attemptCounts]] <= s["attempted"] &&
  s["screened"] + s["audited"] <= s["attempted"] &&
  s["refuted"] + s["unsupported"] <= s["completed"] && s["late"] <= 1 &&
  Max[s["library_in"],s["library_out"]] <= 12 &&
  (MemberQ[{"Directed","Inherit"},s["method"]] || s["library_in"] == s["library_out"] == s["imported_uses"] == 0) &&
  (s["position"] > 1 || s["library_in"] == 0) && (s["library_in"] > 0 || s["imported_uses"] == 0) &&
  (s["method"] =!= "Fixed" || s["distinct_trees"] == s["signatures"] == s["screened"] == s["audited"] == 0) &&
  AllTrue[Lookup[s,{"cpu_ms","overrun_ms"}],millisQ] &&
  Abs[s["overrun_ms"] - Max[0,s["cpu_ms"]-20000]] <= .01 && totalsQ[s] &&
  MemberQ[{"finite","lean","none"},s["checker"]] &&
  Switch[s["verdict"],
    "verified", s["checker"] =!= "none" && s["late"] == 0 && s["completed"] > s["refuted"] + s["unsupported"] &&
      s["cpu_ms"] <= 20000 && s["overrun_ms"] == 0,
    "timeout", s["cpu_ms"] >= 20000 && (s["late"] == 1 || s["checker"] === "none"),
    "exhausted", s["method"] === "Fixed" && s["checker"] === "none" &&
      s["late"] == 0 && s["overrun_ms"] == 0] &&
  textQ[s["detail"]] && (s["witness"] === {} || traceQ[FromDigits[s["machine"]],s["witness"]]);
parseDiscovery[json_String] := Module[{data = readJSON[json],plan,order,rows,proof,decision},
  If[!keysQ[data,{"format","decision","reason","seconds","methods","planned","slots"}] ||
      data["format"] =!= "oel.discovery.v1" || data["methods"] =!= methodNames ||
      data["seconds"] =!= 20 || data["planned"] =!= 95 || !textQ[data["reason"]],
    Return[discoveryError["Expected an oel.discovery.v1 summary for the 95 scheduled slots."]]];
  plan = readSnapshot[discoveryPlan,readJSON,discoveryError];
  If[!AssociationQ[plan] || plan["format"] =!= "oel.discovery.plan.v1" ||
      plan["seconds"] =!= data["seconds"] || plan["methods"] =!= methodNames ||
      !ListQ[order = plan["schedule"]] || Length[order] != 19 || !AllTrue[order,taskQ] ||
      Lookup[order,"position"] =!= Range[19] || !DuplicateFreeQ[Lookup[order,"machine"]],
    Return[discoveryError["Missing or inconsistent schedule in protocol/discovery.json."]]];
  rows = data["slots"];
  If[!ListQ[rows] || Length[rows] > 95 || !AllTrue[rows,slotQ[#,order]&] ||
      !DuplicateFreeQ[Lookup[#,{"position","method"}]& /@ rows],
    Return[discoveryError["Invalid or repeated slot. Check the schedule, counts, timing and trace."]]];
  proof = AnyTrue[rows,#["verdict"] === "verified" || #["late"] == 1 &];
  decision = Which[proof,"review",Length[rows] == 95,"stop",True,"incomplete"];
  If[data["decision"] =!= decision, Return[discoveryError["The decision disagrees with the available slots."]]];
  data];
ReadDiscovery[path_:Automatic] := readSnapshot[Replace[path,Automatic -> discoveryFile],parseDiscovery,discoveryError];

sec[ms_] := NumberForm[N[ms/1000],{12,3}];
outcome["verified"] = "Verified";
outcome["exhausted"] = "Grid ended";
outcome["timeout"] = "Timed out";
slotRow[r_] := {Style[r["method"],12,Bold,ink],Style[outcome[r["verdict"]],12,
    If[r["verdict"] === "verified",accent,muted]], label[sec[r["cpu_ms"]]],
    Sequence@@(label /@ Lookup[r,{"attempted","completed","unsupported","refuted"}])};
coverageBar[n_,total_,color_] := Graphics[{
    RGBColor["#E5EDF1"],Rectangle[{0,0},{1,1}],color,Rectangle[{0,0},{n/Max[total,1],1}]},
  PlotRange->{{0,1},{0,1}},PlotRangePadding->None,ImagePadding->0,AspectRatio->7/121,ImageSize->{121,7}];
slotCoverage[r_] := Module[{n = r["attempted"],blocks},
  blocks = If[r["method"] === "Fixed",{{"Distinct claims","claims",ink}},
    {{"Distinct trees","distinct_trees",ink},{"Probe signatures","signatures",accent},{"Distinct claims","claims",orange}}];
  Row[Map[Function[b,Column[{
      Row[{label[First[b]],Style[r[b[[2]]],12,Bold,b[[3]]]},Spacer[8]],
      coverageBar[r[b[[2]]],n,b[[3]]]},Spacings->.35]],blocks],Spacer[25]]];
slotBreakdown[r_] := Module[{reasons = r["unsupported_by_reason"], pairs},
  pairs[counts_] := If[Length[counts] == 0,"None",
    StringRiffle[KeyValueMap[Capitalize[#1]<>"  "<>IntegerString[#2]&,counts],"     "]];
  Column[{
    Grid[{label /@ {"Generate, s","Sample, s","Produce, s","Check, s","Library, s"},
      (Style[sec[#],12,ink]& /@ Lookup[r["phases"],phaseKeys])},
      Alignment->Right,Spacings->{1,.5},Background->{None,{1->pale}}],
    label["Claim types, including repeats"], body[pairs[r["claim_kinds"]]],
    label["Beyond the earlier weighted search range"],
    body[Row[{r["beyond_window_range"]," of ",r["weighted"]," weighted proposals.   ",
      r["distinct_beyond"]," distinct claims in this slot."}]],
    label["Reasons for unsupported proposals"], body[pairs[reasons]],
    If[r["method"] === "Fixed",Nothing,
      Column[{label["Program edits and draws"],body[pairs[r["edits"]]]}]]
  },Spacings->.45]];
slotDetail[r_] := Column[{
  slotCoverage[r],
  label[If[r["method"] === "Fixed","Fixed tries a finite grid. It has no program trees or probes.",
    "Bars show counts divided by starts. Equal signatures can hide different claims."]],
  Row[{label["Screened"],title[r["screened"]],label["Audited"],title[r["audited"]],
    label["Overrun, s"],title[sec[r["overrun_ms"]]],label["Late proofs"],title[r["late"]]},Spacer[9]],
  If[MemberQ[{"Directed","Inherit"},r["method"]],
    body[Row[{"Helpers in / out    ",r["library_in"]," / ",r["library_out"],
      "      Incoming helper ID matches    ",r["imported_uses"],"      Benefit untested."}]],Nothing],
  If[r["verdict"] === "verified",
    Style[Row[{"Recorded proof   •   ",checker[r["checker"]]}],13,Bold,accent],Nothing],
  body[r["detail"]],
  If[r["witness"] === {},Nothing,
    Column[{Pane[Style[StringRiffle[r["witness"],"  →  "],13,Bold,orange],608],
      label["One proposal fails on this input. The scanner’s other orbits remain a separate question."]}]],
  OpenerView[{label["CPU by phase, claim types and unsupported proposals"],slotBreakdown[r]}]
  },Spacings->.65];

slotFrame[rows_,method_] := With[{i = First@FirstPosition[Lookup[rows,"method"],method]},
  Column[{
    Grid[Prepend[slotRow /@ rows,label /@ {"Method","Outcome","CPU s","Started","Finished","Unsupported","Refuted"}],
      Alignment->{{Left,Left,{Right}},Center},Spacings->{1.2,.6},
      Background->{None,{1->pale,(i+1)->bitFill}}],
    slotDetail[rows[[i]]]
  },Spacings->1]];
taskHeader[task_] := Row[{label["Group"],title[task["group"]],
  label[If[task["cohort"] === "rapid","Rapid cycling observed","Growth observed"]],
  label["Typed search seed"],title[task["seed"]]},Spacer[10]];
visibleArm[rows_,arm_] := If[MemberQ[Lookup[rows,"method"],arm],arm,First[rows]["method"]];
filterSlots[rows_,group_,state_] := Select[rows,
  (group === "All" || #["group"] === group) && (state === "All" || #["verdict"] === state)&];
taskBrowser[{}] := body["No recorded slots match both filters."];
taskBrowser[rows_List] := With[{byMachine = GroupBy[rows,#["machine"]&]},
  DynamicModule[{code = If[KeyExistsQ[byMachine,"315"],"315",First[Keys[byMachine]]],arm = "Random"},
    Column[{Row[{label["Order   /   machine"],
        PopupMenu[Dynamic[code],KeyValueMap[#1 -> Row[{First[#2]["position"],"   /   ",#1}]&,byMachine]],
        label[Row[{"Matching slots   ",Length[rows],"      Machines   ",Length[byMachine]}]]},Spacer[10]],
      Dynamic[taskHeader[First[byMachine[code]]],TrackedSymbols:>{code}],
      Dynamic[Row[{label["Inspect"],SetterBar[Dynamic[visibleArm[byMachine[code],arm],(arm=#)&],
           Lookup[byMachine[code],"method"]]},Spacer[10]],TrackedSymbols:>{code}],
      Dynamic[slotFrame[byMachine[code],visibleArm[byMachine[code],arm]],
        TrackedSymbols:>{code,arm}]},Spacings->.7]]];
discoveryView[f_Failure] := Column[{Style["Cannot display discovery pass",13,Bold,orange],body[f["MessageTemplate"]]}];
discoveryView[data_Association] := Module[{rows,groups,wins},
  rows = SortBy[data["slots"],{#["position"]&,FirstPosition[methodNames,#["method"]]&}];
  groups = Sort[DeleteDuplicates[#["group"]& /@ rows]];
  wins = DeleteDuplicates[Cases[rows,s_ /; s["verdict"] === "verified" :> s["machine"]]];
  With[{slots = rows,choices = groups},
    DynamicModule[{group = "All",state = "All"},
      Column[{
        Row[{Style[ToUpperCase[data["decision"]],15,Bold,orange],
          label[Row[{Length[slots]," / ",data["planned"]," slots"}]],
          label[Row[{"Machines proved   ",Length[wins]}]],
          label[Row[{sec[Total[#["cpu_ms"]& /@ slots]]," worker CPU s"}]]},Spacer[18]],
        body[data["reason"]],
        Row[{label["Group"],PopupMenu[Dynamic[group],Prepend[choices,"All"]],
          label["Outcome"],PopupMenu[Dynamic[state],{"All"->"All","verified"->"Verified",
            "timeout"->"Timed out","exhausted"->"Grid ended"}],
          label[Row[{data["seconds"]," CPU s per slot"}]]},Spacer[10]],
        Dynamic[taskBrowser[filterSlots[slots,group,state]],TrackedSymbols:>{group,state}]
      },Spacings->.8]]]];
DiscoveryReview[path_:Automatic] := DynamicModule[{reload = 0},
  frame[{Row[{title["M13   Discovery pass"],Button["Reload snapshot",reload++,Method->"Queued"]},Spacer[16]],
    Dynamic[reload;discoveryView[ReadDiscovery[path]],TrackedSymbols:>{reload}]}]];

(* M14. Inspect only the proposed reader. The Python referee is responsible
   for the full certificate. No loaded expression is evaluated as code. *)
rediscoveryFile = FileNameJoin[{DirectoryName[reviewFile],"rediscovery.json"}];
regenerationPlan = FileNameJoin[{DirectoryName[discoveryPlan],"regeneration.json"}];
recoveryError[reason_] := Failure["Rediscovery", <|"MessageTemplate" -> reason|>];
controlIDs = {14252,9450,23649,315};
controlRows[c_] := {Quotient[#,2],Mod[#,2]}& /@ Reverse[IntegerDigits[c,6,6]];
controlFields = {"machine","rows","counts","verdict","method","states","delay","gap",
  "attempts","submitted","milliseconds"};
stageCountsQ[k_,s_,winner_] := keysQ[s, Join[{"attempts","submitted","unsupported","verified"},
    If[k === "binary",{"refuted"},{"dominated","sample_lp","sample_infeasible","fallback_lp","fallback_no_fit"}]]] &&
  AllTrue[Values[s],smallQ] && s["verified"] == Boole[k === winner] &&
  s["submitted"] == s["unsupported"] + s["verified"] + Lookup[s,"refuted",0] &&
  If[k === "binary",s["submitted"] <= s["attempts"],
    s["dominated"] <= s["attempts"] && s["sample_infeasible"] <= s["sample_lp"] &&
    s["fallback_no_fit"] <= s["fallback_lp"] <= s["attempts"] &&
    s["submitted"] <= s["attempts"] + s["fallback_lp"]];
controlQ[r_] := AssociationQ[r] && MemberQ[controlIDs,r["machine"]] &&
  keysQ[r,If[r["verdict"] === "verified",Join[controlFields,{"nodes","file","sha256"}],controlFields]] &&
  r["rows"] === controlRows[r["machine"]] &&
  AllTrue[Lookup[r,{"attempts","submitted","states","delay","gap","milliseconds"}],smallQ] &&
  keysQ[r["counts"],If[r["method"] === "binary",{"binary"},{"binary","priced"}]] &&
  And@@KeyValueMap[stageCountsQ[#1,#2,r["method"]]&,r["counts"]] &&
  AllTrue[{"attempts","submitted"},Function[k,Total[Lookup[Values[r["counts"]],k]] === r[k]]] &&
  Switch[r["verdict"],
    "verified",positiveQ[r["states"]] && positiveQ[r["gap"]] && positiveQ[r["nodes"]] &&
      Switch[r["method"],"binary",r["states"] <= 3 && r["delay"]+r["gap"] <= 4,
        "priced",r["states"] <= 5 && r["gap"] <= 2 && r["delay"] == 0,_,False] &&
      r["file"] === "m14/"<>IntegerString[r["machine"]]<>".json" &&
      StringQ[r["sha256"]] && StringMatchQ[r["sha256"],RegularExpression["[0-9a-f]{64}"]],
    "unresolved", r["method"] === "none" && r["states"] == r["delay"] == r["gap"] == 0,
    _, False];
readerQ[r_,a_] := With[{n = r["states"]},
  Switch[r["method"],
    "binary", keysQ[a,{"rank","period","delay"}] && a["period"] === r["gap"] &&
      a["delay"] === r["delay"] && Dimensions[a["rank"]] === {2 n,2} &&
      AllTrue[a["rank"],ListQ[#] && smallQ[First[#]] && First[#] < n && MemberQ[{0,1},Last[#]]&],
    "priced", keysQ[a,{"next","pay","end","gap"}] && a["gap"] === r["gap"] && r["delay"] == 0 &&
      VectorQ[a["next"],smallQ[#] && # < n &] && Length[a["next"]] == 2 n &&
      VectorQ[a["pay"],positiveQ[#] && # <= 10^9 &] && Length[a["pay"]] == 2 n &&
      VectorQ[a["end"],smallQ[#] && # <= 10^9 &] && Length[a["end"]] == n,
    _,False]];
readControl[dir_,r_] := Module[{path,packet,c},
  If[r["verdict"] === "unresolved",Return[r]];
  path = FileNameJoin[{dir,"m14",IntegerString[r["machine"]]<>".json"}];
  packet = readSnapshot[path,readJSON,recoveryError];
  If[!keysQ[packet,{"format","kind","candidate","body"}] ||
     !TrueQ[Quiet[Check[FileHash[path,"SHA256","HexString"] === r["sha256"],False]]] ||
     packet["format"] =!= If[r["method"] === "binary","oel.evidence.v1","oel.m14.evidence.v1"] ||
     packet["kind"] =!= "proof" ||
     !keysQ[packet["body"],If[r["method"] === "binary",{"binding","states","edges"},{"binding","nodes"}]] ||
     !ListQ[packet["body"][If[r["method"] === "binary","states","nodes"]]] ||
     Length[packet["body"][If[r["method"] === "binary","states","nodes"]]] =!= r["nodes"] ||
     !keysQ[c = packet["candidate"],{"format","method","rows","args"}] ||
     c["format"] =!= If[r["method"] === "binary","oel.claim.v1","oel.m14.claim.v1"] || c["rows"] =!= r["rows"] ||
     c["method"] =!= r["method"] || !readerQ[r,c["args"]],
    Return[recoveryError["Missing or inconsistent proof packet for "<>IntegerString[r["machine"]]<>"."]]];
  Append[r,"reader" -> c["args"]]];
parseRediscovery[text_,dir_] := Module[{data = readJSON[text],rows,checked,bad},
  If[!keysQ[data,{"format","plan","python","scipy","results"}] || data["format"] =!= "oel.rediscovery.v1" ||
     !AllTrue[Lookup[data,{"python","scipy"}],textQ] || !StringQ[data["plan"]] ||
     !TrueQ[Quiet[Check[FileHash[regenerationPlan,"SHA256","HexString"] === data["plan"],False]]] ||
     !ListQ[rows = data["results"]] || Length[rows] > Length[controlIDs] ||
     !AllTrue[rows,controlQ] || !DuplicateFreeQ[Lookup[rows,"machine"]],
    Return[recoveryError["Check the summary format, machine identities, counts and reader parameters."]]];
  checked = readControl[dir,#]& /@ rows;
  bad = SelectFirst[checked,FailureQ,None];
  If[bad === None,Join[data,<|"results"->checked|>],bad]];
ReadRediscovery[path_:Automatic] := With[{file = Replace[path,Automatic->rediscoveryFile]},
  readSnapshot[file,parseRediscovery[#,DirectoryName[file]]&,recoveryError]];

(* Unlike the machine, its reader stops at the highest one. Input zero
   has no bits and a priced reader still pays the fee for state zero. *)
readerScore[r_,x_] := Module[{a = r["reader"],binary = r["method"] === "binary",q = 0,j,value = 0},
  Do[j = 1 + 2 q + BitGet[x,i];
    If[binary,
      value += 2^i a["rank"][[j,2]]; q = a["rank"][[j,1]],
      value += a["pay"][[j]]; q = a["next"][[j]]],
    {i,0,If[x == 0,0,IntegerLength[x,2]] - 1}];
  If[binary,value,value + a["end"][[q+1]]]];
readerTable[r_] := Module[{a = r["reader"],binary = r["method"] === "binary",cells,rows},
  cells = If[binary,a["rank"],Transpose[{a["next"],a["pay"]}]];
  rows = Table[Join[{q},Flatten[cells[[2 q+1;;2 q+2]]],If[binary,{}, {a["end"][[q+1]]}]],
    {q,0,r["states"]-1}];
  Grid[Prepend[rows,label /@ If[binary,
      {"State","0 → state","Bit out","1 → state","Bit out"},
      {"State","0 → state","Price","1 → state","Price","End fee"}]],
    Alignment->Center,Spacings->{1.6,.4},Background->{None,{1->pale}}]];
controlTrace[r_,seed_] := Module[{binary = r["method"] === "binary",d = r["delay"],g = r["gap"],
    xs,scores,comment,ok,bits},
  xs = NestList[scannerTick[r["machine"],#]&,seed,d+g];
  scores = readerScore[r,#]& /@ xs;
  bits = Max[IntegerLength[xs,2]];
  comment = If[binary,
    Which[xs[[d+1]] == Last[xs],Row[{"Return at ticks ",d," and ",d+g,". Both values equal ",Last[xs],"."}],
      scores[[2]] < First[scores],Row[{"Rank falls on the first tick from ",First[scores]," to ",scores[[2]],"."}],
      True,$Failed],
    If[Last[scores] <= First[scores],
      Row[{"Price at tick ",g," is ",Last[scores]," ≤ ",First[scores]," at tick 0."}],$Failed]];
  ok = comment =!= $Failed;
  Column[{
    Grid[Prepend[Table[{label[i-1],xs[[i]],If[xs[[i]]==0,label["empty"],bitStrip[xs[[i]],bits]],
        Style[scores[[i]],13,Bold,ink]}, {i,Length[xs]}],
        label /@ {"Tick","Value","Binary word",If[binary,"Rank","Price"]}],
      Alignment->{{Right,Right,Right,Right},Center},Spacings->{1.7,.5},Background->{None,{1->pale}}],
    Style[If[ok,comment,"The recorded reader failed on this seed. Recheck the packet."],13,Bold,
      If[ok,accent,orange]]},Spacings->.65]];
controlDetail[r_,seed_] := Which[
  MissingQ[r],body["No record for this control. Check the saved run."],
  r["verdict"] === "unresolved",body["No checked proof in this search. The known result still stands."],
  True,Column[{
    label[Row[{"Binary attempts   ",r["counts"]["binary"]["attempts"],"      Priced attempts   ",
      If[KeyExistsQ[r["counts"],"priced"],r["counts"]["priced"]["attempts"],"skipped"],
      "      Proof nodes   ",r["nodes"]}]],
    body[If[r["method"] === "binary",
      Row[{"Rank must fall on the first step unless ticks ",r["delay"]," and ",r["delay"]+r["gap"],
        " give the same value."}],
      Row[{"The price bounds the bit length and cannot increase across ",r["gap"],
        If[r["gap"]==1," tick."," ticks."]}]]],
    controlTrace[r,seed],
    Style["Generated reader   •   Start in state 0 and read low bits first",12,Bold,ink],
    readerTable[r]},Spacings->.7]];
controlRow[code_,r_] := If[MissingQ[r],{code,label["Missing"],"–","–","–","–","–"},
  {code,Style[Capitalize[r["verdict"]],12,Bold,tone[r["verdict"]]],
    If[r["method"]==="none","–",Capitalize[r["method"]]],If[r["states"]==0,"–",r["states"]],
    r["attempts"],r["submitted"],sec[r["milliseconds"]]}];
rediscoveryView[f_Failure] := Column[{Style["Cannot display rediscovery",13,Bold,orange],body[f["MessageTemplate"]]}];
rediscoveryView[data_Association] := With[{map = Association[(#["machine"]->#)& /@ data["results"]]},
  DynamicModule[{code = First[controlIDs],seed = 19},
    Column[{
      Dynamic[Grid[Prepend[Table[controlRow[c,map[c]],{c,controlIDs}],
          label /@ {"Machine","Saved verdict","Reader","States","Attempts","Submitted","Seconds"}],
        Alignment->{{Right,Left,Left,{Right}},Center},Spacings->{1.25,.55},
        Background->{None,{1->pale,(1+First[FirstPosition[controlIDs,code]])->bitFill}}],
        TrackedSymbols:>{code}],
      Row[{label["Machine"],SetterBar[Dynamic[code],Thread[controlIDs->(IntegerString /@ controlIDs)]]},Spacer[10]],
      Row[{label["Seed"],Slider[Dynamic[seed],{0,255,1},ImageSize->218],
        Dynamic[title[seed],TrackedSymbols:>{seed}],SetterBar[Dynamic[seed],{0,1,5,19,86,255}]},Spacer[10]],
      Dynamic[controlDetail[map[code],seed],TrackedSymbols:>{code,seed}]},Spacings->.8]]];
RediscoveryReview[path_:Automatic] := DynamicModule[{reload = 0},
  frame[{Row[{title["M14   Recover four known proofs"],Button["Reload snapshot",reload++,Method->"Queued"]},Spacer[16]],
    Dynamic[reload;rediscoveryView[ReadRediscovery[path]],TrackedSymbols:>{reload}]}]];
End[];
EndPackage[];
