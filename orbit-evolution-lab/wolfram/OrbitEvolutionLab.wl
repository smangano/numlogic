(* Public examples and read-only inspection of M11 and M12 records. *)
BeginPackage["OrbitEvolutionLab`"];
RediscoveryExample::usage = "RediscoveryExample[] explores four published examples and their deliberately altered claims.";
ReadProofReview::usage = "ReadProofReview[] checks the bundled review snapshot. ReadProofReview[path] reads a local JSON file and returns an Association or Failure.";
ProofReview::usage = "ProofReview[] compares M11 verdicts and lets you step through recorded counterexamples. ProofReview[path] uses a local review snapshot.";
ReadCalibration::usage = "ReadCalibration[] validates the saved M12 calibration. ReadCalibration[path] reads a local JSON file and returns an Association or Failure.";
ProgramTrace::usage = "ProgramTrace[] compares the typed trees and per-bit registers before and after an edit. ProgramTrace[path] opens a saved M12 calibration.";
CalibrationReview::usage = "CalibrationReview[] compares expression counts with development throughput. CalibrationReview[path] opens a saved M12 calibration.";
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
  {"M13","Inheritance and discovery","Keep the four public examples as regression checks. Test reuse on intermediate tasks and report unresolved challenges separately.",
    "Screen for three intermediate groups. Skip the inheritance comparison if too few qualify. Replay every accepted proof."},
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
    body[s[[4]]], label[Which[i == 1, "Implemented for calibration. Inspect the saved evidence in section 2.",
      i == 2, "See sections 3 and 4 for the program trace and calibration decision.",
      i == 3, "Proposed. The design and timing are still open.", True, "Conditional on review and earlier results"]]},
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
End[];
EndPackage[];
