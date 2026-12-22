(* Public examples and read-only M11 through M14 records. No proof generation or search. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
failed = 0;
check[ok_, name_] := If[TrueQ[ok], Print["PASS  ",name], failed++; Print["FAIL  ",name]];
book = Get[FileNameJoin[{here,"OrbitEvolutionLab.nb"}]];
inputs = Cases[book, Cell[BoxData[s_String],"Input",___] :> s, Infinity];
panels = Check[ToExpression[StringReplace[#, "NotebookDirectory[]" -> ToString[here,InputForm]]] & /@ inputs,$Failed];
check[Head[book] === Notebook && Length[inputs] == 9 &&
  Count[panels,_DynamicModule] == 8 && Count[book,_DynamicModuleBox,Infinity] == 8,
  "Saved notebook and all eight interactive inputs"];
check[FreeQ[book,_RunProcess | _URLRead | _StartProcess | _SystemOpen],
  "No process or external link actions"];

(* Exercise the saved button actions without mouse input. *)
actions = Cases[book, DynamicModuleBox[vars_, contents_, ___] :>
  Module[vars, Cases[contents,
    ButtonBox[_, ButtonFunction :> action_, ___] :> action, Infinity]], Infinity];
check[First[actions] === {3,4}, "Previous and Next from tick four"];

(* Recompute the traces directly from the six base-six digits. *)
tick[code_,x_] := Module[{q = 0, table, bits, out},
  table = Reverse[IntegerDigits[code,6,6]];
  bits = Join[If[x == 0,{},Reverse[IntegerDigits[x,2]]],{0,0}];
  out = Table[With[{d = table[[2 q+b+1]]}, q = Quotient[d,2]; Mod[d,2]],{b,bits}];
  FromDigits[Reverse[Rest[out]],2]];
metric[321|25902,n_] := Max[Prepend[Length /@ Select[Split[IntegerDigits[n,2]],First[#] == 0 &],0]];
metric[17262,n_] := FromDigits[1-IntegerDigits[n,2],2];
metric[17169,n_] := Module[{w = FromDigits[#,2] & /@ Partition[IntegerDigits[n,2],4,1]},
  10 + Total[Lookup[<|7->5,9->4,11->6,15->5|>,w,2]] +
    Lookup[<|11->2,15->2,12->-2|>,Last[w],0] + If[First[w] == 15,3,0]];
examples = OrbitEvolutionLab`Private`examples;
Do[
  states = examples[c][[1]];
  check[NestList[tick[c,#] &, First[states], Length[states]-1] === states &&
    (metric[c,#]& /@ states) === examples[c][[2]], Row[{"Trace and reference measurement for ",c}]];
  views = Check[Table[OrbitEvolutionLab`Private`exampleFrame[c,t,r],
    {t,0,Length[states]-1},{r,{False,True}}],$Failed];
  check[ListQ[views] && AllTrue[views, Function[p,
    FreeQ[p[[1]],examples[c][[5]]] && !FreeQ[p[[2]],examples[c][[5]]] &&
    Count[ToBoxes[p[[2]]],_GraphicsBox, Infinity] == Length[states]]],
    Row[{"Hidden and revealed views at every tick for ", c}]],
  {c,Keys[examples]}];
check[NestList[tick[13173,#] &,8,4] === {8,29,62,126,62} &&
  Quotient[{8,29,62,126,62},2] === NestList[tick[17262,#] &,4,4], "One-bit projection example"];
check[metric[17262,8] == 7 && Total[Flatten[Position[Reverse@IntegerDigits[8,2],0]]] == 6,
  "Zero mask differs from position sum"];
descent[c_,x_,k_,p_] := Nest[tick[c,#]&,x,k+p] == Nest[tick[c,#]&,x,k] ||
  metric[c,tick[c,x]] < metric[c,x];
check[descent[321,86,1,2] && !descent[321,86,0,2] &&
  descent[25902,511,1,1] && !descent[25902,511,0,1] &&
  descent[17262,5,0,2] && !descent[17262,5,0,1] &&
  metric[17169,200] < metric[17169,Nest[tick[17169,#]&,200,2]],
  "Altered premises fail on all four witnesses"];
check[OrbitEvolutionLab`Private`stages[[All,1]] === Table["M"<>ToString[i],{i,11,18}] &&
  AllTrue[Range[8], Head[OrbitEvolutionLab`Private`stageFrame[#]] === Column &],
  "All milestone selections"];
rows = Flatten[Table[OrbitEvolutionLab`Private`schedule[i,rep],
  {i,6},{rep,{321,25902}}],1];
families = rows[[All,1;;3]] /. 25902 -> 321;
check[Length[DeleteDuplicates[rows]] == 12 &&
  AllTrue[rows, Sort[#] === {321,17169,17262,25902} && MemberQ[{321,25902},Last[#]] &] &&
  AllTrue[Transpose[families], Sort[Values[Counts[#]]] === {4,4,4} &] &&
  Tally[families] === ({#,2}& /@ Permutations[{321,17169,17262}]),
  "Historical planner keeps six paired orders, three balanced labels and transfer last"];
check[rows[[1]] === {321,17169,17262,25902} && rows[[-1]] === {17262,17169,25902,321} &&
  And @@ Flatten[Table[With[{view = OrbitEvolutionLab`Private`scheduleFrame[i,rep]},
    Head[view] === Column && !FreeQ[view,IntegerString[rep]] &&
    StringContainsQ[ToString[view,InputForm],"Search seed "<>ToString[10+i]<>"."]],
    {i,6},{rep,{321,25902}}]], "All schedule views and shared seeds"];
check[OrbitEvolutionLab`Private`budget[1,30] === {180,60,240,7200} &&
  OrbitEvolutionLab`Private`budget[2,5] === {360,120,480,2400} &&
  OrbitEvolutionLab`Private`budget[10,120] === {1800,600,2400,288000}, "Historical and alternate CPU budgets"];

initialView[p_] := p //. {
  HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals,body],
  HoldPattern[Dynamic[expr_,TrackedSymbols :> _]] :> expr};
check[!FreeQ[book,"7   Revisit the superseded M13 trial"] &&
    !FreeQ[initialView[panels[[8]]],_String?(StringContainsQ[#,"Historical planner"]&)],
  "Both the notebook and the standalone calculator identify the superseded plan"];

(* Compare the displayed values with the data actually saved by the driver. *)
review = ReadProofReview[];
check[AssociationQ[review], "Bundled oel.review.v1 snapshot"];
If[!AssociationQ[review], Print[review]; Exit[1]];
cases = review["cases"];
byCode = GroupBy[cases,#["machine"]&];
check[AllTrue[IntegerString /@ Keys[examples], Function[code,
    KeyExistsQ[byCode,code] &&
      ContainsAll[Lookup[byCode[code],"verdict"],{"verified","refuted"}]]],
  "An accepted case and a refutation for each public example"];
check[AllTrue[Select[cases,#["verdict"] === "refuted" &], Function[c,
    With[{xs = FromDigits /@ c["trace"],code = FromDigits[c["machine"]]},
      NestList[tick[code,#]&,First[xs],Length[xs]-1] === xs]]],
  "Counterexamples replay from tick zero"];
check[!FreeQ[initialView[panels[[3]]], First[cases]["id"]] &&
  FreeQ[book,First[cases]["id"]], "Saved panel loads current data without embedding the results"];
check[And @@ Table[With[{view = initialView[OrbitEvolutionLab`Private`caseFrame[{c},1]],
    summary = OrbitEvolutionLab`Private`caseSummary[c]},
    Head[view] === Column && !FreeQ[view,c["id"]] && !FreeQ[view,c["verdict"]] &&
    !FreeQ[view,c["production_ms"]] && !FreeQ[view,c["checking_ms"]] &&
    (summary === "" || !FreeQ[view,summary]) && AllTrue[c["obligations"], Function[o,
      !FreeQ[view,o["name"]] && !FreeQ[view,o["detail"]] && !FreeQ[view,o["status"]]]] &&
    (!FreeQ[view,"Counterexample"] === (c["verdict"] === "refuted"))],{c,cases}],
  "Inspect each verdict, cost, obligation and counterexample"];

parse[text_] := OrbitEvolutionLab`Private`parseReview[text];
load[cs_] := parse[ExportString[<|"format"->"oel.review.v1","cases"->cs|>,"RawJSON"]];
verified = SelectFirst[cases,#["verdict"] === "verified" &];
refuted = SelectFirst[cases,#["verdict"] === "refuted" &];
check[AllTrue[{"lean","finite"},Function[k,
    With[{v = Join[verified,<|"checker"->k|>]},
      AssociationQ[load[{v}]] && !FreeQ[OrbitEvolutionLab`Private`caseFrame[{v},1],
        If[k === "lean","Lean","Exact finite"]]]]], "Distinct Lean and exact finite labels"];
check[AssociationQ[load[{Join[refuted,<|"machine" -> "25902","trace" -> {"0",ToString[tick[25902,0]]}|>]}]] &&
  !FreeQ[initialView[OrbitEvolutionLab`Private`traceFrame[{"0"}]],"0    Empty input word"],
  "The zero input uses the empty word"];
bad = {ReadProofReview[FileNameJoin[{here,"missing-review.json"}]],
  parse["{"], parse["{\"format\":\"future\",\"cases\":[]}"], load[{}], load[{verified,verified}],
  parse[StringReplace[ExportString[review,"RawJSON"],"\"format\"" -> "\"format\":0,\"format\""]],
  load[{Join[verified,<|"unknown" -> True|>]}],load[{Join[verified,<|"checking_ms" -> -1|>]}],
  load[{Join[verified,<|"machine" -> "1"|>]}], load[{Join[verified,<|"trace" -> {"0","1"}|>]}],
  load[{Join[verified,<|"checker" -> "none"|>]}],load[{Join[verified,<|"obligations" -> {}|>]}],
  load[{Join[refuted,<|"trace" -> {"007"}|>]}], load[{Join[refuted,<|"trace" -> {"x"}|>]}],
  load[{Join[refuted,<|"machine" -> "321", "trace" -> {"86","172"}|>]}]};
check[AllTrue[bad,Function[f,FailureQ[f] &&
    With[{v = OrbitEvolutionLab`Private`reviewView[f]},
      !FreeQ[v,"Cannot display proof review"] && FreeQ[v,verified["id"]]]]],
  "Missing, malformed and inconsistent reviews show an error without stale verdicts"];

(* Replay both register traces independently by splitting every prefix into runs. *)
calibration = ReadCalibration[];
check[AssociationQ[calibration],"Bundled oel.calibration.v1 snapshot"];
If[!AssociationQ[calibration],Print[calibration];Exit[1]];
demo = calibration["demo"];
bits = Reverse[IntegerDigits[FromDigits[demo["seed"]],2]];
programActions = Cases[OrbitEvolutionLab`Private`programView[calibration],
    HoldPattern[DynamicModule[vars_, contents_, ___]] :> Module[vars,
      Cases[contents,Button[_,action_,___] :> action, Infinity]], {0}];
check[programActions === {{0,0,1}},"Start, Previous at the beginning, then Next in the register trace"];
registers[{},b_] := {0,0};
registers[p_,b_] := Module[{runs = Split[p]},
  {If[Last[p] === b,Length[Last[runs]],0], Max[0,Length /@ Select[runs,First[#] === b &]]}];
check[And @@ Table[With[{b = If[key === "before",1,0]},
    demo[key]["trace"] === Table[registers[Take[bits,i],b],{i,0,Length[bits]}]],
    {key,{"before","after"}}],"Both register values on every prefix, low bit first"];
check[demo["seed"] === "86" && NestList[tick[321,#]&,86,3] === {86,171,254,171} &&
  Last[registers[bits,1]] === Last[registers[Reverse[IntegerDigits[171,2]],1]] === 2 &&
  Last[registers[bits,0]] === 1 && !First[OrbitEvolutionLab`Private`splitAtSeed[demo,"before"]] &&
  First[OrbitEvolutionLab`Private`splitAtSeed[demo,"after"]],
  "The illustrated seed fails the old premise but meets the edited return test"];
check[And @@ Table[With[{g = OrbitEvolutionLab`Private`registerGrid[demo,i]},
    Head[g] === Grid && Rest /@ g[[1,3;;6]] ===
      Join[Transpose[demo["before"]["trace"]],Transpose[demo["after"]["trace"]]] &&
    !FreeQ[g,(i+2) -> OrbitEvolutionLab`Private`bitFill]],{i,0,Length[bits]}],
    "Every highlighted step displays both original and edited registers"];
check[And @@ Table[With[{v = OrbitEvolutionLab`Private`editFrame[demo,key],p = demo[key]},
    Head[v] === Column && !FreeQ[v,p["verdict"]] && !FreeQ[v,p["cost"]] && !FreeQ[v,p["type"]] &&
    !FreeQ[v,If[key === "before","b1","b0"]] && FreeQ[v,If[key === "before","b0","b1"]]],
    {key,{"before","after"}}],"Typed trees show the edited leaf, both costs and saved verdicts"];
methods = calibration["methods"];
refs = calibration["references"];
typed = Select[methods,#["name"] =!= "Fixed"&];
(* The notebook needs only the two compact summaries. This regression check
   also reads the underlying reports and the frozen plan. *)
report[folder_,name_] := Import[FileNameJoin[{here,"..",folder,name<>".json"}],"RawJSON"];
plan = report["protocol","calibration"];
details = report["examples","references"];
counts = report["examples","counts"]["claim"];
measured = report["examples","slots"];
check[AllTrue[{plan,details,measured},AssociationQ] && ListQ[counts] &&
      AllTrue[counts,OrbitEvolutionLab`Private`decimalQ] &&
      details["environment"] === measured["environment"] && details["demo"] === demo,
  "The records agree on the demonstration and calibration environment"];
check[Length[details["references"]] === Length[refs] &&
  AllTrue[refs,Function[r,With[{source = SelectFirst[details["references"],#["machine"] === r["machine"]&]},
    AssociationQ[source] && KeyTake[source,Keys[r]] === r && source["verdict"] === "verified" &&
    OrbitEvolutionLab`Private`treeCost[source["tree"]] === r["cost"] &&
    FromDigits[r["count"]] === Total[FromDigits /@ Take[counts,r["cost"]+1]]]]],
  "Reference costs and cumulative counts match the raw trees and exact claim totals"];
slots = measured["slots"];
check[Sort[Lookup[methods,"name"]] === Sort[plan["methods"]] &&
    Sort[Lookup[#,{"machine","method"}]& /@ slots] ===
      Sort[Tuples[{IntegerString /@ plan["controls"],plan["methods"]}]] &&
    AllTrue[methods,Function[m,With[{runs = Select[slots,#["method"] === m["name"]&]},
      m["slots"] === Length[runs] && m["tried"] === Total[Lookup[runs,"attempted"]] &&
      m["checked"] === Total[Lookup[runs,"completed"]] &&
      m["solved"] === Count[Lookup[runs,"verdict"],"verified"] &&
      m["cpu_ms"] === Round[Total[Lookup[runs,"cpu_ms"]]]]]],
  "Each method has exactly the planned controls and matches the measured totals"];
evolution = Select[slots,MemberQ[{"Reset","Inherit"},#["method"]]&];
check[calibration["decision"] === If[ContainsAll[Lookup[evolution,"verdict"],{"verified","timeout"}],"go","pause"],
  "The saved decision agrees with the paired development controls"];
check[And @@ Flatten[Table[With[{v = OrbitEvolutionLab`Private`capacityFrame[methods,r,m["name"]]},
    Head[v] === Column && !FreeQ[v,r["machine"]] && !FreeQ[v,r["cost"]] &&
    !FreeQ[v,OrbitEvolutionLab`Private`chunks[r["count"]]] &&
    AllTrue[methods,Function[a,AllTrue[{"name","tried","checked","solved","slots","cpu_ms"},
      !FreeQ[v,a[#]]&]]] &&
    OrbitEvolutionLab`Private`slotsAtRate[r,m] === If[m["checked"] == 0,Infinity,
      Ceiling[(FromDigits[r["count"]] m["slots"])/m["checked"]]]],{r,refs},{m,typed}]],
    "Every reference and typed method shows measured totals and an exact pace calculation"];
check[OrbitEvolutionLab`Private`slotsAtRate[First[refs],<|"checked"->0,"slots"->4|>] === Infinity &&
    OrbitEvolutionLab`Private`slotsAtRate[<|"count"->IntegerString[10^900+1]|>,<|"checked"->3,"slots"->2|>] ===
      Ceiling[2 (10^900+1)/3],"Zero throughput and large integer counts"];
check[!FreeQ[initialView[panels[[4]]],demo["edit"]] && FreeQ[book,demo["edit"]] &&
    !FreeQ[initialView[panels[[5]]],calibration["reason"]] &&
    !FreeQ[initialView[panels[[5]]],ToUpperCase[calibration["decision"]]],
  "Saved controls load the live edit and decision"];

parseCal[text_] := OrbitEvolutionLab`Private`parseCalibration[text];
(* Keep other methods mixed. Only the pooled Reset and Inherit outcomes
   determine whether an otherwise clean run can pass the development gate. *)
decisionCase[d_,reset_,inherit_] := parseCal[ExportString[Join[calibration,<|"decision"->d,
  "methods" -> (Join[#,<|"slots"->4,"tried"->4,"checked"->4,
    "solved"->Switch[#["name"],"Reset",reset,"Inherit",inherit,_,2]|>]& /@ methods)|>],"RawJSON"]];
check[AllTrue[{{"go",4,0},{"pause",4,4},{"pause",0,0}},
    Function[c,With[{record = decisionCase@@c},AssociationQ[record] &&
      !FreeQ[initialView[OrbitEvolutionLab`Private`calibrationView[record]],ToUpperCase[First[c]]]]]],
  "Display GO with pooled wins and misses, PAUSE on either extreme"];
alter[key_,value_] := parseCal[ExportString[Join[calibration,<|key->value|>],"RawJSON"]];
alterDemo[key_,value_] := alter["demo",Join[demo,<|"before"->Join[demo["before"],<|key->value|>]|>]];
alterFirst[ls_,key_,value_] := Prepend[Rest[ls],Join[First[ls],<|key->value|>]];
probe = 0;
badCal = {
  ReadCalibration[FileNameJoin[{here,"missing-calibration.json"}]],parseCal["{"],
  parseCal[StringReplace[ExportString[calibration,"RawJSON"],"\"decision\""->"\"decision\":0,\"decision\""]],
  alter["format","future"],alter["extra",True],alter["decision","proceed"],
  alter["demo",Join[demo,<|"seed"->"009"|>]],
  alterDemo["type","integer"],alterDemo["tree",demo["after"]["tree"]],alterDemo["cost",1],
  alterDemo["tree","probe=1"],alterDemo["verdict","verified"],
  alterDemo["trace",demo["after"]["trace"]],alterDemo["trace",Rest[demo["before"]["trace"]]],
  alter["references",alterFirst[refs,"type","bit"]],
  alter["references",alterFirst[refs,"cost",385]],
  alter["references",alterFirst[refs,"count","0"]],
  alter["references",Rest[refs]],alter["references",alterFirst[refs,"count","-1"]],
  alter["references",alterFirst[refs,"count","02"]],alter["methods",Append[Rest[methods],Last[methods]]],
  alter["methods",alterFirst[methods,"checked",1+First[methods]["tried"]]],
  alter["methods",alterFirst[methods,"slots",0]],alter["methods",alterFirst[methods,"cpu_ms",-1]]};
badCal = Join[badCal,{decisionCase["go",0,0],decisionCase["go",4,4]}];
check[probe === 0 && AllTrue[badCal,Function[f,FailureQ[f] &&
    With[{views = {OrbitEvolutionLab`Private`programView[f],OrbitEvolutionLab`Private`calibrationView[f]}},
      AllTrue[views,!FreeQ[#,"Cannot display calibration"]&] && FreeQ[views,demo["edit"]] &&
      FreeQ[views,calibration["reason"]]]]],
  "Reject malformed M12 records, inconsistent traces and executable text without stale results"];

(* Compare each M13 slot with the public plan and independently replay
   the part of any recorded failure visible to the notebook. *)
discovery = ReadDiscovery[];
check[AssociationQ[discovery],"Bundled oel.discovery.v1 snapshot"];
If[!AssociationQ[discovery],Print[discovery];Exit[1]];
tasks = report["protocol","discovery"];
runs = discovery["slots"];
observed = Lookup[#,{"position","method"}]& /@ runs;
expected = Tuples[{Range[Length[tasks["schedule"]]],tasks["methods"]}];
check[discovery["planned"] === Length[expected] && discovery["seconds"] === tasks["seconds"] &&
  ContainsAll[expected,observed] && DuplicateFreeQ[observed] &&
  If[discovery["decision"] === "stop",Sort[expected] === Sort[observed],True] &&
  AllTrue[runs,Function[r, With[{order = tasks["schedule"][[r["position"]]]},
    Lookup[r,Keys[order]] === Values[order]]]],
  "Discovery slots match the machine, group, cohort, order, seed and method schedule"];
checkpoint = report["examples/m13","checkpoint"];
recordID[r_] := IntegerString[r["position"],10,2]<>"-"<>r["method"];
check[checkpoint["identity"]["plan"] === FileHash[FileNameJoin[{here,"..","protocol","discovery.json"}],
      "SHA256","HexString"] && Sort[recordID /@ runs] === Sort[Keys[checkpoint["slots"]]] &&
    AllTrue[runs,Function[r,With[{f = recordID[r]},
      report["examples/m13",f]["slot"] === r && r["attempted"] === checkpoint["slots"][f]["attempted"]]]],
  "Plan digest and every displayed slot agree with the checkpoint and individual records"];
check[AllTrue[runs,Function[r,With[{xs = FromDigits /@ r["witness"],m = FromDigits[r["machine"]]},
    xs === {} || NestList[tick[m,#]&,First[xs],Length[xs]-1] === xs]]],
  "Independent tick calculation agrees with every displayed failure"];
summary = initialView[panels[[6]]];
proofCount = Length[DeleteDuplicates[Cases[runs,r_ /; r["verdict"] === "verified" :> r["machine"]]]];
check[!FreeQ[summary,discovery["reason"]] && !FreeQ[summary,ToUpperCase[discovery["decision"]]] &&
    !FreeQ[summary,Row[{"Machines proved   ",proofCount}]] && FreeQ[book,discovery["reason"]],
  "Saved panel reads the current decision and counts distinct machines with verified proofs"];
check[AllTrue[runs,Function[r, With[{v = OrbitEvolutionLab`Private`slotFrame[{r},r["method"]]},
    Head[v] === Column && !FreeQ[v,r["method"]] && !FreeQ[v,r["detail"]] &&
    AllTrue[{"attempted","completed","unsupported","refuted","screened","audited","claims"},
      !FreeQ[v,r[#]]&] &&
    (r["witness"] === {} || !FreeQ[v,StringRiffle[r["witness"],"  →  "]])]]],
  "Each slot shows counts, status, method and witness if available"];
check[And @@ Flatten[Table[With[{subset = OrbitEvolutionLab`Private`filterSlots[runs,g,v]},
   subset === Cases[runs,r_ /; r["group"] === g && r["verdict"] === v] &&
   If[subset === {}, FreeQ[OrbitEvolutionLab`Private`taskBrowser[subset],_DynamicModule],
     Head[initialView[OrbitEvolutionLab`Private`taskBrowser[subset]]] === Column]],
   {g,DeleteDuplicates[#["group"]& /@ runs]},{v,{"timeout","exhausted","verified"}}]],
  "Every group and outcome filter displays just its matches or an empty state"];

fromSlots[x_,d_] := OrbitEvolutionLab`Private`parseDiscovery[
  ExportString[Join[discovery,<|"slots"->x,"decision"->d|>],"RawJSON"]];
partial[fields_] := fromSlots[{Join[First[runs],fields]},"incomplete"];
proofFixture = Join[First[runs],<|"checker"->"finite","verdict"->"verified","cpu_ms"->12,
  "overrun_ms"->0,"completed"->1,"attempted"->1,"distinct_trees"->0,"signatures"->0,
  "claims"->1,"refuted"->0,"unsupported"->0,"screened"->0,"audited"->0,
  "method"->"Fixed","score_prefixes"->0,"library_in"->0,"library_out"->0,"imported_uses"->0,
  "weighted"->0,"beyond_window_range"->0,"distinct_beyond"->0,"claim_kinds"-><|"width"->1|>,
  "unsupported_by_reason"-><||>,"edits"-><||>,"outcomes"-><|"verified"->1|>,
  "phases"-><|"checking_ms"->6,"generation_ms"->2,"library_ms"->0,"sample_ms"->0,"production_ms"->3|>,
  "late"->0,"witness"->{}|>];
lateFixture = Join[proofFixture,<|"verdict"->"timeout","cpu_ms"->20012,"overrun_ms"->12,
  "completed"->0,"late"->1,"outcomes"-><|"timeout"->1|>,"checker"->"none"|>];
check[And @@ Table[With[{record = fromSlots[item[[1]],item[[2]]]},
    AssociationQ[record] && With[{panel = initialView[OrbitEvolutionLab`Private`discoveryView[record]]},
      !FreeQ[panel,ToUpperCase[item[[2]]]] && !FreeQ[panel,Row[{"Machines proved   ",item[[3]]}]]]],
    {item,{{{},"incomplete",0},{{proofFixture},"review",1},{{lateFixture},"review",0}}}],
  "Incomplete and paused runs are visible. Late proofs trigger review and earn zero credit"];
badRuns = {ReadDiscovery[FileNameJoin[{here,"missing-discovery.json"}]],
  OrbitEvolutionLab`Private`parseDiscovery["{"],fromSlots[{},"stop"],
  fromSlots[{First[runs],First[runs]},"incomplete"],
  fromSlots[{Join[proofFixture,<|"checker"->"none"|>]},"review"],
  fromSlots[{Join[proofFixture,<|"cpu_ms"->20001,"overrun_ms"->1|>]},"review"],
  partial[<|"seed"->-1|>], partial[<|"method"->"future"|>],partial[<|"machine"->"probe=1"|>],
  partial[<|"group"->"111111"|>],partial[<|"witness"->{"0","12"}|>],partial[<|"cpu_ms"->-1|>],
  partial[<|"phases"-><||>|>],partial[<|"outcomes"-><||>|>],partial[<|"claims"->2^55|>],
  partial[<|"unsupported"->1+First[runs]["completed"]|>]};
check[probe == 0 && AllTrue[badRuns,Function[f,FailureQ[f] &&
    With[{v = OrbitEvolutionLab`Private`discoveryView[f]},
      !FreeQ[v,"Cannot display discovery pass"] && FreeQ[v,discovery["reason"]]]]],
  "Reject mismatched discovery data, duplicate slots and invalid proof credit without stale results"];

(* M14 reads the generated reader from a matching packet. Test every seed
   offered in the notebook, including the empty word for zero. *)
recovery = ReadRediscovery[];
check[AssociationQ[recovery],"Bundled oel.rediscovery.v1 snapshot and packet digests"];
If[!AssociationQ[recovery],Print[recovery];Exit[1]];
controls = recovery["results"];
check[Sort[Lookup[controls,"machine"]] === Sort[{14252,9450,23649,315}] &&
  AllTrue[controls,Function[r,With[{m = r["machine"]},
    FromDigits[Reverse[(2 First[#]+Last[#])& /@ r["rows"]],6] === m &&
    (r["verdict"] === "unresolved" || report["examples/m14",IntegerString[m]]["candidate"]["args"] === r["reader"])]]],
  "Every control agrees with its six rows and its generated reader when present"];
recoveryView = initialView[panels[[9]]];
check[AllTrue[controls,Function[r,!FreeQ[recoveryView,r["machine"]] &&
    !FreeQ[recoveryView,Capitalize[r["verdict"]]] && !FreeQ[recoveryView,r["attempts"]]]] &&
  FreeQ[book,First[controls]["sha256"]],"Control table loads saved results without embedding certificates"];
independentScore[r_,x_] := Module[{a = r["reader"],states,indices,binary,next,bits},
  binary = r["method"] === "binary";
  bits = If[x == 0,{},Reverse[IntegerDigits[x,2]]];
  next = If[binary,First /@ a["rank"],a["next"]];
  states = FoldList[next[[2 #1+#2+1]]&,0,bits];
  indices = 2 Most[states] + bits + 1;
  If[binary,FromDigits[Reverse[(Last /@ a["rank"])[[indices]]],2],
    Total[a["pay"][[indices]]] + a["end"][[1+Last[states]]]]];
displayedCheck[r_,x_] := Module[{d = r["delay"],g = r["gap"],xs,v},
  xs = NestList[tick[r["machine"],#]&,x,d+g];
  v = independentScore[r,#]& /@ xs;
  v === (OrbitEvolutionLab`Private`readerScore[r,#]& /@ xs) &&
    If[r["method"] === "binary", v[[2]] < First[v] || xs[[d+1]] == Last[xs],Last[v] <= First[v]]];
Do[check[AllTrue[Range[0,255],displayedCheck[r,#]&] &&
   AllTrue[{0,19,255},Function[x,With[{p = OrbitEvolutionLab`Private`controlDetail[r,x]},
     Head[p] === Column && !FreeQ[p,independentScore[r,x]] &&
       FreeQ[p,"The recorded reader failed on this seed. Recheck the packet."]]]],
  Row[{"Displayed scores and claim on all 256 slider inputs for ",r["machine"]}]],
  {r,Select[controls,#["verdict"]==="verified"&]}];
rawRecovery = report["examples","rediscovery"];
loadControls[rows_] := OrbitEvolutionLab`Private`parseRediscovery[
  ExportString[Join[rawRecovery,<|"results"->rows|>],"RawJSON"],FileNameJoin[{here,"..","examples"}]];
control = First[rawRecovery["results"]];
unsolved = Join[KeyDrop[control,{"file","sha256","nodes"}],
  <|"method"->"none","verdict"->"unresolved","states"->0,"delay"->0,"gap"->0,
    "attempts"->2,"submitted"->0,"counts"-><|
      "binary"-><|"attempts"->1,"submitted"->0,"refuted"->0,"unsupported"->0,"verified"->0|>,
      "priced"-><|"attempts"->1,"submitted"->0,"unsupported"->0,"verified"->0,"dominated"->1,
        "sample_lp"->0,"sample_infeasible"->0,"fallback_lp"->0,"fallback_no_fit"->0|>|>|>];
incomplete = loadControls[{unsolved}];
check[AssociationQ[incomplete] && With[{panel = initialView[OrbitEvolutionLab`Private`rediscoveryView[incomplete]]},
    !FreeQ[panel,"Unresolved"] && !FreeQ[panel,"Missing"] && FreeQ[panel,"Verified"]],
  "Unresolved controls are distinct from missing entries"];
broken = {ReadRediscovery[FileNameJoin[{here,"missing-controls.json"}]],loadControls[{control,control}],
  loadControls[{Join[control,<|"file"->"../other.json"|>]}],
  loadControls[{Join[control,<|"sha256"->StringRepeat["f",64]|>]}],
  loadControls[{Join[control,<|"rows"->Reverse[control["rows"]]|>]}],
  loadControls[{Join[control,<|"states"->control["states"]+1|>]}],
  loadControls[{Join[control,<|"machine"->"probe=1"|>]}],
  loadControls[{Join[control,<|"attempts"->-1|>]}]};
check[probe == 0 && AllTrue[broken,Function[f,FailureQ[f] &&
    !FreeQ[OrbitEvolutionLab`Private`rediscoveryView[f],"Cannot display rediscovery"]]],
  "Reject corrupted or substituted packets and mismatched rows without evaluating submitted data"];

args = Join[$ScriptCommandLine,$CommandLine];
If[MemberQ[args,"--frontend"],
  snapshots = initialView /@ Rest[panels];
  snapshots = Append[snapshots,OrbitEvolutionLab`Private`exampleFrame[17169,2,True]];
  Do[
    pic = UsingFrontEnd[Rasterize[snapshots[[i]], "Image", LightDark -> "Light", ImageResolution -> 96]];
    check[ImageQ[pic] && First[ImageDimensions[pic]] > 500,Row[{"Rendered panel ",i}]];
    If[ImageQ[pic] && MemberQ[args,"--preview"],
      Export[FileNameJoin[{here,"preview-"<>ToString[i]<>".png"}],pic]];
    If[ImageQ[pic] && i == 2 && MemberQ[args,"--review-preview"],
      Export[FileNameJoin[{here,"review.png"}],pic]];
    If[ImageQ[pic] && i == 5 && MemberQ[args,"--discovery-preview"],
      Export[FileNameJoin[{here,"discovery.png"}],pic]];
    If[ImageQ[pic] && i == 7 && MemberQ[args,"--trial-preview"],
      Export[FileNameJoin[{here,"trial.png"}],pic]];
    If[ImageQ[pic] && i == 8 && MemberQ[args,"--rediscovery-preview"],
      Export[FileNameJoin[{here,"rediscovery.png"}],pic]];
    If[ImageQ[pic] && MemberQ[{3,4},i] && MemberQ[args,"--calibration-preview"],
      Export[FileNameJoin[{here,If[i == 3,"trace.png","capacity.png"]}],pic]],
    {i,Length[snapshots]}]];
If[failed > 0, Exit[1]];
Print["PASS  Orbit Evolution Lab notebook"];
