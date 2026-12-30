(* Evaluate the two local workbook cells from an unrelated working directory.
   No front end, network, Python process or live journal is needed. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb = Get[FileNameJoin[{here,"D2Memory.nb"}]];
If[Head[nb] =!= Notebook, Exit[1]];
cells = Cases[nb, Cell[BoxData[b_],"Input",___] :> ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Length[cells] =!= 2, Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> here];
workbench = ReleaseHold[Last[cells]];
If[Head[workbench] =!= DynamicModule, Print["Notebook load failed."]; Exit[1]];

Begin["OrbitEvolutionLab`D2Memory`Private`"];
check[q_,msg_] := If[!TrueQ[q],Print["Failed   ",msg]; Exit[1]];
d = Import[snapshot,"RawJSON"];
a = d["events"];
report = Import[comparisonPath,"RawJSON"];
check[validQ[d] && Length[a] >= 14 && Head[D2MemoryView[snapshot]] === DynamicModule &&
  Head[D2MemoryView[snapshot,comparisonPath]] === DynamicModule,"sample and supplied paths"];
check[D2MemoryHistory[0] === {} && D2MemoryHistory[3,snapshot] === Take[a,3] &&
  D2MemoryHistory[Length[a]+1] === $Failed && D2MemoryHistory[-1] === $Failed,"prefix bounds"];
check[readData[snapshot<>".missing"] === $Failed && Head[D2MemoryView[snapshot<>".missing"]] === Style,
  "missing file"];
check[!validQ[Append[d,"format" -> "unknown"]] && !validQ[Append[d,"head" -> a[[1]]["id"]]],"version and head"];
stamp = d["replay"]["time"];
check[StringQ[stamp] && validQ[KeyDrop[d,"replay"]] &&
  validQ[KeyDrop[ReplacePart[d,{Key["events"],6} -> KeyDrop[a[[6]],"response"]],"replay"]] &&
  !validQ[Append[d,"replay" -> Null]] && !validQ[Append[d,"replay" -> Append[d["replay"],"head" -> a[[1]]["id"]]]] &&
  !validQ[ReplacePart[d,{Key["replay"],Key["events"],1,Key["id"]} -> a[[3]]["id"]]] &&
  !validQ[ReplacePart[d,{Key["replay"],Key["events"]} -> Rest[d["replay"]["events"]]]],
  "legacy snapshots, mismatched receipts and missing checks"];
bad[i_,k_,v_] := !validQ[ReplacePart[d,{Key["events"],i,Key[k]} -> v]];
check[bad[2,"seq",1] && bad[2,"target",3] && bad[3,"previous",a[[1]]["id"]] &&
  bad[3,"uses",{4}] && bad[3,"alias","missing"] && bad[4,"witness",Null] &&
  bad[5,"status","open"] && bad[6,"parents",{6}] && bad[7,"premises",{3,4}] &&
  bad[10,"witness",<|"seed" -> 1,"orbit" -> {2}|>],"broken links and witnesses"];
response = a[[6]]["response"];
check[response["seq"] === 4 && response["passed"] && matches[a[[6]],"Response","",{}] &&
  bad[6,"response",Append[response,"seq" -> 3]] && bad[6,"response",Append[response,"seq" -> 6]] &&
  bad[6,"response",Append[response,"passed" -> False]] && bad[6,"response",Append[response,"word" -> {True}]],
  "response on the original witness"];
check[protected[Take[a,1]] === {} && protected[Take[a,2]] === {a[[2]]["helper_id"]} &&
  protected[Append[Take[a,2],Append[a[[2]],"kind" -> "release"]]] === {},"protection and release"];
check[later[Take[a,3],3,"uses"] === {} && later[Take[a,6],3,"uses"] === {4,6} &&
  later[a,3,"premises"] === {} && later[Take[a,6],5,"premises"] === {} &&
  later[Take[a,7],5,"premises"] === {7} && later[Take[a,7],4,"parents"] === {6},"three link types"];
check[!First[a[[8]]["helpers"]]["used"] && matches[a[[8]],"saved","PARITY",{}] &&
  matches[a[[10]],"Failed obligation","balance",{}] &&
  matches[First[a],"Protected","",protected[Take[a,2]]],"filters and unused definition"];
check[wordText[{}] === "∅" && wordText[{False,True}] === "01" &&
  term[{"call","Exit",{"int",1}}] === "Exit(1)","word orientation and inert code"];

(* Run the actual dynamic selection body, including its popup and navigation callback. *)
body = FirstCase[workbench,HoldPattern[Dynamic[m_Module,___]] :> HoldComplete[m],$Failed,Infinity];
show[cut_,pick_,mode_,filter_:"All",text_:"",limit_:8] := Block[
  {history = a,total = Length[a],n = cut,selected = pick,tab = mode,scope = filter,q = text,
   receipt = d["replay"],pairs = report,cap = limit},ReleaseHold[body]];
Do[check[Check[Head[show[i,i,mode]] === Column,False],{i,mode}],{i,Length[a]},{mode,Most[tabs]}];
replayLabel = "Lean replay reported   "<>stamp;
check[!FreeQ[show[6,6,"Evidence"],"Recorded as   "] && FreeQ[show[6,6,"Evidence"],replayLabel] &&
  FreeQ[show[6,6,"Provenance"],"Replay receipt"] && !FreeQ[show[Length[a],6,"Provenance"],replayLabel] &&
  FreeQ[show[Length[a],3,"Provenance"],replayLabel] && !FreeQ[show[6,6,"Evidence"],"Response to #4"],
  "reported statuses, responses and dated receipts only for the full export"];
check[Head[show[3,7,"Evidence","proved"]] === Style && Head[show[3,7,"Evidence"]] === Column,
  "empty filter and stale selection"];
check[FreeQ[show[6,5,"Connections"],label[a[[7]]]] && !FreeQ[show[7,5,"Connections"],label[a[[7]]]],
  "no later proof link before event seven"];
check[FreeQ[show[5,4,"Connections"],label[a[[6]]]] && Count[show[6,4,"Connections"],label[a[[6]]],Infinity] >= 2,
  "response and parent links both appear at event six"];
check[FreeQ[show[13,4,"Connections"],label[a[[14]]]] &&
  !FreeQ[show[14,4,"Connections"],label[a[[14]]]] &&
  !FreeQ[show[14,14,"Evidence"],"Passed this check"] &&
  !FreeQ[show[14,14,"Evidence"],"REFUTED"] && !FreeQ[show[14,14,"Evidence"],"∅"],
  "local success followed by a different counterexample"];
action = FirstCase[show[7,7,"Connections","proved","Combine"],
  HoldPattern[Button[_,f_,___]] :> HoldComplete[f],$Failed,Infinity];
check[Block[{selected = 7, scope = "proved", q = "Combine"},
  ReleaseHold[action]; {selected,scope,q} === {5,"All",""}],"follow a proved premise"];
check[comparisonQ[report,d] && !comparisonQ[Append[report,"head" -> a[[1]]["id"]],d] &&
  !comparisonQ[ReplacePart[report,{Key["cases"],1,Key["pairs"],1,Key["seed"]} -> -1],d] &&
  !comparisonQ[ReplacePart[report,{Key["cases"],1,Key["pairs"],1,Key["with_memory"],Key["first"]} -> 0],d],
  "match comparison to this history and seed pairs"];
check[Head[show[Length[a]-1,6,"Comparison"]] === Style &&
  Head[comparisonView[Null,1]] === Style && Head[comparisonView[$Failed,1]] === Style,
  "report hidden from earlier cutoffs and custom history without a matching report"];
Do[check[Check[Head[show[Length[a],6,"Comparison","All","",limit]] === Column,False],
  {"comparison",limit}],{limit,{1,8,report["budget"]}}];
(* Inspect the displayed totals and all four outcome buckets, including a lost
   opportunity when the fresh success falls exactly on the budget boundary. *)
displayCounts[n_] := Module[{grid = FirstCase[show[Length[a],6,"Comparison","All","",n],
    Grid[rows_,___] :> rows,$Failed,Infinity]},
  Rest[grid][[All,{2,3,5,6,7,8}]]];
check[displayCounts[1] === {{16,0,16,0,0,0},{0,0,0,0,0,16}} &&
  displayCounts[8] === {{16,1,15,1,0,0},{1,1,0,1,0,15}} &&
  displayCounts[15] === {{16,4,12,4,0,0},{2,4,0,2,2,12}} &&
  displayCounts[report["budget"]] === ConstantArray[{16,16,0,16,0,0},2],
  "reported totals by attempt limit"];
Print["D2 memory workbook passed. Both cells, five tabs, replay receipts, responses, paired counts and prefix isolation checked."];
End[];
Exit[0];
