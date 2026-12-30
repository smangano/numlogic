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
check[validQ[d] && Length[a] >= 13 && Head[D2MemoryView[snapshot]] === DynamicModule,"sample and supplied path"];
check[D2MemoryHistory[0] === {} && D2MemoryHistory[3,snapshot] === Take[a,3] &&
  D2MemoryHistory[Length[a]+1] === $Failed && D2MemoryHistory[-1] === $Failed,"prefix bounds"];
check[readData[snapshot<>".missing"] === $Failed && Head[D2MemoryView[snapshot<>".missing"]] === Style,
  "missing file"];
check[!validQ[Append[d,"format" -> "unknown"]] && !validQ[Append[d,"head" -> a[[1]]["id"]]],"version and head"];
bad[i_,k_,v_] := !validQ[ReplacePart[d,{Key["events"],i,Key[k]} -> v]];
check[bad[2,"seq",1] && bad[2,"target",3] && bad[3,"previous",a[[1]]["id"]] &&
  bad[3,"uses",{4}] && bad[3,"alias","missing"] && bad[4,"witness",Null] &&
  bad[5,"status","open"] && bad[6,"parents",{6}] && bad[7,"premises",{3,4}] &&
  bad[10,"witness",<|"seed" -> 1,"orbit" -> {2}|>],"broken links and witnesses"];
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
show[cut_,pick_,mode_,filter_:"All",text_:""] := Block[
  {history = a, n = cut, selected = pick, tab = mode, scope = filter, q = text},ReleaseHold[body]];
Do[check[Check[Head[show[i,i,mode]] === Column,False],{i,mode}],{i,Length[a]},{mode,tabs}];
check[Head[show[3,7,"Evidence","proved"]] === Style && Head[show[3,7,"Evidence"]] === Column,
  "empty filter and stale selection"];
check[FreeQ[show[6,5,"Connections"],label[a[[7]]]] && !FreeQ[show[7,5,"Connections"],label[a[[7]]]],
  "no later proof link before event seven"];
action = FirstCase[show[7,7,"Connections","proved","Combine"],
  HoldPattern[Button[_,f_,___]] :> HoldComplete[f],$Failed,Infinity];
check[Block[{selected = 7, scope = "proved", q = "Combine"},
  ReleaseHold[action]; {selected,scope,q} === {5,"All",""}],"follow a proved premise"];
Print["D2 memory workbook passed. Both cells, all four tabs, past views, links and malformed exports checked."];
End[];
Exit[0];
