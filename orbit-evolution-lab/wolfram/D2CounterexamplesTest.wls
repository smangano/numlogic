(* Evaluate the saved notebook cells away from the repository. Only the
   local package and JSON are needed. No Python, network or Lean calls. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb = Get[FileNameJoin[{here,"D2Counterexamples.nb"}]];
If[Head[nb] =!= Notebook,Exit[1]];
cells = Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Length[cells] =!= 2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> here];
workbench = ReleaseHold[Last[cells]];
If[Head[workbench] =!= DynamicModule,Print["Notebook load failed."];Exit[1]];

Begin["OrbitEvolutionLab`D2Counterexamples`Private`"];
check[q_,msg_] := If[!TrueQ[q],Print["Failed   ",msg];Exit[1]];
d = D2CounterexamplesData[];
c = d["claims"]; a = d["arms"];
streams = AssociationThread[Lookup[a,"method"],Lookup[a,"rows"]];
count = Length[c];
check[validQ[d] && count === 36 && D2CounterexamplesData[snapshot] === d &&
  Head[D2CounterexamplesView[snapshot]] === DynamicModule,"bundled and custom paths"];
check[D2CounterexamplesData[snapshot<>".missing"] === $Failed &&
  Head[D2CounterexamplesView[snapshot<>".missing"]] === Style,"missing report"];
check[wordText[{}] === "ε" && wordText[{False}] === "0" && wordText[{False,True,False}] === "010" &&
  trace[{1,2,0,1},{False,True,False}] === {1,2,5,10},"input order, zero and empty word"];
check[Head[traceView[First[c],""]] === Column && Head[traceView[First[c],"001"]] === Column &&
  Head[traceView[First[c],"Exit[]"]] === Style &&
  Head[traceView[First[c],StringRepeat["1",65]]] === Style,"literal bit field"];
transfer = firstTransfer[c,streams,count];
check[AssociationQ[transfer],"cross-expression transfer"];
target = transfer["seq"]; source = transfer["source"]; w = transfer["word"];
check[1 <= source < target && streams["shared"][[source]]["status"] === "refuted" &&
  streams["shared"][[source]]["word"] === w && c[[source]]["pair"] =!= c[[target]]["pair"] &&
  failsQ[c[[source]],w] && failsQ[c[[target]],w] &&
  firstTransfer[c,streams,target-1] === None,"reuse only after a confirmed refutation"];
ix = First[FirstPosition[Lookup[a,"method"],"shared"]];
bad[key_,v_] := !validQ[ReplacePart[d,{Key["arms"],ix,Key["rows"],target,Key[key]} -> v]];
check[bad["source",target] && bad["source",Null] && bad["word",{0}] &&
  bad["tests",0] && bad["left",transfer["left"]+1] && bad["lean_us",1],"stale link, word, counts or arithmetic"];
check[!validQ[ReplacePart[d,Table[{Key["arms"],5,Key["rows"],1,Key[k]} -> Null,
  {k,{"word","left","right"}}]]],"withheld counterexamples still need their word"];
check[!validQ[Append[d,"format" -> "unrecognized"]] &&
  !validQ[ReplacePart[d,{Key["arms"],ix,Key["summary"],Key["cross"]} -> 0]] &&
  !validQ[ReplacePart[d,{Key["claims"],target,Key["op"]} -> "other"]] &&
  !validQ[ReplacePart[d,{Key["claims"],target,Key["left"],1} -> 12345]] &&
  !validQ[ReplacePart[d,{Key["claims"],target,Key["pair"]} -> c[[source]]["pair"]]],
  "wrong version, totals, comparison, update or pair"];
body = FirstCase[workbench,HoldPattern[Dynamic[m_Module,___]] :> HoldComplete[m],$Failed,Infinity];
show[n0_,i_,mode_,policy_:"shared"] := Block[
  {history=c,arms=streams,n=n0,total=count,selected=i,word="",tab=mode,method=policy},ReleaseHold[body]];
Do[check[Check[Head[show[cut,cut,t]] === Column,False],{cut,t}],
  {cut,{1,source,target,count}},{t,tabs}];
check[Head[show[count,1,"Word ledger","same"]] === Column &&
  !FreeQ[show[count,target,"Claim"],"Filtered"] &&
  !FreeQ[traceView[c[[target]],digits[w]],"This word is a counterexample."],"inspect the transfer"];
getRows[cut_] := Rest[FirstCase[show[cut,1,"Overview"],Grid[r_,___] :> r,$Failed,Infinity]];
check[getRows[count][[All,{2,3,4,6,7}]] === Table[
    With[{s=arm["summary"]},Append[Lookup[s,{"tests","screened","lean_calls","refuted"}],Length[s["proofs"]]]],
    {arm,a}] && Total[getRows[1][[All,4]]] <= Length[a],"displayed totals and first prefix"];
diagnostic = shortest[c,streams["shared"]];analysis = d["analysis"];
check[diagnostic["tests"] === analysis["shortest_tests"] && diagnostic["hits"] === analysis["shortest_hits"] &&
  Lookup[Select[streams["shared"],bothChanged[c,#]&],"seq",{}] === analysis["both_changed"],
  "independent shortest-word diagnostic and transfers changing both expressions"];
filterRows = Rest[FirstCase[show[count,1,"Filters"],Grid[r_,___] :> r,$Failed,Infinity]];
check[filterRows[[All,2;;4]] ===
  Table[Length /@ Lookup[analysis["contrasts"][id],{"shared_only","both","control_only"}],
  {id,{"same","fixed","shortest"}}],"paired filter counts"];
groups = Rest[First[transferTable[c,streams["shared"],Identity]]];
check[Map[Count[#, _Button, Infinity]&,groups[[All,2;;3]],{2}] === {{9,0},{9,0},{2,7}} &&
  values[c[[11]],{False,False,False}] === {3,1} && values[c[[2]],{False,False,False}] === {3,2} &&
  streams["shared"][[11]]["source"] === 2 && streams["shared"][[22]]["source"] === 6,
  "starting values versus actual updates in worked examples"];
(* Exercise the callback for an earlier witness. *)
sourceAction = FirstCase[show[count,target,"Claim"],
  HoldPattern[Button[Style[label_String,___],f_,___]] /; label === "#"<>ToString[source] :> HoldComplete[f],
  $Failed,Infinity];
check[Block[{arms=streams,selected=target,word="",tab="Word ledger"},
   ReleaseHold[sourceAction]; {selected,word,tab} === {source,digits[w],"Claim"}],
   "follow a source and load the same word"];
(* #11 has two different witnesses. Its own same-pair ledger uses 00. *)
pairAction = FirstCase[show[count,19,"Claim"],
  HoldPattern[Button[Style["#11",___],f_,___]] :> HoldComplete[f],$Failed,Infinity];
check[Block[{arms=streams,selected=19,word="",tab="Claim"},
   ReleaseHold[pairAction]; {selected,word,tab} === {11,"00","Claim"}],
   "follow the selected method’s witness when methods disagree"];
Print["D2 counterexample workbook passed. Both cells, all five methods, transfer links, input traces and display totals checked."];
End[];Exit[0];
