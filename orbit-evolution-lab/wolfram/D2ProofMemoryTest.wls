(* The notebook can be opened from any working directory without a live Lean
   or Python process. Exercise the actual initialization and display cells. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb = Get[FileNameJoin[{here,"D2ProofMemory.nb"}]];
cells = Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb] =!= Notebook || Length[cells] =!= 2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> here];
workbench = ReleaseHold[Last[cells]];
If[Head[workbench] =!= DynamicModule,Print["Notebook load failed."];Exit[1]];

Begin["OrbitEvolutionLab`D2ProofMemory`Private`"];
check[q_,msg_] := If[!TrueQ[q],Print["Failed   ",msg];Exit[1]];
d = D2ProofMemoryData[]; c = d["claims"]; a = d["arms"];
streams = AssociationThread[Lookup[a,"method"],Lookup[a,"rows"]];
check[validQ[d] && Length[c] === 36 && D2ProofMemoryData[snapshot] === d &&
  D2ProofMemoryData[snapshot<>".missing"] === $Failed &&
  Head[D2ProofMemoryView[snapshot<>".missing"]] === Style,"valid and missing file"];
bad[m_,i_,key_,value_] := !validQ[ReplacePart[d,{Key["arms"],m,Key["rows"],i,Key[key]} -> value]];
check[bad[3,7,"source",8] && bad[3,7,"closed",7] && bad[2,7,"source",12] &&
  bad[1,1,"word",{False}] && bad[1,4,"closed",True] && bad[1,4,"initial","open"] &&
  !validQ[ReplacePart[d,{Key["claims"],7,Key["right"],1} -> 2]] &&
  !validQ[ReplacePart[d,{Key["arms"],3,Key["summary"],Key["open"]} -> {7}]],
  "wrong premise, date, policy, word, register, status or summary"];
check[digits[{}] === "ε" && digits[{False,False}] === "00" &&
  trace[c[[2]],{False,False,False}] === {{0,2},{1,2},{2,2},{3,2}},"empty and nonempty inputs"];
body=FirstCase[workbench,HoldPattern[Dynamic[m_Module,___]] :> HoldComplete[m],$Failed,Infinity];
show[cut_,i_,t_] := Block[{history=c,arms=streams,n=cut,total=Length[c],selected=i,tab=t},ReleaseHold[body]];
Do[check[Check[Head[show[cut,cut,t]] === Column,False],{cut,t}],
  {cut,{1,7,11,12,13,36}},{t,{"Comparison","Queue","Claim"}}];
Do[With[{p=prefix[streams,k]},
  check[AllTrue[Flatten[Values[p]],Function[r,AllTrue[Lookup[r,{"closed","source"}],# === Null || # <= k &]]],
    {"future dependency",k}];
  check[AllTrue[Cases[show[k,1,"Queue"],HoldPattern[Button[Style[label_String,___],___]] :> label,Infinity],
    MemberQ[Table["#"<>ToString[j],{j,k}],#]&],{"future link",k}]],{k,Length[c]}];
getRows[cut_] := Rest[FirstCase[show[cut,1,"Comparison"],Grid[r_,___] :> r,$Failed,Infinity]];
check[getRows[36][[All,{2,3,4,6,7}]] === {{6,0,6,24,6},{6,3,9,24,3},{6,6,12,24,0}},
  "displayed three-way comparison"];
check[FreeQ[show[11,7,"Claim"],"#12"] && !FreeQ[show[12,7,"Claim"],"#12"] &&
  FreeQ[show[11,7,"Claim"],"Int.le_of_lt"] && !FreeQ[show[12,7,"Claim"],"Int.le_of_lt"] &&
  Count[show[13,13,"Claim"],"Earlier proof",Infinity] === 2,"revisit versus lookup"];
sourceAction=FirstCase[show[12,7,"Claim"],HoldPattern[Button[Style["#12",___],f_,___]] :> HoldComplete[f],
  $Failed,Infinity];
arrivalAction=FirstCase[show[36,1,"Queue"],HoldPattern[Button["At arrival",f_,___]] :> HoldComplete[f],
  $Failed,Infinity];
check[Block[{n=12,selected=7,tab="Claim"},ReleaseHold[sourceAction];{selected,n,tab} === {12,12,"Claim"}] &&
  Block[{n=36,selected=1,tab="Queue"},ReleaseHold[arrivalAction];{selected,n,tab} === {7,7,"Claim"}],
  "follow a proof and rewind to a goal"];
u=D2StrengtheningData[];
check[autoValidQ[u] && matched[d,u] && D2StrengtheningData[second] === u &&
  D2StrengtheningData[second<>".missing"] === $Failed &&
  Head[D2ProofMemoryView[snapshot,second<>".missing"]] === DynamicModule &&
  !matched[d,Append[u,"plan_id" -> "other"]],"automatic report is separate and compatible"];
badAuto[m_,i_,field_,v_] := !autoValidQ[ReplacePart[u,{Key["arms"],m,Key["rows"],i,Key[field]} -> v]];
check[badAuto[1,1,"word",{}] && badAuto[1,2,"selected","eq"] && badAuto[1,2,"step",Null] &&
  badAuto[2,2,"step",u["arms"][[1]]["rows"][[2]]["step"]] &&
  !autoValidQ[ReplacePart[u,{Key["arms"],1,Key["rows"],2,Key["step"],Key["bit"]} -> True]] &&
  !autoValidQ[ReplacePart[u,{Key["arms"],2,Key["rows"],2,Key["candidates"],1,Key["outcome"]} -> "state"]] &&
  !autoValidQ[ReplacePart[u,{Key["arms"],1,Key["summary"],Key["attempts"]} -> 0]],
  "word trace, bad-state arithmetic, method, candidate and counts"];
autoShow[j_] := Block[{isolated=u,goal=j},show[1,1,"Strengthening"]];
controls=FirstCase[workbench,HoldPattern[Dynamic[x_If,___]] :> HoldComplete[x],$Failed,Infinity];
check[Block[{tab="Strengthening",isolated=u},FreeQ[ReleaseHold[controls],_Slider] &&
  !FreeQ[ReleaseHold[controls],2 -> "#7"]] &&
  Block[{tab="Queue",total=36},!FreeQ[ReleaseHold[controls],_Slider] &&
  FreeQ[ReleaseHold[controls],_PopupMenu]],"independent selector and chronological slider"];
Do[check[Check[Head[autoShow[j]] === Column,False],{"isolated goal",j}],{j,Length[u["claims"]]}];
check[!FreeQ[autoShow[2],"The starting values alone rule out equality."] &&
  !FreeQ[autoShow[2],"Admits the bad state"] && !FreeQ[autoShow[2],"Fails at the start"] &&
  FreeQ[autoShow[1],"Admits the bad state"] && !FreeQ[autoShow[1],"000"] &&
  Rest[FirstCase[autoShow[2],Grid[r_,___] :> r,$Failed,Infinity]][[All,2;;6]] ===
    {{6,6,0,12,6},{6,6,0,12,6}},"both methods, state versus word and totals"];
gapCalculation=FirstCase[autoShow[2],HoldPattern[Dynamic[x_gapTable,___]] :> HoldComplete[x],$Failed,Infinity];
check[Block[{g=0},Rest[First[ReleaseHold[gapCalculation]]][[All,4]] === {-1,1}] &&
  Block[{g=1},Rest[First[ReleaseHold[gapCalculation]]][[All,4]] === {1,3}] &&
  Rest[First[gapTable[c[[16]],0]]][[All,4]] === {1,-1},"change the gap and the preferred digit"];
Print["D2 proof memory workbook passed. Both cells, all prefixes, queue chronology, proof links and isolated goals checked."];
End[];Exit[0];
