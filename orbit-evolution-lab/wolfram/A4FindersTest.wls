(* Exercise actual notebook input cells, including nested dynamic panels. *)
home=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{home,"A4Finders.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>home];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`A4Finders`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed   ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
data=A4FinderData[];
check[AssociationQ[data] && Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox,"load"];
check[Block[{hashes=<||>},A4FinderData[]===$Failed] && renders[view[$Failed]],"changed archive"];
body=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,TrackedSymbols:>{__}]]:>HoldComplete[z],$Failed,Infinity];
show[label_,a_:1,b_:13820,v_:1,w_:6,num_:85,tick_:64] := Block[{tab=label,j=a,c=b,i=v,t=w,k=num,h=tick,example=b},ReleaseHold[body]];
check[body=!=$Failed && renders[show["Comparison"]] && renders[show["Fixed rule"]],"navigation"];
Do[screen=show["Evidence",idx,code];
  check[renders[screen] && !FreeQ[screen,caseAt[data,idx,code]["stage"]],{"evidence",idx,code}],
  {idx,4},{code,codes}];
Do[check[renders[show["Original finder",1,code,idx]],{"trace",idx,code}],{code,Take[codes,2]},{idx,8}];
Do[Module[{code=z[[1]],t0=z[[2]],n0=z[[3]],want=z[[4]],a},a=widths[code,t0,n0];
   check[Take[a,t0+1]===longPair[code,t0,n0] && a[[t0+1]]===want && a[[1,1]]===1+a[[1,2]] && renders[show["Paired orbits",1,code,1,t0,n0]],
     {"direct orbit",code,t0,n0}]],
   {z,{{13820,2,5,{15,11}},{13820,4,21,{50,43}},{13820,6,85,{178,171}},
     {13820,8,341,{693,683}},{40554,2,6,{16,13}},{40554,4,26,{57,53}},{40554,6,106,{221,213}},
     {40554,8,426,{862,853}}}}];
check[renders[show["Paired orbits",1,13820,1,2,0]] && renders[show["Paired orbits",1,40554,1,8,450]],"slider"];
Do[check[Last[longPair[code,64,pairs[code]]]===If[code===13820,
  {49191317529892137710,49191317529892137643},{61489146912365172117,61489146912365172053}] &&
  renders[show["Exclusion",1,code]] && renders[show["Exclusion",1,code,1,6,85,0]],{"exclusion",code}],{code,Take[codes,2]}];
Print["Verified all tabs, 16 scored cases, 16 original traces, eight paired orbits and both exact exclusions."];
End[];
Exit[0];
