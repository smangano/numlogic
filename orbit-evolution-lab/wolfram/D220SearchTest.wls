(* Exercise the actual notebook input cells from a different working directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D220Search.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells] /. HoldPattern[NotebookDirectory[]] :> testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D220Search`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D220SearchData[reportFile<>".missing"]===$Failed &&
  D220SearchData[FileNameJoin[{testHere,"D220Search.nb"}]]===$Failed &&
  Head[D220SearchView[reportFile<>".missing"]]===Column,"notebook and missing report"];
d=D220SearchData[];cs=byID[d];m=model[cs];rules=m["counters"];
check[reportQ[d] && machine[cs["no-block"]]===13814 && machine[cs["no-counter"]]===25902 &&
  Length[stat[cs["no-counter"],"blocks"]]===9 && stat[cs["no-counter"],"fits"]===0,"public controls"];
bad[k_,path_,v_] := ReplacePart[d,Join[{Key["cases"],First[FirstPosition[Lookup[d["cases"],"id"],k]]},
  If[StringQ[#],Key[#],#]& /@ path]->v];
check[!reportQ[bad["block",{"result","status"},"proved"]] &&
  !reportQ[bad["counter",{"result","args","blocks",1,"map",1,2},7]] &&
  !reportQ[bad["offset",{"result","args","counter","stop",2},0]] &&
  !reportQ[bad["counter",{"result","args","counter","credits",1,4},-1]] &&
  !reportQ[bad["proof",{"result","coverage"},True]] &&
  !reportQ[bad["proof",{"result","obligations",2,"status"},"closed"]] &&
  !reportQ[bad["no-counter",{"result","trace",1,"fits"},1]],"changes to the report"];

(* Compare the tables to the earlier independent arithmetic description of V,
   W and the defect count from the 40338 example, across the slider range. *)
defects[x_] := Module[{k=Mod[x,2],u=Quotient[x,4],n=0},
  While[u>0,n+=k(1-Mod[u,2]);k=1-k Mod[u,2];u=Quotient[u,2]];n];
Do[With[{x=4y+r},
  vals=points[m,x];
  check[good[vals[[2]]] && vals[[3]]===8x+5r-4 && vals[[4]]===8x+7-r,{"maps",x}];
  Do[With[{z=square[m,x,i]},check[z[[4]]===z[[5]],{"paths",x,i}]],{i,2}];
  counts=defects /@ vals;
  check[scores[rules[[1]],vals]===counts && scores[rules[[2]],vals]===counts+1 &&
    violations[counts]==={},{"score laws",x}]],{r,1,2},{y,0,127}];
check[points[m,65]==={65,162,521,526} && scores[First[rules],points[m,65]]==={4,2,5,4} &&
  square[m,65,1][[4]]===1302 && insert[First[m["maps"]],3]===$Failed &&
  readWord[First[rules],1]==={{},1,0} && readWord[Last[rules],2]==={{},0,1},"worked example and empty word"];
samples=diagnostics[m];
check[Length[samples]===32 && firstFailure[samples,reader[905]]===None &&
  firstFailure[samples,reader[908]]===None && firstFailure[samples,reader[906]][[1,1]]===1 &&
  flip[905,10]===906 && flip[906,9]===908,"toggle example"];
Do[With[{c=reader[j]},check[FromDigits[Join[c["step"],c["pay"],c["stop"]],2]===j-1 &&
  AllTrue[Range[10],flip[flip[j,#],#]===j&],{"counter index",j}]],{j,1024}];

(* Evaluate the held tab bodies and the actions of their navigation buttons. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
show[which_,a_:1,b_:0,p_:1,k_:1,u_:16,v_:1,f_:905,ctl_:"counter",part_:body] :=
  Block[{tab=which,id=ctl,active=a,bit=b,pick=p,edge=k,i=k,y=u,r=v,rule=f},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",id="",active=0,pick=0,edge=0,rule=905},
  ReleaseHold[act];{tab,id,active,pick,edge,rule}];
links[obj_] := click /@ actions[obj];
Do[check[renders[show[z]] &&
  Check[Head[ToBoxes[show[z,1,0,1,1,16,1,905,"counter",controls],StandardForm]]=!=Symbol,False],z],{z,tabs}];
start=links[show["Results"]];
check[AllTrue[Rest[tabs],MemberQ[start,{#,"",0,0,0,905}]&] &&
  AllTrue[DeleteCases[ids,"counter"],MemberQ[start,{"",#,0,0,0,905}]&],"results links"];
Do[check[renders[show["Results",1,0,1,1,16,1,905,k]],{"control",k}],{k,ids}];
Do[With[{out=show["Blocks",1,0,1,k,u,v]},
  check[renders[out] && MemberQ[links[out],{"Counters","",0,k+2,0,905}],{"block",k,u,v}]],
  {k,2},{u,{0,16,127}},{v,2}];
Do[With[{out=show["Counters",a,0,p,1,u,v]},
  check[renders[out] && MemberQ[links[out],{"Try a rule","",0,0,0,rules[[a]]["index"]}] &&
    AllTrue[DeleteCases[Range[4],p],MemberQ[links[out],{"","",0,#,0,905}]&],{"count",a,p,u,v}]],
  {p,4},{a,2},{u,{0,127}},{v,2}];
Do[With[{out=show["Tail checks",a,b,1,k],step=edgeStep[m["rows"],rules[[a]],k,b]},
  check[edgeQ[step] && renders[out] && Last[links[out]]==={"","",0,0,step[[2]],905},
   {"tail step",a,k,b}]],{a,2},{b,0,1},{k,Length[rules[[a]]["credits"]]}];
Do[With[{out=show["Try a rule",1,0,1,1,16,1,n]},
  check[renders[out] && If[MemberQ[{905,908},n],
    Last[links[out]]==={"Counters","",If[n===905,1,2],0,0,905},Length[links[out]]===10],
    {"rule buttons",n}]],{n,{1,905,906,908,1024}}];
check[Take[links[show["Try a rule"]],10][[All,6]]===(flip[905,#]& /@ Range[10]),"each toggle"];
Print["D2.20 passed both notebook cells, all five tabs, 256 guarded inputs, 1,024 rule codes, 24 tail transitions and report integrity checks."];
End[];Exit[0];
