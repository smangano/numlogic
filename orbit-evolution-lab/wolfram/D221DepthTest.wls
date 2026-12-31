(* Exercise the notebook's actual input cells away from its own directory. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D221Depth.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D221Depth`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D221DepthData[reportFile<>".missing"]===$Failed && D221DepthData[FileNameJoin[{testHere,"D221Depth.nb"}]]===$Failed &&
  renders[D221DepthView[reportFile<>".missing"]],"notebook and missing/different report"];
d=D221DepthData[];
check[reportQ[d] && !reportQ[ReplacePart[d,{Key["arms"],Key["padded"],Key["fits"],1,Key["gain"]}->2]] &&
  !reportQ[ReplacePart[d,{Key["arms"],Key["finite"],Key["challenges"],1,Key["j"]}->9]] &&
  !reportQ[ReplacePart[d,{Key["block"],Key["map"],1,2}->15]],"report integrity"];
check[seed["0001"]===1 && seed["2"]===2 && AllTrue[{"0","3","4","x","2^5+1","-1","1234567890125"},
    seed[#]===$Failed&],"eligible starts and inert input"];
check[values[d,2]==={0,0,1,0} && read[winner[d,"finite"],"finite",2]==={} &&
  read[winner[d,"padded"],"padded",2]==={{0,"padding",0,1,0,1},{1,"padding",0,0,"stop",0}},"zero tail"];
check[NestList[insert[d["block"],#]&,65,2]==={65,526,4213} && values[d,4213]==={2,4,6,4},
 "worked insertion"];
Do[With[{z=4y+r},With[{q=insert[d["block"],z]},
  check[values[d,q]-values[d,z]==={1,0,3,2} && q===8z+7-r &&
   tick[d["rows"],q]===insert[d["block"],tick[d["rows"],z]],{"insert and tick",z}]]],{r,1,2},{y,0,127}];
check[orbit[d,1037,8]===d["sample"]["firstLargest"] &&
  (depth[d["block"],#]& /@ orbit[d,1037,8])==={0,1,1,2,2,2,3,3,4},"depth growth"];
Do[With[{t=witness[d,m,c]},
  check[ends[t,c["rule"]]===Lookup[c,{"lhs","rhs"}] && c["lhs"]>c["rhs"] &&
    good[c["x"]] && c["x"]<d["sample"]["limit"],{"counterexample",m,c}]],
  {m,modes},{c,d["arms"][m]["challenges"]}];

(* Replay each held navigation callback, including the two transitions that
   must pass an exact integer from one tab into another. *)
body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=FirstCase[viewer,HoldPattern[Dynamic[z_Switch,___]]:>HoldComplete[z],$Failed,Infinity];
entry=FirstCase[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],$Failed,Infinity];
show[t_,m_:"padded",x_:"1037",h_:8,q_:8,p_:body] :=
  Block[{tab=t,mode=m,input=x,n=h,i=q,k=q,a=8,j=8,at=0,rule="window"},ReleaseHold[p]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",input="",n=0,i=8,j=8,at=1},ReleaseHold[act];{tab,input,n,i,at}];
links[obj_] := click /@ actions[obj];
Do[check[renders[show[t,m]] && And@@Table[
    Check[ToBoxes[show[t,m,"1037",8,8,p],StandardForm];True,False],{p,{controls,entry}}],
    {"panel",t,m}],{t,tabs},{m,modes}];
check[First /@ links[show["Search"]]===Rest[tabs],"search buttons"];
check[links[show["Orbit"]]==={{"Bit reader","",0,8,8}} &&
  links[show["Orbit","padded","65",16,13]]==={{"Bit reader","",0,8,13}} &&
  links[show["Challenges"]]==={{"Orbit","349",8,8,0}} &&
  links[show["Challenges","finite"]]==={{"Orbit","446",8,8,0}},"links into traces"];
check[MemberQ[links[show["Orbit","padded","65",8,8,entry]],{"","1037",0,8,0}],"example seed"];
Do[check[renders[show["Orbit","padded","65",n1,p]],{"orbit",n1,p}],{n1,{8,16,32}},{p,{0,n1}}];
Do[check[renders[show["Bit reader",m,x]] && renders[show["Insert W",m,x]],
  {"boundary",m,x}],{m,modes},{x,{"2","65","0","bad","999999999998"}}];
Print["D2.21 passed both notebook cells, five tabs, navigation, 256 insertions and 288 saved counterexamples."];
End[];
Exit[0];
