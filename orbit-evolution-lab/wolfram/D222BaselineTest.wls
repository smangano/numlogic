(* Load the actual notebook cells from another directory. Never follow a GitHub link. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D222Baseline.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D222Baseline`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
renders[q_] := Check[Head[q]===Column && Head[ToBoxes[q,StandardForm]]===TagBox,False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D222BaselineData[reportFile<>".missing"]===$Failed && D222BaselineData[reportFile,reportFile]===$Failed &&
  renders[D222BaselineView[reportFile<>".missing"]],"cells and missing or swapped files"];
d=D222BaselineData[];cs=Values[d["cases"]];ids=Keys[d["cases"]];
check[Length[cs]===30 && Length[DeleteDuplicates[Lookup[cs,"family"]]]===13 &&
  Total[Length[#["sites"]]& /@ cs]===54 && Lookup[Counts[Lookup[cs,"kind"]],Keys[kinds]]==={5,4,21},
  "public task list"];
check[seed["000"]===0 && seed["123456789012"]===123456789012 &&
  AllTrue[{"","2+2","-4","1.2","1234567890123","abc"},seed[#]===$Failed&],"inert start input"];
check[Length[events]===29 && DuplicateFreeQ[events] &&
  byTerms[decode[315],{"zero","end:parity=1","end:state=0"},0]===1 &&
  byTerms[decode[315],{"zero","end:parity=1","zero:index=0","one:last=0"},4]===8,
  "zero and written digit conventions"];
check[!readerQ[<|"next"->{0,0},"pay"->{0,1},"end"->{0},"gap"->1|>] &&
  !readerQ[<|"next"->{0,1},"pay"->{1,1},"end"->{0},"gap"->1|>] &&
  !taskQ[ReplacePart[First[cs],{Key["rows"],1}->Missing[]]],"malformed tables"];
Do[
  Do[With[{a=reader[r,k],rows=r["rows"]},
    If[a=!=Null,
      Do[With[{v=trace[rows,a,x,8]},
        check[And@@(#[[3]]<=#[[4]]<=#[[5]]& /@ v),{"price bound",r["code"],k,x}];
        If[ListQ[termsFor[r,k]],
          check[price[a,x]===byTerms[rows,termsFor[r,k],x],{"independent formula",r["code"],x}]]],
        {x,Join[Range[0,31],{68,255,256,999999999999}]}]];
      If[k==="Window",Do[check[AllTrue[widthTrace[rows,x,8,r["window"]],#[[3]]<=#[[5]]&],
        {"window bound",r["code"],x}],{x,{0,1,68,255,999999999999}}]]],
    {k,available[r]}];
  Do[check[exclusionQ[r["rows"],e] &&
    !exclusionQ[r["rows"],Append[e,"widthGain"->0]],{"exclusion witness",r["code"],e["gap"]}],{e,r["exclusions"]}],
  {r,cs}];

body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],Infinity];
show[t_,id_:315,k_:"Enumeration",x_:"68",b_:1,part_:body,f_:"all"] :=
  Block[{tab=t,filter=f,code=id,key=k,input=x,n=8,j=1,g=b,term="end:parity=1"},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=0,input="",key="",j=-1,g=1},ReleaseHold[act];{tab,code,input,key,j}];
check[Length[controls]===2 && body=!=$Failed,"held controls and body"];
Do[check[And@@Table[Check[ToBoxes[show[t,315,"Enumeration","68",1,p],StandardForm];True,False],
  {p,controls}],{"controls",t}],{t,tabs}];
Do[check[renders[show["Coverage",315,"Enumeration","68",1,body,f]],{"filter",f}],
  {f,Join[{"all","remaining","review"},Keys[kinds]]}];
check[Lookup[Select[cs,remaining],"code"]==={9450,14235,14252} &&
  countRows[cs,d["budgets"]][[All,2]]==={10,10,13,0}, "remaining and coverage"];
check[click[First[actions[show["Coverage"]]]]==={"Task",315,"","Enumeration",0},"source navigation"];
Do[
  With[{id=r["code"]},
    check[renders[show["Task",id]] && Length[Cases[show["Task",id],_Hyperlink,Infinity]]===Length[r["sites"]],
      {"task and GitHub links",id}];
    Do[check[renders[show["Exclusions",id,"Enumeration","0",b]],{"exclusions",id,b}],{b,2}];
    Do[check[renders[show["Orbit",id,k,"68"]] && renders[show["Read bits",id,k,"0"]] &&
      renders[show["Read bits",id,k,"999999999999"]],{"price methods",id,k}],{k,available[r]}]],
  {r,cs}];
check[First[click[First[actions[show["Orbit"]]]]]==="Read bits" && renders[show["Orbit",315,"Width only","bad"]],
  "orbit links and input errors"];
e2=Last[d["cases"][40338]["exclusions"]];
check[e2["weights"]==={{10,1},{14,1}} && e2["widthGain"]===2 &&
  (First[click[#]]& /@ actions[show["Exclusions",40338,"Enumeration","0",2]])==={"Orbit","Orbit"},
  "40338 two-stride witness and navigation"];
check[Lookup[Select[cs,#["fixed"]=!=Null&],"code"]==={9450,14235,14252} &&
  Lookup[Select[cs,#["memory"]=!=Null&],"code"]==={2469,9450,10134,14235,14252} &&
  which[d["cases"][10134],"Enumeration"]==="Four states" &&
  which[d["cases"][9450],"Enumeration"]==="Review formula","distinct review results"];
Print[StringTemplate["D2.22a passed both notebook cells, five panels, `` tasks and `` exclusion certificates."][Length[cs],
  Total[Length[#["exclusions"]]& /@ cs]]];
End[];
Exit[0];
