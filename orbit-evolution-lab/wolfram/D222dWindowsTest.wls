(* Replay both actual notebook inputs while the kernel is elsewhere. *)
testHere=DirectoryName[ExpandFileName[$InputFileName]];
SetDirectory[$TemporaryDirectory];
nb=Get[FileNameJoin[{testHere,"D222dWindows.nb"}]];
cells=Cases[nb,Cell[BoxData[b_],"Input",___]:>ToExpression[b,StandardForm,HoldComplete],Infinity];
If[Head[nb]=!=Notebook || Length[cells]=!=2,Exit[1]];
ReleaseHold[First[cells]/.HoldPattern[NotebookDirectory[]]:>testHere];
viewer=ReleaseHold[Last[cells]];
Begin["OrbitEvolutionLab`D222dWindows`Private`"];
check[q_,s_] := If[!TrueQ[q],Print["Failed    ",s];Exit[1]];
SetAttributes[renders,HoldFirst];
renders[q_] := Check[With[{a=q},Head[a]===Column && Head[ToBoxes[a,StandardForm]]===TagBox],False];
check[Head[viewer]===DynamicModule && Head[ToBoxes[viewer,StandardForm]]===DynamicModuleBox &&
  D222dWindowsData[reportFile<>".missing"]===$Failed &&
  D222dWindowsData[FileNameJoin[{testHere,"D222dWindows.wl"}]]===$Failed &&
  renders[D222dWindowsView[reportFile<>".missing"]],"notebook cells and missing or corrupt data"];
cs=D222dWindowsData[];
check[Keys[cs]===ids && Total[Length[#["readers"]]& /@ Values[cs]]===1374,"reader inventory"];
check[seed["0"]===0 && seed["2+1"]===$Failed && seed["-1"]===$Failed &&
  seed[IntegerString[2^256]]===$Failed,"inert input"];
u=First[cs[13814]["readers"]];a=reader[u,unit];
anchor=trace[cs[13814],u,a,8,-1,"1",-1];
check[anchor["first"]===23 && limits[anchor["ps"],1,8]==={30,31,31} &&
  limits[anchor["ps"],23,8]==={31,31,32} && Last[anchor["ps"]]===33,"worked example"];
check[firstMiss[ConstantArray[1,9],8]===-1 && firstMiss[{4,2,4,5},2]===1,"ties and first failure"];

body=FirstCase[viewer,HoldPattern[Dynamic[z_Module,___]]:>HoldComplete[z],$Failed,Infinity];
controls=Cases[viewer,HoldPattern[Dynamic[z_If,___]]:>HoldComplete[z],Infinity];
show[t_,id_:13814,k_:1,part_:body,m0_:8,fees_:unit,w_:0,seedText_:"1",j_:-1,tick_:0] :=
  Block[{tab=t,code=id,idx=k,m=m0,costs=fees,which=w,start=seedText,pos=j,at=tick,sample=1,slot=0},ReleaseHold[part]];
actions[obj_] := Cases[obj,HoldPattern[Button[_,act_,___]]:>HoldComplete[act],Infinity];
click[act_] := Block[{tab="",code=13814,idx=1,m=8,costs=unit,which=1,pos=-1,at=0,sample=1},ReleaseHold[act];{tab,code,idx,which,pos,at,costs}];
check[Length[controls]===3 && body=!=$Failed && renders[show["Coverage"]],"navigation"];
openIDs=Flatten[Position[Lookup[cs[13820]["readers"],"status"],"open"]]-1;
check[openIDs==={106,115,142} && (click /@ Take[actions[show["Coverage"]],{7,9}])[[All,3]]===openIDs+1,
  "links to three open readers"];
Do[With[{r=cs[13820]["readers"][[k+1]]},With[{fee=fitCosts[r["candidate"]],c=cs[13820]},
  check[Length[r["controls"]]===15 && renders[show["Certificate",13820,k+1,body,8,fee]] &&
    renders[show["Prices",13820,k+1,body,8,fee]],{k,"saved prices and controls"}];
  With[{a1=reader[r,fee],acts=Take[actions[show["Certificate",13820,k+1,body,8,fee]],15]},
    check[pick[c["rows"],r,a1]===0,{k,"saved fit passes its recorded samples"}];
    Do[With[{d=r["controls"][[i]]},
      check[Block[{tab="",m=0,which=0,pos=-1,at=1,start=""},ReleaseHold[acts[[i]]];
        tab==="Window" && which===-2 && pos===0 && m===d["m"] &&
        MemberQ[d["xs"],seed[start]] && With[{ps=price[a1,#]& /@ orbit[c["rows"],seed[start],m]},
          Last[ps]>If[d["direct"],First[ps],Max[Most[ps]]]]],{k,i,"control link"}]],{i,15}]]]],{k,openIDs}];
With[{c=cs[13820],r=cs[13820]["readers"][[107]]},With[{a1=reader[r,fitCosts[r["candidate"]]]},
  check[controlMiss[c,a1,r["controls"][[8]]]===3 && controlMiss[c,a1,Last[r["controls"]]]===4 &&
    (price[a1,#]& /@ orbit[c["rows"],3,8])==={14,26,80,56,74,80,80,21,50} &&
    limits[price[a1,#]& /@ orbit[c["rows"],4,7],0,7]==={62,62,80},"reader 106 examples"]]];
demo=cs[13814]["readers"][[6]];
blocks=values[cs[13814]["rows"],#]& /@ demo["samples"];
link=comparison[blocks,demo,1,0];
check[coverQ[cs[13814],demo] && First[First[blocks]]===34 && Last[blocks[[2]]]===196521 &&
  link["fee"]===0 && link["average"]-link["prior"]==={1,10,0,1} && link["mix"]==={{1,1}} &&
  (click /@ Select[actions[viewer],!FreeQ[#,"Certificate"]&])[[All,{1,2,3}]]==={{"Certificate",13814,6}} &&
  First[click /@ actions[show["Certificate",13814,6]]][[{1,4}]]==={"Window",2},
  "linked endpoints and navigation"];
check[!coverQ[cs[13814],Join[demo,<|"links"->ReplacePart[demo["links"],{1,1}->{{0,1}}]|>]],
  "a broken cross-sample link cannot certify a cover"];
check[(click /@ Take[actions[show["Coverage"]],-3])[[All,{1,3}]]==={{"Prices",1},{"Prices",2},{"Prices",14}},
  "jump to first reader of each size"];
windowActions=actions[show["Window",13814,1,body,8,unit,-1]];
check[(click /@ Take[windowActions,{6,8}])[[All,{1,6}]]===
  {{"Read bits",23},{"Read bits",23},{"Read bits",31}},"bit view navigation"];
check[Length[windowActions]===32 && Block[{m=1,pos=0},ReleaseHold[windowActions[[16]]];
  {m,pos}==={8,1} && (ReleaseHold[windowActions[[24]]];{m,pos}==={8,23})],
  "same-horizon direct and combined links"];
check[Last[click[actions[show["Prices"]][[2]]]]===accent &&
  First[click[Last[actions[show["Prices",13814,1,body,8,unit,-1]]]]] === "Window","presets and replay"];
setters=Cases[show["Prices",13814,14],HoldPattern[PopupMenu[Dynamic[_,f_],___]]:>f,Infinity];
check[Length[setters]===9 && Block[{costs=unit,at=1,pos=1},setters[[4]][7];setters[[9]][2];
    costs==={1,1,7,1,1,1,0,0,2} && at===0 && pos===-1],"charges before the move, fee after the final digit"];
check[renders[show["Window",13814,1,body,1,unit,-2,"1+1"]] &&
  renders[show["Read bits",13814,1,body,8,scaled,-2,"0"]],"custom input guard and empty word"];
Do[With[{c=cs[id]},
  check[widthFails[c],"width control"];
  check[AllTrue[Select[c["readers"],#["status"]==="cover"&],coverQ[c,#]&],
    {id,"every digit-count cover"}];
  Do[If[MemberQ[{"cover","unsat"},r["status"]],
    check[pick[c["rows"],r,reader[r,scaled]]>0,{id,r["next"],"state charges defeated"}]],
    {r,c["readers"]}];
  Do[With[{r=c["readers"][[k]]},
    Do[check[renders[show[t,id,k,body,8,scaled]],{id,k,t}];
      Do[check[Check[ToBoxes[show[t,id,k,p],StandardForm];True,False],{id,k,t,"controls"}],
        {p,controls}],{t,Rest[tabs]}];
    Do[With[{a1=reader[r,cost]},With[{tr=trace[c,r,a1,8,0,"1",-1]},
      check[AllTrue[{0,First[tr["vs"]],Last[tr["vs"]]},price[a1,#]===Last[Last[ledger[a1,#]]]&],
        {id,k,"transition counts and fee"}];
      If[MemberQ[{"cover","unsat"},r["status"]],
        check[tr["sample"]>0 && Last[tr["ps"]]>Max[Take[tr["ps"],8]] &&
          AllTrue[Range[8],firstMiss[tr["ps"],#]>=0&],{id,k,"failure at every horizon"}]]
      ]],{cost,{unit,accent,scaled}}]
  ],{k,{1,2,14,229}}]
],{id,ids}];
Print["D2.22d passed both notebook inputs, five panels, six width controls and 1,374 reader entries. Replayed all covers, a price violation for each excluded reader and 45 control links."];
End[];
Exit[0];
