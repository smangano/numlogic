(* D2.22d. Read only the pinned public data. The price editor and trace
   viewer recompute the examples locally. They never call a solver. *)
BeginPackage["OrbitEvolutionLab`D222dWindows`"];
D222dWindowsData::usage="D222dWindowsData[] verifies the six saved public tables and their width examples.";
D222dWindowsView::usage="D222dWindowsView[] explores sliding price bounds for the six public scanners.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D222Baseline.wl"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
seed=OrbitEvolutionLab`D28Clocks`Private`seedValue;
short=OrbitEvolutionLab`D28Clocks`Private`short;
ledger=OrbitEvolutionLab`D213Ingredients`Private`ledger;
width=OrbitEvolutionLab`D222Baseline`Private`width;
orbit=OrbitEvolutionLab`D222Baseline`Private`orbit;
pinnedQ=OrbitEvolutionLab`D222Baseline`Private`pinnedQ;
viewport=OrbitEvolutionLab`D222Baseline`Private`viewport;
table=OrbitEvolutionLab`D24Evolution`Private`table;
title=OrbitEvolutionLab`D24Evolution`Private`title;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
note=OrbitEvolutionLab`D24Evolution`Private`note;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;

reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d222d","report.json"}]];
reportSHA="bed3ab751386c5177f213698d0308cd1824fb5e0cee5bee2df582a0096312aff";
ids={5022,13814,13820,28935,40338,40554};
tabs={"Coverage","Prices","Window","Read bits","Certificate"};
outcomes={"cover","unsat","open","verified"};
names={"Cover","Unsat","Open","Verified"};
states[r_] := Quotient[Length[r["next"]],2];
pairQ[p_] := MatchQ[p,{_Integer,_Integer}] && 0<=First[p]<2^256 && 8<=Last[p]<=128;
fitQ[Null,_] := True;
fitQ[a_,n_] := AssociationQ[a] && Length[a["pay"]]===2 n && Length[a["end"]]===n &&
  VectorQ[a["pay"],IntegerQ[#] && #>0&] && VectorQ[a["end"],IntegerQ[#] && #>=0&];
fitCosts[a_] := Join[PadRight[a["pay"],6,1],PadRight[a["end"],3]];
linkQ[z_,n_] := MatchQ[z,{{_Integer,_Integer}..}] && AllTrue[z,0<=First[#]<n && Last[#]>0&];
(* States are named in order of discovery, trying 0 before 1. *)
canonicalQ[dest_] := Module[{seen=1},
  Do[If[i>2 seen || dest[[i]]>seen,Return[False]];If[dest[[i]]===seen,seen++],{i,Length[dest]}];
  Length[dest]===2 seen];
controlsQ[r_] := With[{cs=Lookup[r,"controls",{}]},
  ListQ[cs] && AllTrue[cs,Function[d,BooleanQ[d["direct"]] && MemberQ[Range[8],d["m"]] &&
    MatchQ[d["xs"],{__Integer}] && Min[d["xs"]]>=0 && Max[d["xs"]]<2^256]]];
readerQ[r_] := With[{n=states[r],s=r["samples"],ls=r["links"]},
  1<=n<=3 && Length[r["next"]]===2 n && VectorQ[r["next"],IntegerQ[#] && 0<=#<n&] &&
  canonicalQ[r["next"]] && MemberQ[outcomes,r["status"]] && fitQ[r["candidate"],n] && controlsQ[r] && ListQ[s] && AllTrue[s,pairQ] &&
  If[r["status"]==="cover",s=!={} && Length[ls]===Length[s] &&
    AllTrue[ls,Function[l,Length[l]===8 && AllTrue[l,linkQ[#,Length[s]]&]]],ls==={}]];
widthFails[r_] := With[{p=r["width"]},pairQ[p] &&
  With[{ws=width /@ orbit[r["rows"],First[p],Last[p]]},Last[ws]>Max[8,Take[ws,8]]]];
validQ[d_] := AssociationQ[d] && d["depth"]===8 && MatchQ[d["cases"],{__Association}] &&
  Lookup[d["cases"],"code"]===ids && AllTrue[d["cases"],Function[r,With[{u=r["readers"]},
    decode[r["code"]]===r["rows"] && widthFails[r] && Length[u]===229 &&
    DuplicateFreeQ[Lookup[u,"next"]] && Counts[states /@ u]===<|1->1,2->12,3->216|> &&
    AllTrue[u,readerQ]]]];
D222dWindowsData[path_String:reportFile] := Quiet[Check[If[!pinnedQ[path,reportSHA],$Failed,
  With[{d=Import[path,"RawJSON"]},If[TrueQ[validQ[d]],AssociationThread[ids,d["cases"]],$Failed]]],$Failed]];

(* Canonical binary digits run from low to high. The reader pays one
   transition per digit and the fee of its last state even at x = 0. *)
unit={1,1,1,1,1,1,0,0,0};
accent={1,3,1,3,1,3,0,0,0};
scaled={1,2,3,1,2,4,3,0,5};
reader[r_,costs_] := With[{n=states[r]},<|"next"->r["next"],"pay"->Take[costs,2 n],
  "end"->Take[Drop[costs,6],n]|>];
tally[dest_,x_] := Module[{s=0,edge,vec=ConstantArray[0,Length[dest]]},
  Do[edge=1+2 s+b;vec[[edge]]++;s=dest[[edge]],{b,bits[x]}];{vec,s}];
price[a_,x_] := With[{z=tally[a["next"],x]},a["pay"].First[z]+a["end"][[1+Last[z]]]];
(* Cache only visited examples of the current scanner. Changing a charge
   or horizon cannot change the underlying scanner orbit. *)
cacheKey=None;
values[rows_,p_] := Module[{},
  If[cacheKey=!=rows,cacheKey=rows;cache=<||>];
  If[!KeyExistsQ[cache,p],AssociateTo[cache,p->orbit[rows,First[p],Last[p]]]];
  cache[p]];
firstMiss[ps_,m_] := SelectFirst[Range[0,Length[ps]-1-m],
  ps[[1+#+m]]>Max[ps[[1+#;;#+m]]]&,-1];
(* Find a price-specific counterexample. A cover guarantees a terminal
   above its own initial eight prices. Direct testing suffices to show it. *)
pick[rows_,u_,a_] := SelectFirst[Range[Length[u["samples"]]],Function[k,
  With[{vs=values[rows,u["samples"][[k]]]},
    price[a,Last[vs]]>Max[price[a,#]& /@ Take[vs,8]]]],0];
trace[c_,u_,a_,m_,which_,start_,j_] := Module[{k,p,vs,ps,f},
  k=If[which===0,pick[c["rows"],u,a],which];
  p=Which[k===-2,{seed[start],32},k<=0,c["width"],True,u["samples"][[k]]];
  If[First[p]===$Failed,Return[$Failed]];
  vs=If[k===-2,orbit[c["rows"],First[p],Last[p]],values[c["rows"],p]];
  ps=price[a,#]& /@ vs;f=firstMiss[ps,m];
  <|"sample"->k,"vs"->vs,"ps"->ps,"ws"->(width /@ vs),"first"->f,"m"->m,
    "j"->If[j<0,Max[f,0],Clip[j,{0,Length[vs]-m-1}]]|>];
name[t_] := Switch[t["sample"],-2,"Your input",-1|0,"Width witness",_,Row[{"Sample ",t["sample"]-1}]];
flag[q_] := If[q,Style["Pass",teal,Bold],Style["Fail",rust,Bold]];
summary[u_] := Lookup[Counts[Lookup[u,"status"]],outcomes,0];
headings=Join[{"Machine"},names,{"Width input","Tick"}];
badge[r_] := Style[AssociationThread[outcomes,names][r["status"]],Bold,12,
  Switch[r["status"],"cover",teal,"unsat",violet,"open",rust,_,navy]];
colored[u_] := MapThread[Style[#1,If[#1===0,GrayLevel[.57],#2],If[#1===0,Plain,Bold]]&,
  {summary[u],{teal,violet,rust,navy}}];

openLinks[cs_,visit_] := With[{buttons=Flatten[Table[
  Table[With[{k=id,j=ix},Button[Row[{k,"   ·   reader ",j-1}],visit[k,j]]],
    {ix,Flatten[Position[Lookup[cs[id]["readers"],"status"],"open"]]}],{id,ids}]]},
  If[buttons==={},"",Row[Prepend[buttons,hint["Inspect open cases"]],Spacer[9]]]];
coverage[cs_,code_,choose_,jump_,visit_] := With[{rs=cs[code]["readers"]},Column[{
  title["Can a short memory keep every future price under a ceiling?"],
  line["Select a machine. Each separate price reader assigns a cost to each bit and a fee to its final state. The same reader must work on every input."],
  table[headings,Table[With[{k=c["code"],p=c["width"]},
    Join[{Button[Style[ToString[k],Bold,If[k===code,violet,teal]],choose[k],Appearance->"Frameless"]},
     colored[c["readers"]],{short[First[p]],Last[p]}]],{c,Values[cs]}]],
  openLinks[cs,visit],
  title[Row[{code,"     ·     Browse the readers by size"}]],
  table[Join[{"States","Readers"},names],Table[With[{n=q,group=Select[rs,states[#]===q&]},
    Join[{Button[ToString[n],jump[n]],Length[group]},colored[group]]],{q,1,3}]],
  note[Column[{
    line["Cover and Unsat both exclude all charges on that reader. Cover uses digit counts. Unsat records incompatible inequalities found by the solver."],
    line["Open leaves a reader undecided. Verified requires a proof for all inputs. The width examples in the last two columns exceed the first eight widths at the indicated tick."]}]],
  line[hint["Each row counts distinct readers with one to three states. The window can use one to eight successive prices."]]
},Spacings->.75]];

(* The last point can be many ticks later than the initial block. Show
   only the nine quantities in this comparison and label the gap. *)
bars[ps_] := With[{v=Append[Take[ps,8],Last[ps]],peak=Max[Take[ps,8]],top=Max[1,ps]},
  Graphics[{
    Table[With[{x=If[i===9,9,i-1],h=v[[i]]},{
      If[i<9,teal,If[h>peak,rust,violet]],Rectangle[{x-.35,0},{x+.35,h}],
      Text[Style[h,11,Bold,navy],{x,h+.10top}],
      Text[hint[Row[{"t ",If[i===9,Length[ps]-1,i-1]}]],{x,-.13top}]}],{i,9}],
    {violet,Dashed,AbsoluteThickness[1.4],Line[{{-.4,peak},{9.4,peak}}]},
    If[Length[ps]>9,Text[hint["…"],{8,-.13top}],{}]},
    PlotRange->{{-.45,9.45},{-.25top,1.27top}},ImageSize->{664,116},AspectRatio->Full,ImagePadding->2]];
picker[i_,v_,edit_] := With[{k=i},PopupMenu[Dynamic[v,edit[k,#]&],Union[Range[If[k<=6,1,0],9],{v}]]];
prices[c_,u_,a_,t_,costs_,edit_,reset_,jump_] := Column[{
  title[Row[{c["code"],"     ·     Put a price on each bit"}]],
  line["Start in state 0 at the low bit. Pay the charge before moving to the indicated state. Stop at the highest one. Zero has no digits and pays only the final fee."],
  Row[{Button["Width only",reset[unit]],Button["Costly ones",reset[accent]],
       Button["State charges",reset[scaled]],
    If[AssociationQ[u["candidate"]],Button["Saved fit",reset[fitCosts[u["candidate"]]]],""]},Spacer[12]],
  table[{"State","0 charge","Next","1 charge","Next","End fee"},
    Table[{q,picker[2 q+1,costs[[2 q+1]],edit],a["next"][[2 q+1]],
      picker[2 q+2,costs[[2 q+2]],edit],a["next"][[2 q+2]],picker[7+q,costs[[7+q]],edit]},
      {q,0,states[u]-1}]],
  note[If[t=!=$Failed && t["sample"]===0,
    "No saved endpoint defeats these charges. Showing the width example instead. A finite fit cannot prove the bound.",
    "Edit the charges. Automatic looks for an input whose last price exceeds the first eight. The menu limits apply only to this display."]],
  If[t===$Failed,badSeed,With[{ps=t["ps"]},Column[{
    line[Row[{title[name[t]],"       x = ",short[First[t["vs"]]],"      ·      Tick ",Length[ps]-1}]],
    bars[ps],
    table[{"Quantity","Start","Peak of first eight","Last","Within peak?"},
      MapThread[Function[{label,v},{label,First[v],Max[Take[v,8]],Last[v],flag[Last[v]<=Max[Take[v,8]]]}],
        {{"Price","Bits"},{ps,t["ws"]}}]],
    If[t["first"]>=0,note[Row[{"First failing window begins at tick ",t["first"],".      ",
      Button["Inspect window",jump[]]}],apricot],note["This trace shows no failing window for the selected horizon."]]},Spacings->.78]]]
},Spacings->.9];
badSeed=note["Enter decimal digits for a nonnegative integer below 2^256.",apricot];

limits[ps_,j_,m_] := {ps[[1+j]],Max[ps[[j+1;;j+m]]],ps[[j+m+1]]};
diagram[ps_,j_,m_] := Module[{lo,hi,peak,top,ticks,ys},
  lo=Max[0,j-9];hi=Min[Length[ps]-1,j+m+9];
  peak=limits[ps,j,m][[2]];ys=ps[[1+lo;;1+hi]];top=Max[1,ys];ticks=Range[lo,hi];
  Graphics[{
    {sky,Rectangle[{j-.41,0},{j+m-.59,1.07 top}]},
    {violet,Dashed,AbsoluteThickness[1.8],Line[{{lo-.4,peak},{hi+.4,peak}}]},
    {navy,AbsoluteThickness[1.7],Line[Transpose[{ticks,ys}]]},
    {teal,AbsolutePointSize[8],Point[Table[{i,ps[[1+i]]},{i,j,j+m-1}]]},
    {If[ps[[1+j+m]]>peak,rust,teal],AbsolutePointSize[12],Point[{j+m,ps[[1+j+m]]}]}
  },Axes->True,AxesStyle->GrayLevel[.45],AxesOrigin->{lo-.5,0},Ticks->{ticks,Automatic},
    PlotRange->{{lo-.5,hi+.5},{-.04top,1.1top}},ImageSize->{705,156},AspectRatio->Full]];
(* Compare all horizons on the very same trace. Numbers are starting
   ticks and an empty cell conveys no all-input conclusion. *)
firstDirect[ps_,m_] := SelectFirst[Range[0,Length[ps]-1-m],ps[[1+#+m]]>ps[[1+#]]&,-1];
jumpTick[m_,j_,go_] := If[j<0,hint["—"],
  Button[Style[ToString[j],teal,Bold],go[m,j],Appearance->"Frameless"]];
horizons[ps_,ws_,go_] := table[Prepend[Range[8],"Horizon"],
  {Prepend[Table[jumpTick[h,firstDirect[ps,h],go],{h,8}],"Starting price"],
   Prepend[Table[jumpTick[h,firstMiss[ps,h],go],{h,8}],"Maximum price"],
   Prepend[Table[jumpTick[h,firstMiss[ws,h],go],{h,8}],"Maximum width"]}];
windowView[t_,move_,inspect_,jump_] := Module[{ps=t["ps"],m=t["m"],j=t["j"],vs=t["vs"],ws=t["ws"],a,b,v,h},
  {a,b,v}=limits[ps,j,m];h=j+m;
  Column[{
    title[Row[{name[t],"     ·     x = ",short[First[vs]],"     ·     Ticks ",j," to ",h}]],
    line["The curve shows price by tick. The shaded window covers the previous m prices. Its maximum is dashed. The large dot is the next price."],
    diagram[ps,j,m],
    Row[{Button["Start",move[0]],Button["‹",move[Max[0,j-1]]],
      If[Length[ps]===m+1,hint["One window only"],
        Slider[Dynamic[j,move],{0,Length[ps]-m-1,1},ImageSize->254,ContinuousAction->False]],
      Button["›",move[Min[Length[ps]-m-1,j+1]]],
      Button["First failure",move[-1],Enabled->t["first"]>=0],
      Button["End",move[Length[ps]-m-1]]},Spacer[7]],
    table[{"Rule","Allowed","Observed","This step"},
      {{"Starting price",a,v,flag[v<=a]},{"Maximum price",b,v,flag[v<=b]},
       With[{l=limits[ws,j,m]},{"Maximum width",l[[2]],Last[l],flag[Last[l]<=l[[2]]]}]}],
    note[Which[v>b,Row[{"Price ",v," exceeds every price in the block. Both price rules fail at input ",short[vs[[1+j]]],"."}],
      v>a,"The price rises above the start but stays within the window. Only the starting-price rule fails on these prices.",
      True,"Both price comparisons pass here. A bound for every input would need this to hold at every step."],
      If[v>b,apricot,mint]],
    Row[{Button["Read first value",inspect[j]],Button["Read peak",inspect[j-1+First[FirstPosition[ps[[1+j;;h]],b]]]],
       Button["Read next value",inspect[h]]},Spacer[10]],
    line[hint["Click a first failing start tick on this trace to jump to it. A dash means no failure was observed."]],
    horizons[ps,ws,jump]
  },Spacings->.76]];
bitsView[t_,a_,at_,move_] := Module[{k,x,rows},
  k=Clip[at,{0,Length[t["vs"]]-1}];x=t["vs"][[1+k]];rows=ledger[a,x];
  Column[{
    title[Row[{name[t],"     ·     Tick ",k,"     ·     ",short[x]}]],
    Row[{hint["Tick"],Slider[Dynamic[k,move],{0,Length[t["vs"]]-1,1},ImageSize->375,ContinuousAction->False],
      hint[Row[{k," of ",Length[t["vs"]]-1}]]},Spacer[10]],
    line["The first row reads the rightmost bit. Each state chooses a digit charge and the next state. The last row adds the final fee."],
    line[Row[{"Width   ",width[x],"      ·      Digit total   ",Last[Last[rows]]-Last[rows][[4]],
      "      ·      Fee   ",Last[rows][[4]],"      ·      Price   ",Style[Last[Last[rows]],teal,Bold]}]],
    viewport[table[{"Bit index","State","Digit","Next","Charge","Total"},
      MapIndexed[Prepend[#1,If[First[#2]>width[x],"—",First[#2]-1]]&,rows]],Length[rows],300]
  },Spacings->.8]];

(* Compare each earlier word with a weighted average of terminal words.
   All participating words pay the same fee. The price difference follows
   from strictly positive digit charges, independently of the chosen fees. *)
comparison[vs_,u_,k_,i_] := Module[{mix,prior,ends,weights,avg},
  mix=u["links"][[k,1+i]];
  prior=tally[u["next"],vs[[k,1+i]]];
  ends=tally[u["next"],Last[vs[[1+First[#]]]]]& /@ mix;
  weights=Last /@ mix;
  avg=weights.(First /@ ends)/Total[weights];
  <|"prior"->First[prior],"fee"->Last[prior],"average"->avg,"mix"->mix,
    "valid"->(AllTrue[ends,Last[#]===Last[prior]&] && Min[avg-First[prior]]>=0 &&
      Max[avg-First[prior]]>0)|>];
coverQ[c_,u_] := With[{vs=values[c["rows"],#]& /@ u["samples"]},
  And@@Flatten[Table[comparison[vs,u,k,i]["valid"],{k,Length[vs]},{i,0,7}]]];
(* Each control has its own inconsistent set of starts. Link a concrete
   failure under the displayed charges to the first window of that input. *)
controlMiss[c_,a_,test_] := With[{m=test["m"]},SelectFirst[test["xs"],Function[x,
  With[{ps=price[a,#]& /@ Take[values[c["rows"],{x,8}],m+1]},
    Last[ps]>If[test["direct"],First[ps],Max[Most[ps]]]]],$Failed]];
controlCell[c_,u_,a_,raw_,m_,follow_] := With[{
  d=SelectFirst[u["controls"],#["direct"]===raw && #["m"]===m&,None]},
  If[d===None,Style["Open",Bold,rust],With[{x=controlMiss[c,a,d]},
    If[x===$Failed,hint["Check"],Button[Style[ToString[x],teal,Bold],follow[m,x],Appearance->"Frameless"]]]]];
controlGrid[c_,u_,a_,follow_] := Column[{
  line[Row[{Style[If[AssociationQ[u["candidate"]] && KeySort[KeyTake[a,{"pay","end"}]]===KeySort[u["candidate"]],"Saved fit","Edited charges"],teal,Bold],
    "    ·    Click a failing input for this price. The solver excluded all prices in each numbered cell."}]],
  table[Prepend[Range[8],"Horizon"],Table[
    Prepend[Table[controlCell[c,u,a,raw,h,follow],{h,8}],If[raw,"Starting price","Maximum price"]],{raw,{True,False}}]]
  },Spacings->.5];
constraint[c_,u_,a_,k_,go_,follow_] := Module[{src,vs,base,endpoint,ok},
  If[u["samples"]==={},Return[Column[{title["No saved inequality"],note["Explore an input in Window."]}]]];
  src=Clip[k,{1,Length[u["samples"]]}];
  vs=values[c["rows"],u["samples"][[src]]];base=price[a,#]& /@ Take[vs,8];
  endpoint=price[a,Last[vs]];ok=endpoint<=Max[base];
  Column[{
    title[Row[{c["code"],"     ·     Sample ",src-1," of 0–",Length[u["samples"]]-1,"     ·     ",badge[u]}]],
    note[Switch[u["status"],
      "unsat","The solver found that the saved inequalities cannot all hold. Here you can check one inequality at a time. The notebook does not rerun the solver.",
      "verified","The archive reports a successful proof for this reader. The price controls let you explore individual examples.",
      _,"The report leaves this reader undecided. Passing these inequalities alone would give no proof."]],
    If[Lookup[u,"controls",{}]=!={},controlGrid[c,u,a,follow],""],
    line[Row[{"Input   ",short[First[vs]],"       ·       Tick ",Length[vs]-1,"     ",short[Last[vs]],
      "       ·       Endpoint price   ",Style[endpoint,Bold,violet]}]],
    line["At least one of the first eight prices must reach the endpoint price. Each row uses your current charges."],
    table[{"Tick","Value","Width","Price","Enough?"},
      Table[{j-1,short[vs[[j]]],width[vs[[j]]],base[[j]],If[base[[j]]>=endpoint,Style["Yes",teal,Bold],hint["No"]]}, {j,8}]],
    note[Row[{If[ok,"This sample meets the eight-price condition.","This sample defeats these charges."],
      "     ",Button["Inspect sample",go[src]],"    ",Button["Automatic",go[0]]}],If[ok,mint,apricot]]
  },Spacings->.76]];
certificate[c_,u_,a_,k_,i_,go_,follow_] := Module[{vs,link,prev,avg,mix,src},
  If[u["status"]=!="cover",Return[constraint[c,u,a,k,go,follow]]];
  vs=values[c["rows"],#]& /@ u["samples"];src=Clip[k,{1,Length[vs]}];
  link=comparison[vs,u,src,i];prev=link["prior"];avg=link["average"];mix=link["mix"];
  Column[{
    title[Row[{"Why changing the charges cannot help     ·     Sample ",src-1,"     ·     Tick ",i}]],
    line[Row[{"Input   ",short[First[vs[[src]]]],"      ·      Tick ",i,"     ",short[vs[[src,1+i]]],"     ·     Final state   ",link["fee"],
       "     ·     Same fee on both sides."}]],
    line["Compare this earlier value to the following endpoints. The weights specify the average. Select a sample to inspect its orbit."],
    viewport[table[{"Sample","Weight","Input","Last tick","Endpoint","Final state"},
      Map[Function[p,With[{idx=1+First[p]},
        {Button[ToString[idx-1],go[idx]],Last[p],short[First[vs[[idx]]]],Length[vs[[idx]]]-1,short[Last[vs[[idx]]]],
          Last[tally[u["next"],Last[vs[[idx]]]]]}]],mix]],Length[mix],165],
    table[{"State","Digit","Earlier visits","Endpoint average","Gain"},
      Table[With[{d=avg[[n]]-prev[[n]]},{Quotient[n-1,2],Mod[n-1,2],prev[[n]],avg[[n]],Style[d,If[d>0,teal,navy],Bold]}],
        {n,Length[prev]}]],
    If[link["valid"],note["No digit count decreases on average and at least one increases. Every digit costs something, so some endpoint costs more than this earlier value.",mint],
      note["The displayed comparison failed its arithmetic check.",apricot]],
    line["The cover repeats this check for every initial position in every sample. Choose a sample with the most expensive endpoint. Its endpoint exceeds all eight of its initial prices, contradicting the window bound."]
  },Spacings->.7]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.22d report.",Bold,rust],
  line["Restore examples/d2/d222d/report.json and the local Wolfram packages."],mono[path]}];
panel[data_,path_] := DynamicModule[{cs=data,tab="Coverage",code=First[ids],idx=1,costs=unit,m=8,which=0,
    start="1",pos=-1,at=0,sample=1,slot=0},
  Column[{
    SetterBar[Dynamic[tab],tabs],
    Row[{hint["Machine"],PopupMenu[Dynamic[code,(code=#;idx=1;sample=1;which=0;slot=0;pos=-1;at=0)&],ids],
      Dynamic[If[tab==="Coverage","",With[{n=Length[cs[code]["readers"]]},
        Row[{hint["Reader"],Button["‹",idx=Max[1,idx-1];sample=1;which=0;pos=-1;at=0],
          Slider[Dynamic[idx,(idx=#;sample=1;which=0;pos=-1;at=0)&],{1,n,1},ImageSize->155,ContinuousAction->False],
          Button["›",idx=Min[n,idx+1];sample=1;which=0;pos=-1;at=0],
          Dynamic[With[{u=cs[code]["readers"][[idx]]},Row[{idx-1," / ",n-1,"    ·    ",states[u],If[states[u]===1," state"," states"],"    ·    ",badge[u]}]]]},Spacer[8]]]],
        TrackedSymbols:>{tab,code}],
      Button["Width witness",costs=unit;m=8;which=-1;pos=-1;at=0;tab="Window"],
      Button["Four samples",code=13814;idx=6;costs=unit;m=8;which=0;pos=-1;at=0;sample=1;slot=0;tab="Certificate"]
    },Spacer[10]],
    Dynamic[If[tab==="Coverage","",With[{u=cs[code]["readers"][[idx]]},
      If[tab==="Certificate",If[u["samples"]==={},"",Row[{
        hint["Sample"],PopupMenu[Dynamic[sample],Table[k->ToString[k-1],{k,Length[u["samples"]]}]],
        If[u["status"]==="cover",Row[{hint["Initial tick"],SetterBar[Dynamic[slot],Range[0,7]]},Spacer[9]],""]},Spacer[10]]],
        Column[{
          Row[{hint["Horizon m"],SetterBar[Dynamic[m,(m=#;pos=-1)&],Range[1,8]],
            hint["Input"],PopupMenu[Dynamic[which,(which=#;pos=-1;at=0)&],
              Join[{0->"Automatic",-1->"Width witness",-2->"Your input"},
              Table[n->("Sample "<>ToString[n-1]),{n,Length[u["samples"]]}]]]},Spacer[10]],
          Dynamic[If[which===-2,Row[{hint["Input"],InputField[Dynamic[start,(start=#;pos=-1;at=0)&],
            String,FieldSize->30,ContinuousAction->False],hint["32 ticks"]},Spacer[10]],""],TrackedSymbols:>{which}]
        },Spacings->.4]]]],TrackedSymbols:>{tab,code,idx}],
    Dynamic[Module[{c=cs[code],u,a,t},
      u=c["readers"][[idx]];a=reader[u,costs];
      If[MemberQ[{"Prices","Window","Read bits"},tab],t=trace[c,u,a,m,which,start,pos]];
      Which[
        tab==="Coverage",coverage[cs,code,
          (code=#;which=0;idx=1;pos=-1;at=0;sample=1)&,
          (idx=First[FirstPosition[states /@ c["readers"],#]];which=0;sample=1;pos=-1;at=0;tab="Prices")&,
          (code=#1;idx=#2;sample=1;slot=0;pos=-1;at=0;which=0;m=8;
            costs=With[{fit=cs[code]["readers"][[idx]]["candidate"]},If[AssociationQ[fit],fitCosts[fit],unit]];
            tab="Certificate")&],
        tab==="Certificate",certificate[c,u,a,sample,slot,(which=#;pos=-1;at=0;tab="Window")&,
          (m=#1;start=ToString[#2];which=-2;pos=0;at=0;tab="Window")&],
        tab==="Prices",prices[c,u,a,t,costs,(costs[[#1]]=#2;pos=-1;at=0)&,
          (costs=#;pos=-1;at=0;which=0)&,(pos=-1;tab="Window")&],
        t===$Failed,Column[{badSeed}],
        tab==="Window",windowView[t,(pos=#)&,(at=#;tab="Read bits")&,(m=#1;pos=#2)&],
        tab==="Read bits",bitsView[t,a,at,(at=#)&]
      ]],TrackedSymbols:>{tab,code,idx,costs,m,which,start,pos,at,sample,slot}],
    Tooltip[hint["D2.22d    •    Recorded results and local arithmetic    •    No solver or model calls"],path]
  },Spacings->.68],UnsavedVariables:>{cs}];
D222dWindowsView[path_String:reportFile] := panel[D222dWindowsData[path],path];
End[];
EndPackage[];
