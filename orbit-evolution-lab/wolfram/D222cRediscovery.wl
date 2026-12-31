(* Recompute the saved witnesses and local traces. No search, proof imports
   or executable expressions from the report. *)
BeginPackage["OrbitEvolutionLab`D222cRediscovery`"];
D222cRediscoveryData::usage="D222cRediscoveryData[] verifies the public comparison file and replays its counterexamples.";
D222cRediscoveryView::usage="D222cRediscoveryView[] compares the learners with a direct control and explores the proposed bounds.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D222Baseline.wl"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
seed=OrbitEvolutionLab`D28Clocks`Private`seedValue;
short=OrbitEvolutionLab`D28Clocks`Private`short;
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
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d222c","report.json"}]];
reportSHA="54f774d91776417197d8063c5c02525ad5ef34bdad78d3c9d0aac31ef0cbda82";
ids={5022,13814,13820,14247,28935,40338,40554};
methods=<|222->"Learner 222",223->"Learner 223",0->"Direct"|>;
tabs={"Comparison","Proposals","Replay","Deletion","Orbit"};
run[r_,s_] := SelectFirst[r["runs"],#["seed"]===s&];
closed[u_] := u["status"]==="closed";
direct[u_] := u["seed"]===0;
consecutive[m_] := Table[{i,0},{i,0,m-1}];
(* A candidate asks whether w(F^i x) <= n+d for all its pairs {i,d}.
   Need[j] is the smallest admissible n making every test true at tick j. *)
need[ws_,a_,j_] := Max[a["m"],(ws[[1+j+First[#]]]-Last[#])& /@ a["terms"]];
bad[ws_,a_,n_,j_] := First /@ Select[a["terms"],ws[[1+j+First[#]]]>n+Last[#]&];
violation[ws_,a_,n_,j_,raw_] := If[raw,
  ws[[1+j]]<=n<ws[[1+j+a["m"]]],need[ws,a,j]<=n<need[ws,a,j+1]];
failedQ[rows_,a_,raw_] := With[{m=a["m"],x=a["x"],n=a["n"]},
  IntegerQ[x] && x>=0 && IntegerQ[n] && n>=m &&
    violation[width /@ orbit[rows,x,m],a,n,0,raw]];
drop[u_,e_] := <|"m"->u["depth"],"x"->e["x"],"n"->e["n"],
  "terms"->Select[u["solution"],First[#]=!=e["i"]&]|>;
termsQ[a_] := With[{m=a["m"],ps=a["terms"]},
  IntegerQ[m] && 1<=m<=32 && MatchQ[ps,{{_Integer,_Integer}..}] && MemberQ[ps,{0,0}] &&
  DuplicateFreeQ[First /@ ps] && AllTrue[ps,0<=First[#]<m && 0<=Last[#]<=2&]];
runQ[rows_,u_] := With[{tr=u["trace"],sol=u["solution"],ds=u["deletions"]},
  KeyExistsQ[methods,u["seed"]] && MemberQ[{"closed","limit","exhausted"},u["status"]] &&
  IntegerQ[u["depth"]] && 1<=u["depth"]<=32 && IntegerQ[u["states"]] && u["states"]>=0 &&
  IntegerQ[u["trials"]] && ListQ[tr] && Length[tr]===u["trials"] &&
  OrderedQ[#["m"]& /@ tr] && AllTrue[tr,termsQ[#] && #["m"]<=u["depth"] &&
    (!direct[u] || Sort[#["terms"]]===consecutive[#["m"]])&] &&
  AllTrue[If[closed[u],Most[tr],tr],failedQ[rows,#,direct[u]]&] &&
  If[closed[u],tr=!={} && Last[tr]["terms"]===sol && Last[tr]["m"]===u["depth"] &&
      Last[tr]["x"]===-1 && Last[tr]["n"]===-1 &&
      BooleanQ[u["equivalent"]] && BooleanQ[u["return"]] &&
      Sort[#["i"]& /@ ds]===DeleteCases[Sort[First /@ sol],0] &&
      AllTrue[ds,(#["x"]===-1 && #["n"]===-1) || failedQ[rows,drop[u,#],False]&],
    sol==={} && ds==={} && u["equivalent"]===Null && u["return"]===Null]];
validQ[d_] := AssociationQ[d] && MatchQ[d["cases"],{__Association}] &&
  Lookup[d["cases"],"code"]===ids &&
  AllTrue[d["cases"],Function[r,decode[r["code"]]===r["rows"] && StringQ[r["family"]] &&
    Sort[Lookup[r["runs"],"seed"]]===Sort[Keys[methods]] && AllTrue[r["runs"],runQ[r["rows"],#]&]]];
D222cRediscoveryData[path_String:reportFile] := Quiet[Check[
  If[!pinnedQ[path,reportSHA],$Failed,With[{d=Import[path,"RawJSON"]},
    If[TrueQ[validQ[d]],AssociationThread[ids,d["cases"]],$Failed]]],$Failed]];

link[v_,go_] := Button[Style[ToString[v],teal,Bold],go[v],Appearance->"Frameless"];
truth[v_] := Switch[v,True,Style["Yes",teal,Bold],False,Style["No",Bold,rust],_,hint["—"]];
stepResult[p_,q_] := If[p,If[q,Style["Pass",teal,Bold],Style["Fail",rust,Bold]],hint["Does not apply"]];
outcome[u_] := Switch[u["status"],"closed",Style[Row[{"Closed at ",u["depth"]}],Bold,teal],
  "limit",Style[Row[{"Limit at ",u["depth"]}],rust],_,hint["Exhausted"]];
summary[cs_,r_,choose_,open_] := Column[{
  title["Did the learner recover a proof on 14247?"],
  line["Select a machine to inspect its runs. The learners saw the same tests in two different orders. Direct received the return rule and tried increasing horizons."],
  table[Join[{"Machine","Family"},Values[methods]],
    Table[Join[{link[c["code"],choose],mono[c["family"]]},Table[outcome[run[c,s]],{s,Keys[methods]}]],{c,Values[cs]}]],
  title[Row[{r["code"],"      ·      Select a run to see its proposals"}]],
  table[{"Run","Trials","Depth","Peak states","Tests","Same set?","Returns?"},
    Table[With[{u=run[r,s],k=s},{Button[methods[k],open[k]],u["trials"],u["depth"],u["states"],
      If[closed[u],Length[u["solution"]],"—"],truth[u["equivalent"]],truth[u["return"]]}],{s,Keys[methods]}]],
  note[Column[{
    line["Same set asks whether the final tests accept exactly the same inputs and capacities as the full block with no extra bits. Returns asks if every fitting input fits again after that many ticks."],
    line["Depth is the largest capacity floor attempted. Peak states counts distinct checker states in one layer. Hitting a limit leaves the mathematical question open."]
  }]],
  line[hint["14247 was chosen with a known solution. The six other machines are diagnostics. This exercise tests recovery within a supplied language."]]
},Spacings->.86];

(* The trace contains only completed checks. A limit can interrupt the
   following trial and can occur at a new floor. *)
palette={teal,violet,rust};
cap[d_] := If[d===0,"n","n + "<>ToString[d]];
test[p_] := Style[Row[{"w",First[p]," ≤ ",cap[Last[p]]}],palette[[Last[p]+1]],Bold];
changes[{}] := hint["None"];
changes[ps_] := Pane[Row[test /@ Sort[ps],"   "],ImageSize->581];
phase[u_,i_] := u["trace"][[Clip[i,{1,Length[u["trace"]]}]]];
empty[u_] := Column[{title[methods[u["seed"]]],note["The run ended before its first completed check.",apricot]}];
matrix[tr_,i_] := Module[{m=Last[tr]["m"],lo,hi},
  lo=Max[1,Min[i-4,Length[tr]-8]];hi=Min[Length[tr],lo+8];
  Graphics[{
    Table[With[{y=hi-j,t=tr[[j]]},{
      {sky,Rectangle[{0,y},{m,y+1}]},{White,Rectangle[{0,y},{t["m"],y+1}]},
      Table[{palette[[Last[p]+1]],Rectangle[{First[p]+.04,y+.06},{First[p]+.96,y+.94}]},{p,t["terms"]}],
      If[j===i,{FaceForm[None],EdgeForm[{navy,AbsoluteThickness[2]}],Rectangle[{0,y},{m,y+1}]},{}],
      Text[Style[j,12,If[j===i,Bold,Plain],navy],{0,y+.5},{1.55,0}]}],{j,lo,hi}],
    Table[Text[Style[k,11,navy],{k+.5,-.55}],{k,0,m-1}]},
    PlotRange->{{-.08 m-.22,1.01 m},{-1,hi-lo+1.1}},AspectRatio->Full,
    ImageSize->{660,21 (hi-lo+2)},ImagePadding->3]];
priorEffect[r_,u_,i_] := If[i===1 || direct[u],"",
  With[{a=phase[u,i],b=phase[u,i-1]},With[{n=b["n"]},
    If[n<a["m"],"The previous example fell below the new capacity floor.",
      With[{ws=width /@ orbit[r["rows"],b["x"],a["m"]]},
        If[need[ws,a,0]>n,"The new tests exclude the previous example at the start.",
          "The previous example now passes the tests before and after the tick."]]]]]];
proposalView[r_,u_,i_,replay_,follow_] := Module[{a,old},
  If[u["trace"]==={},Return[empty[u]]];a=phase[u,i];old=If[i===1,{},phase[u,i-1]["terms"]];
  Column[{
    title[Row[{r["code"],"     ·     ",methods[u["seed"]],"     ·     Check ",i," of ",Length[u["trace"]],
      "     ·     n ≥ ",a["m"]}]],
    line[If[direct[u],"Each row shows the full block associated with the direct horizon. Direct tests the first and last values only.",
      "Each row is a proposal. The column number is the tick offset. A colored cell tests the width there. Blank cells are omitted and shaded cells are beyond the current depth."]],
    Row[{hint["Allowed width"],Sequence@@Table[Style[cap[d],Bold,palette[[d+1]]],{d,0,2}]},Spacer[20]],
    matrix[u["trace"],i],
    Grid[{{hint["Added"],changes[Complement[a["terms"],old]]},
          {hint["Removed"],changes[Complement[old,a["terms"]]]}},Alignment->Left],
    line[priorEffect[r,u,i]],
    If[a["x"]===-1,note[Row[{"The universal check passed.     ",Button["Explore an orbit",follow[]]}],mint],
      note[Row[{"Counterexample      x = ",short[a["x"]],"      n = ",a["n"],"        ",Button["Replay failure",replay[]]}],apricot]],
    If[u["status"]==="limit",line[hint[Row[{"The search stopped at depth ",u["depth"],". Only completed checks appear here."}]]],""]
  },Spacings->.8]];

checkWidth[w_,b_] := Style[w,If[w>b,rust,teal],Bold];
comparisons[vs_,a_,n_] := With[{ws=width /@ vs},
  viewport[table[{"Offset","Limit","Before","Bits","After one tick","Bits","Pass?"},
    Table[With[{k=First[p]+1,b=n+Last[p]},
      {k-1,b,short[vs[[k]]],checkWidth[ws[[k]],b],short[vs[[k+1]]],checkWidth[ws[[k+1]],b],truth[ws[[k+1]]<=b]}],
      {p,Sort[a["terms"]]}]],Length[a["terms"]],248]];
witness[r_,a_,raw_] := With[{vs=orbit[r["rows"],a["x"],a["m"]],n=a["n"]},
  Column[{
    line[Row[{"Input   ",short[a["x"]],"         Capacity   ",n,"         Floor   ",a["m"]}]],
    If[raw,Column[{
      line["This direct check only requires a fitting start and compares the horizon with the same capacity."],
      table[{"Tick","Value","Width","Fits?"},Table[With[{v=vs[[1+i]]},{i,short[v],width[v],truth[width[v]<=n]}],
        {i,{0,a["m"]}}]]}],
      Column[{
        line["The earlier column starts at x. Move one tick forward without changing the limits. Red widths break a selected test."],
        comparisons[vs,a,n],
        line[Row[{"Failing offsets after the tick     ",Style[Row[bad[width /@ vs,a,n,1],", "],rust,Bold]}]]
      },Spacings->.68]]
  },Spacings->.83]];
replayView[r_,u_,i_,follow_,compare_] := Module[{a},
  If[u["trace"]==={},Return[empty[u]]];a=phase[u,i];
  Column[{
    title[Row[{r["code"],"     ·     ",methods[u["seed"]],"     ·     Check ",i}]],
    If[a["x"]<0,note["The final check succeeded. There is no failing input at this step. Select an earlier check to replay one.",mint],
      witness[r,a,direct[u]]],
    If[r["code"]===14247 && direct[u] && a["m"]===14,
      note[Column[{
        line["Tick 14 does not fit. The learner also requires ticks 1 through 13 to fit. Tick 1 already uses 17 bits. Switch to the learner and then choose Block to see the difference."],
        Button["Same input with the learned rule",compare[]]}]],""],
    Button[If[a["x"]<0,"Explore an orbit","Follow this input"],follow[]]
  },Spacings->1]];
deletionView[r_,u_,which_] := Module[{ds=u["deletions"],e,survive},
  If[!closed[u] || ds==={},Return[Column[{title[Row[{r["code"],"     ·     ",methods[u["seed"]]}]],
    note[If[closed[u],"The sole required test cannot be deleted.","This run produced no final rule to test for deletions."]]}]]];
  e=ds[[Clip[which,{1,Length[ds]}]]];survive=Select[ds,#["x"]===-1&];
  Column[{
    title[Row[{r["code"],"     ·     Delete one test at a time     ·     n ≥ ",u["depth"]}]],
    line["Keep the capacity floor fixed and test one-step preservation again. This also applies to deletions from the direct block. Offset zero is required."],
    line[Row[{"Tests whose individual deletion still works     ",If[survive==={},hint["None"],Style[Row[Lookup[survive,"i"],", "],Bold,teal]]}]],
    line[Row[{"Removing      ",test[SelectFirst[u["solution"],First[#]===e["i"]&]]}]],
    If[e["x"]===-1,note["The remaining conjunction still works. Testing deletions one at a time does not test deleting them together.",mint],
      witness[r,drop[u,e],False]]
  },Spacings->.88]];


(* Distinguish a direct return from an implication whose premise tests
   several iterates. The same picture can display both at the same n. *)
capacity[ws_,a_,mode_] := Which[
  mode==="Start",Max[a["m"],First[ws]],
  mode==="Saved" && a["n"]>=0,a["n"],
  True,need[ws,a,0]];
chart[ws_,a_,n_,j_] := With[{m=a["m"],l=Length[ws]-1,top=Max[n,ws]},
  Graphics[{
    {sky,Rectangle[{j-.35,0},{j+m-.65,top+1}]},
    {violet,Dashed,AbsoluteThickness[1.5],Line[{{0,n},{l,n}}]},
    {navy,AbsoluteThickness[1.5],Line[Transpose[{Range[0,l],ws}]]},
    Table[With[{t=j+First[p]},{
      If[ws[[t+1]]<=n+Last[p],teal,rust],AbsolutePointSize[8],Point[{t,ws[[t+1]]}]}],{p,a["terms"]}],
    {violet,AbsolutePointSize[10],Point[{j+m,ws[[j+m+1]]}]}
  },Axes->True,AxesStyle->GrayLevel[.48],Ticks->{Range[0,l,4],Automatic},
    PlotRange->{{-.5,l+.5},{-.1,top+1.5}},ImageSize->{700,172},AspectRatio->Full]];
orbitView[r_,u_,i_,x_,mode_,j_] := Module[{a,vs,ws,n,m,fit,first,miss,universal},
  If[u["trace"]==={},Return[empty[u]]];
  a=phase[u,i];m=a["m"];vs=orbit[r["rows"],x,32+m];ws=width /@ vs;
  n=capacity[ws,a,mode];fit=need[ws,a,0];first=need[ws,a,j];miss=bad[ws,a,n,j];universal=a["x"]===-1;
  Column[{
    title[Row[{r["code"],"     ·     ",methods[u["seed"]],"     ·     Check ",i,"     ·     n = ",n,"      ·      Floor ",m}]],
    line["The curve is width by tick. Green and orange dots show passing and failing tests in the shaded block. The purple dot follows the block. The dashed line is n."],
    chart[ws,a,n,j],
    table[{"Tick","Value","Width","Fits in n?"},Table[{t,short[vs[[1+t]]],ws[[1+t]],truth[ws[[1+t]]<=n]},{t,{j,j+m}}]],
    table[{"Question","Premise","Conclusion","This step"},{
      {"Direct return",truth[ws[[1+j]]<=n],truth[ws[[1+j+m]]<=n],stepResult[ws[[1+j]]<=n,ws[[1+j+m]]<=n]},
      {"Shift all tests",truth[first<=n],truth[need[ws,a,j+1]<=n],stepResult[first<=n,need[ws,a,j+1]<=n]}}],
    line[If[miss==={},"Every selected test passes at this position.",
      Row[{"Failing offsets before the shift     ",Style[Row[miss,", "],rust,Bold],".   The shifted rule makes no promise here."}]]],
    note[Which[
      !universal,"This proposal has a recorded failure. A passing step here cannot establish a bound.",
      n<fit,Row[{"The initial tests need n ≥ ",fit,". Choose Block for a ceiling that covers every tick from this start."}],
      True,Row[{"Every value on this orbit is below 2^",n,". The initial tests fit, and the full check preserves them at each shift."}]],
      If[universal && n>=fit,mint,apricot]],
    line[hint["Start uses the input width. Block fits the selected initial tests. Both respect the floor. The direct rule tests only the endpoints."]]
  },Spacings->.76]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.22c report.",Bold,rust],
  line["Restore examples/d2/d222c/report.json and the local Wolfram packages."],mono[path]}];
panel[data_,path_] := DynamicModule[{cs=data,tab="Comparison",code=14247,s=222,i=Length[run[data[14247],222]["trace"]],which=1,
    input="48260",mode="Block",j=0},
  Column[{
    SetterBar[Dynamic[tab],tabs],
    Row[{hint["Machine"],PopupMenu[Dynamic[code,(code=#;i=Max[1,run[cs[code],s]["trials"]];which=1;j=0;mode="Block")&],ids],
      Dynamic[If[tab==="Comparison","",
        SetterBar[Dynamic[s,(s=#;which=1;i=Max[1,run[cs[code],s]["trials"]];j=0;mode="Block")&],Normal[methods]]],
        TrackedSymbols:>{tab,code}],
      Button["14247 at tick 14",code=14247;s=0;i=14;which=1;tab="Replay"]
    },Spacer[11]],
    Dynamic[If[MemberQ[{"Proposals","Replay","Orbit"},tab],
      With[{n=Length[run[cs[code],s]["trace"]]},
        If[n>1,Row[{hint["Check"],Button["First",i=1],Button["‹",i=Max[1,i-1]],
          Slider[Dynamic[i],{1,n,1},ImageSize->238],Button["›",i=Min[n,i+1]],Button["Last",i=n],
          Dynamic[i],hint[Row[{"of ",n}]]},Spacer[8]],""]],
      If[tab==="Deletion" && run[cs[code],s]["deletions"]=!={},
        Row[{hint["Omit offset"],PopupMenu[Dynamic[which],MapIndexed[First[#2]->#1["i"]&,run[cs[code],s]["deletions"]]]},Spacer[12]],""]],
      TrackedSymbols:>{tab,code,s}],
    Dynamic[If[tab==="Orbit",Column[{
      Row[{hint["Input"],InputField[Dynamic[input,(input=#;j=0)&],String,FieldSize->21,ContinuousAction->False],
        Button["0",input="0";j=0],Button["48260",input="48260";j=0],
        hint["Capacity"],SetterBar[Dynamic[mode],{"Start","Block","Saved"}]},Spacer[9]],
      Row[{hint["Tick"],Slider[Dynamic[j],{0,32,1},ImageSize->290],Dynamic[j],
        hint["Saved uses the failing capacity when available, otherwise Block."]},Spacer[10]]}]," "],TrackedSymbols:>{tab}],
    Dynamic[Module[{r=cs[code],u=run[cs[code],s],x=seed[input],follow},
      follow=With[{point=If[u["trace"]==={},-1,phase[u,i]["x"]]},Function[
        If[point>=0,input=ToString[point];mode="Saved",mode="Block"];j=0;tab="Orbit"]];
      Which[
        tab==="Comparison",summary[cs,r,(code=#;which=1;i=Max[1,run[cs[code],s]["trials"]];j=0;mode="Block")&,
          (s=#;i=Max[1,run[cs[code],s]["trials"]];which=1;j=0;mode="Block";tab="Proposals")&],
        tab==="Proposals",proposalView[r,u,i,(tab="Replay")&,follow],
        tab==="Replay",replayView[r,u,i,follow,
          (s=222;i=run[cs[code],s]["trials"];input="48260";j=0;mode="Start";tab="Orbit")&],
        tab==="Deletion",deletionView[r,u,which],
        x===$Failed,Column[{note["Enter a nonnegative integer below 2^256 using decimal digits.",apricot]}],
        tab==="Orbit",orbitView[r,u,i,x,mode,j]]
    ],TrackedSymbols:>{tab,code,s,i,which,input,mode,j}],
    Tooltip[hint["D2.22c    •    Local arithmetic and recorded checks    •    No search or model calls"],path]
  },Spacings->.73],UnsavedVariables:>{cs}];
D222cRediscoveryView[path_String:reportFile] := panel[D222cRediscoveryData[path],path];
End[];
EndPackage[];
