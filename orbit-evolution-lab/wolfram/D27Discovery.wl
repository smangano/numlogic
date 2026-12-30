(* Read-only D2.7 workbench. Treat all imported words and programs as data. *)
BeginPackage["OrbitEvolutionLab`D27Discovery`"];
D27DiscoveryData::usage="D27DiscoveryData[] checks the local 315 report, price certificates and history regressions.";
D27DiscoveryView::usage="D27DiscoveryView[] opens the comparison, price reader and orbit explorer.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D26Invention.wl"}]];
bundle=OrbitEvolutionLab`D25Generated`Private`bundle;
raw=OrbitEvolutionLab`D25Generated`Private`raw;
digest=OrbitEvolutionLab`D25Generated`Private`digest;
bar=OrbitEvolutionLab`D24Evolution`Private`bar;
table=OrbitEvolutionLab`D24Evolution`Private`table;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
title=OrbitEvolutionLab`D24Evolution`Private`title;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
note=OrbitEvolutionLab`D24Evolution`Private`note;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
reportFile=FileNameJoin[{bundle,"d27-discovery.json"}];
historyFile=FileNameJoin[{bundle,"d27-history.json"}];
referenceFile=FileNameJoin[{DirectoryName[bundle],"m14","315.json"}];
rows={Quotient[#,2],Mod[#,2]}& /@ Reverse[IntegerDigits[315,6,6]];

(* A tick drops the first emission and uses two unpriced zeros to flush.
   The price reader consumes only the canonical word, low bit first. *)
bits[0]={};
bits[x_Integer?Positive] := Reverse[IntegerDigits[x,2]];
scan[x_] := Module[{s=0},Table[With[{u=s,r=rows[[1+2 s+b]]},
  s=First[r];{u,b,s,Last[r]}],{b,Join[bits[x],{0,0}]}]];
tick[x_] := FromDigits[Reverse[Rest[scan[x][[All,4]]]],2];
ledger[a_,x_] := Module[{s=0,c=0,steps},
  steps=Table[With[{u=s,j=1+2 s+b},s=a["next"][[j]];c+=a["pay"][[j]];
    {u,b,s,a["pay"][[j]],c}],{b,bits[x]}];
  With[{fee=a["end"][[s+1]]},Append[steps,{s,"End",s,fee,c+fee}]]];
price[a_,x_] := Last[Last[ledger[a,x]]];
seedValue[s_String] := If[StringMatchQ[s,RegularExpression["[0-9]{1,78}"]] && FromDigits[s]<2^256,
  FromDigits[s],$Failed];
readerQ[a_] := AssociationQ[a] && Sort[Keys[a]]==={"end","gap","next","pay"} &&
  MemberQ[{1,2},a["gap"]] && With[{n=Length[a["end"]]},
    1<=n<=24 && VectorQ[a["end"],IntegerQ[#] && 0<=#<=10^9&] &&
    Length[a["next"]]===2 n && VectorQ[a["next"],IntegerQ[#] && 0<=#<n&] &&
    Length[a["pay"]]===2 n && VectorQ[a["pay"],IntegerQ[#] && 1<=#<=10^9&]];

(* Rebuild the finite all-input comparison in priced.py. Each wire drops its
   first emission. Missing digits preserve the state of every later wire. *)
clock[w_,b_] := Module[{out=b},With[{after=Map[Function[s,If[out===None,s,
    With[{r=rows[[1+2 Max[0,s]+out]]},out=If[s===-1,None,Last[r]];First[r]]]],w]},
  {after,out}]];
(* A node stores the stop flag, wires, two reader states and a choice of
   output price. Full (0) counts every output digit. Trimmed (1) stops
   with the fee at the last one, or at the empty word before any ones. *)
edges[a_,node[_,w_,s_,t_,k_]] := Join@@Table[Module[{q,b,u,j=1+2 s+i,d,v,h},
  {q,b}=clock[w,i];u=a["next"][[j]];d=-a["pay"][[j]];
  If[b===None,{{node[i,q,u,t,k],d}},
    h=1+2 t+b;v=a["next"][[h]];
    If[k===1,If[b===0,{{node[i,q,u,v,1],d}},{}],
      d+=a["pay"][[h]];{{node[i,q,u,v,0],d},
        If[b===1,{node[i,q,u,v,1],d+a["end"][[1+v]]},Nothing]}]]],{i,0,1}];
finish[_,node[0,___]]=None;
finish[a_,node[1,w_,s_,t_,k_]] := Module[{q=w,v=t,b,j,c=0,last=None},
  Do[{q,b}=clock[q,0];
    If[b=!=None,j=1+2 v+b;v=a["next"][[j]];c+=a["pay"][[j]];
      If[b===1,last=c+a["end"][[1+v]]]],{2 Length[w]}];
  Which[k===1 && last===None,-a["end"][[1+s]],k===0 && last=!=None,last-a["end"][[1+s]],True,None]];
reach[seeds_,f_] := Module[{seen=seeds,front=seeds},
  While[front=!={},front=Complement[Join@@(f /@ front),seen];seen=Join[seen,front]];seen];
packetQ[a_,body_] := Module[{w,roots,graph=<||>,all,ends,reverse,live,bounds,entries,tight},
  If[!readerQ[a] || !AssociationQ[body] ||
    body["binding"]=!=Join[2 First[#]+Last[#]& /@ rows,{a["gap"],Length[a["end"]]},a["next"],a["pay"],a["end"]],
    Return[False]];
  entries=body["nodes"];
  If[!MatrixQ[entries,IntegerQ] || !MatchQ[Dimensions[entries],{_Integer,_Integer}] ||
    Dimensions[entries][[2]]=!=5+a["gap"] || Length[entries]>64*24^2 || entries=!=Sort[entries],Return[False]];
  w=ConstantArray[-1,a["gap"]];
  roots=<|node[1,w,0,0,0]->0,node[1,w,0,0,1]->First[a["end"]]|>;
  all=reach[Keys[roots],Function[u,graph[u]=edges[a,u];First /@ graph[u]]];
  ends=Select[AssociationMap[finish[a,#]&,all],IntegerQ];
  reverse=GroupBy[Flatten[KeyValueMap[Function[{u,es},{First[#],u}& /@ es],graph],1],First->Last];
  live=reach[Keys[ends],Lookup[reverse,#,{}]&];
  bounds=nodeBounds[entries];
  If[Length[entries]=!=Length[live] || Sort[Keys[bounds]]=!=Sort[live],Return[False]];
  (* Only prefixes that can still affect a legal ending need a bound. *)
  tight[u_] := Cases[graph[u],{v_,d_}/;KeyExistsQ[bounds,v] && bounds[u]+d===bounds[v]:>v];
  AllTrue[Keys[roots],!KeyExistsQ[bounds,#] || roots[#]===bounds[#]&] &&
    AllTrue[Keys[ends],bounds[#]+ends[#]<=0&] &&
    AllTrue[live,Function[u,AllTrue[graph[u],Function[e,
      !KeyExistsQ[bounds,First[e]] || bounds[u]+Last[e]<=bounds[First[e]]]]]] &&
    Length[reach[Intersection[Keys[roots],live],tight]]===Length[live]];

(* Keep experiments with the fee local. They receive no credit in the report. *)
adjusted[a_,omit_] := If[omit,Append[a,"end"->(0 a["end"])],a];
short[x_] := With[{s=ToString[x]},If[StringLength[s]<=14,mono[s],
  Tooltip[mono[StringTake[s,6]<>"…"<>StringTake[s,-5]],s]]];
states[u_,v_] := Row[{u," → ",v}];
readerTable[a_] := table[{"State","0 → state","Charge","1 → state","Charge","End fee"},
  Table[Join[{j},Flatten[Transpose[{a["next"],a["pay"]}][[2 j+1;;2 j+2]]],{a["end"][[1+j]]}],
    {j,0,Length[a["end"]]-1}],Center];
scanView[a_,x_] := Module[{xs=scan[x],l=ledger[a,x],n=Length[bits[x]],fee},
  fee=Last[l];
  Column[{
    title["Read the same word with two machines"],
    Row[{hint["Input"],short[x],hint["Next value"],short[tick[x]],hint["Price"],Last[fee],
      hint["Bit charges"],Last[fee]-fee[[4]],hint["End fee"],fee[[4]]},Spacer[10]],
    line["Read low bits first. The scanner drops its first emission and finishes with two extra zeros. The reader stops before those zeros and adds one fee for its final state."],
    Pane[table[{"Position","Bit","Scanner","Emit","Use","Reader","Charge","Sum"},
      Table[With[{s=xs[[j]]},
        Join[{If[j>n,Style[Row[{"Flush ",j-n}],violet],j-1],s[[2]],states[s[[1]],s[[3]]],s[[4]],
          If[j===1,Style["Drop",rust],"Keep"]},
          Which[j<=n,With[{r=l[[j]]},{states[r[[1]],r[[3]]],r[[4]],r[[5]]}],
            j===n+1,{Style[Row[{"End in ",First[fee]}],Bold,teal],fee[[4]],Style[Last[fee],Bold,teal]},
            True,{"—","—","—"}]]],{j,n+2}],Center],
      ImageSize->{745,UpTo[265]},Scrollbars->Automatic],
    line[hint["Both start in state 0. High zeros in the emitted word do not change its value. For input 0 the reader pays only the initial state’s fee."]],
    title["Reader transitions and prices"],readerTable[a]
  },Spacings->.8]];

horizon=12;
plot[ps_,ws_,g_,k_] := Module[{hi=Max[1,Max[ps]],n=Length[ps]-1,points,col={teal,violet}},
  points[j_] := Table[{i,ps[[1+i]]},{i,j,n,g}];
  Graphics[{
    {GrayLevel[.85],AbsoluteThickness[2],Line[{{k,0},{k,hi}}]},
    {rust,Dashed,AbsoluteThickness[1.8],Line[Transpose[{Range[0,n],ws}]]},
    Table[With[{p=points[j]},{col[[1+j]],AbsoluteThickness[2],Line[p],
      AbsolutePointSize[6],Point[p]}],{j,0,g-1}],
    {navy,AbsolutePointSize[10],Point[{k,ps[[1+k]]}]}},
    Frame->True,FrameStyle->navy,FrameLabel->{"Tick","Price or width"},
    FrameTicks->{{Range[0,hi,Ceiling[hi/5]],None},{Range[0,n],None}},
    PlotRange->{{0,n},{0,hi}},PlotRangePadding->Scaled[.06],Background->White,
    ImageSize->550,AspectRatio->.34]];
orbitView[a_,x_,k_,omit_,go_] := Module[{g=a["gap"],xs,ps,ws,bad,i,js},
  xs=NestList[tick,x,horizon];ps=price[a,#]& /@ xs;ws=Length[bits[#]]& /@ xs;
  bad=SelectFirst[Range[0,horizon-g],ps[[1+#+g]]>ps[[1+#]]&,None];
  i=Min[k,horizon-g];js=Range[i,i+g];
  Column[{
    title[If[g===2,"Compare even ticks with even ticks and odd with odd","Compare each tick with the next"]],
    Row[{plot[ps,ws,g,k],Column[{
      Style[If[g===2,"Even price","Price"],Bold,teal],
      If[g===2,Style["Odd price",Bold,violet],Nothing],Style["Width (dashed)",rust],
      hint[Row[{"Tick ",k}]],short[xs[[k+1]]],Row[{"Price  ",ps[[k+1]]}],Row[{"Width  ",ws[[k+1]]}]
    },Spacings->.55]},Spacer[14]],
    table[{"Tick","Value","Width","Bit charges","End fee","Price",""},
      Table[With[{y=xs[[j+1]],u=j,p=ps[[j+1]]},With[{fee=Last[ledger[a,y]][[4]]},
        {If[u===k,Style[u,Bold,teal],u],short[y],ws[[u+1]],p-fee,fee,Style[p,Bold,navy],
          Button["Read bits",go[u]]}]],{j,js}],Center],
    Row[{hint["Price at ticks"],states[i,i+g],hint["Change"],ps[[i+g+1]]-ps[[i+1]]},Spacer[10]],
    Which[bad=!=None,note[Style[Row[{"The price rises from ",ps[[bad+1]]," to ",ps[[bad+1+g]],
        " between ticks ",bad," and ",bad+g,". This example refutes the altered rule."}],Bold,rust]],
      omit,note["No rise over the selected gap on these 12 ticks. This experiment has no all-input certificate."],
      True,note[If[g===2,
        "The two starting prices bound the even and odd widths separately. Every bit costs at least one, so only finitely many integers can occur. A deterministic orbit must repeat.",
        "Every bit costs at least one. The starting price bounds every later width, so only finitely many integers can occur. A deterministic orbit must repeat."],mint]],
    line[hint["The plot checks this seed only. The saved certificate handles inputs of every length."]]
  },Spacings->.8]];
nodeBounds[entries_] := Association[(node[First[#],#[[2;;-5]],#[[-4]],#[[-3]],#[[-2]]]->Last[#])& /@ entries];
quantity[0]="Full";quantity[1]="Trimmed";
certificateRow[a_,bounds_,i_,go_] := Module[{u=Keys[bounds][[i]],es,end,b},
  b=bounds[u];end=finish[a,u];
  es=Select[edges[a,u],KeyExistsQ[bounds,First[#]]&];
  Column[{
    table[{"Quantity","Can stop","Scanner wires","Input reader","Image reader","Bound"},
      {{quantity[u[[5]]],If[u[[1]]===1,"Yes","No"],mono[u[[2]]],u[[3]],u[[4]],b}},Center],
    line[hint["A wire at −1 is waiting for its first bit. The full price charges every digit. The trimmed price stops at the latest 1 and includes the fee there."]],
    title["Follow a bit to the next bound"],
    If[es==={},hint["No further bit can contribute to an ending from this quantity."],
      table[{"Bit","New quantity","Change","Bound + change","Next bound","Slack","Next node"},
        Map[Function[e,With[{v=First[e],d=Last[e]},With[{j=First[FirstPosition[Keys[bounds],v]]},
          {v[[1]],quantity[v[[5]]],d,b+d,bounds[v],Style[bounds[v]-b-d,teal,Bold],
            Button[j,go[j]]}]]],es],Center]],
    line[hint["The next bound covers the previous bound plus the change. Only paths that can still affect a legal ending need a bound."]],
    If[end===None,note[If[u[[1]]===0,"A word ending here would have a high zero. Read another bit.",
      "Stopping here uses the other quantity after the scanner flush."]],
      note[Row[{"After flushing and settling both fees, the final difference is at most ",
        b," + (",end,") = ",Style[b+end,Bold,teal]," ≤ 0."}],mint]]
  },Spacings->.8]];
certificateView[p_] := Module[{bounds=nodeBounds[p["body"]["nodes"]],roots},
  roots=Select[Range[Length[bounds]],First[Keys[bounds][[#]][[2]]]===-1&];
  With[{start=First[roots],n=Length[bounds],a=p["args"],bs=bounds},
    DynamicModule[{i=start},Column[{
      title[Row[{"Why does the price comparison work for every length?     •     ",n," bounds"}]],
      line["For each input prefix, bound the price of its image minus the bit charges paid so far. A finite graph covers all prefixes. Each legal ending must leave a difference at most zero."],
      Row[{hint["Node"],PopupMenu[Dynamic[i],Range[n]],hint["Start"],
         Row[Table[With[{j=k},Button[quantity[Keys[bs][[j,5]]],i=j]],{k,roots}],Spacer[5]]},Spacer[12]],
      Dynamic[certificateRow[a,bs,i,(i=#)&],TrackedSymbols:>{i}]
    },Spacings->.8]]]];

(* Two public regression fixtures. Use the old helper on the obstruction
   and select the new helper's increments using the state before the bit. *)
oldHelpers=OrbitEvolutionLab`D25Generated`Private`helpers;
admittedQ=OrbitEvolutionLab`D26Invention`Private`admittedQ;
visibleQ=OrbitEvolutionLab`D26Invention`Private`sufficient;
next=OrbitEvolutionLab`D24Evolution`Private`next;
taskQ=OrbitEvolutionLab`D24Evolution`Private`taskQ;
goal=OrbitEvolutionLab`D24Evolution`Private`goal;
digits=OrbitEvolutionLab`D24Evolution`Private`digits;
linear=OrbitEvolutionLab`D24Evolution`Private`linear;
historyNext[t_,h_,x_,b_] := With[{i=2 First[x]},
  next[t,<|"aux"->h["aux"][[{1,2+i,3+i}]]|>,x,b]];
historyTrace[t_,h_,w_] := FoldList[historyNext[t,h,#1,#2]&,Append[t["start"],0],w];
backward[t_] := Module[{pull},
  pull[vs_] := Union[DeleteCases[Flatten[Table[With[{z=v.r[[2;;3,1;;2]]},
    If[z==={0,0},z,z/(GCD@@z)]],{v,vs},{r,t["rows"]}],1],{0,0}]];
  Rest[NestList[pull,{{-1,1}},3]]];
oldFailureQ[t_,b_,vs_] := Module[{xs={Append[t["start"],0]},p=b["point"]},
  If[!MatchQ[p,{0,_Integer,_Integer,_Integer}] || Abs[Last[p]]>32 ||
      b["word"]=!={0,0,0,0} || !goal[p] || Min[vs.p[[2;;3]]]<0 ||
      goal[Fold[next[t,b,#1,#2]&,p,b["word"]]],Return[False]];
  Do[xs=Join[xs,next[t,b,xs[[i]],#]& /@ {0,1}],{i,31}];
  AllTrue[xs,goal] && admittedQ[xs,p]];
(* The fixture's margins R-L, L+2H and L+R-H form a basis. Express
   successive margins in this basis and check all coefficients and offsets. *)
historyProofQ[t_,h_] := Module[{m={{-1,1,0},{1,0,2},{1,1,-1}},a=h["aux"]},
  MatchQ[a,{1,-1|0|1,-1|0|1,-1|0|1,-1|0|1}] &&
    h["clauses"]==={{-1,1,0,2,0,0},{-1,1,1,-1,0,0}} &&
    And@@Table[With[{r=t["rows"][[j]]},
      Min[m.{{r[[2,1]],r[[2,2]],0},{r[[3,1]],r[[3,2]],0},{0,0,1}}.Inverse[m],
        m.{r[[2,3]],r[[3,3]],a[[j+1]]}]>=0],{j,4}]];
historyCaseQ[c_] := Module[{t=c["task"],h=c["reference"],cs=c["collision"],bs=c["obstruction"],vs},
  If[!taskQ[t] || t["start"]=!={0,0,0} || !historyProofQ[t,h] ||
     c["visible_control"]=!={-1,3,2,0,0,0} || !visibleQ[t,c["visible_control"]] ||
     c["backward"]=!=backward[t],Return[False]];
  vs=Join@@c["backward"];
  Lookup[bs,"aux"]===oldHelpers && AllTrue[bs,oldFailureQ[t,#,vs]&] &&
    MatchQ[cs,{_Association,_Association}] &&
    AllTrue[cs,Function[z,MatchQ[z["word"],{(0|1)...}] && Length[z["word"]]<=10 &&
      Last[historyTrace[t,h,z["word"]]]===z["point"]]] &&
    Most[First[cs]["point"]]===Most[Last[cs]["point"]] && First[cs]["point"]=!=Last[cs]["point"]];
historyQ[d_] := With[{cs=d["cases"]},AssociationQ[d] && d["format"]==="oel.d27.history.v1" &&
  MatchQ[cs,{_Association,_Association}] && Lookup[Lookup[cs,"task"],"name"]==={"H01","H02"} &&
  Lookup[cs,"tried"]==={18,9} && Lookup[d["summary"],{"machines","old_helpers","backward_depth","tried"}]==={2,16,3,27} &&
  AllTrue[cs,historyCaseQ]];

historyView[c_,i_] := With[{t=c["task"],h=c["reference"],b=c["obstruction"][[i]]},
  Column[{
    title["What can an extra register remember?"],
    line["These regression tests have a separate goal. The machine must keep L ≤ R after any word. The helper starts at zero and adds a charge chosen by the current state and bit."],
    Row[{table[{"State","Bit","Next","L′","R′","Add to H"},
      Table[With[{r=t["rows"][[j]]},Join[IntegerDigits[j-1,2,2],{First[r]},
         (mono[linear[#,{"L","R",""}]]& /@ Rest[r]),{h["aux"][[j+1]]}]],{j,4}]],
      table[{"Word","State","L","R","H"},Prepend[#["point"],mono[digits[#["word"]]]]& /@ c["collision"]]},Spacer[18]],
    note["Two words give identical visible registers and state, yet different H. The proof uses L + 2H ≥ 0 and L + R − H ≥ 0. Adding twice the second inequality to the first gives 3L + 2R ≥ 0. This wider test also works on its own with L ≤ R.",mint],
    title["Where do the old helpers fail?"],
    Row[{hint["H′ on 0"],mono[linear[b["aux"][[{1,2}]],{"H",""}]],hint["H′ on 1"],
      mono[linear[b["aux"][[{1,3}]],{"H",""}]]},Spacer[10]],
    table[{"Zeros read","State","L","R","Old H","R − L","3L + 2R"},
      MapIndexed[Function[{z,k},With[{g=z[[3]]-z[[2]],v=3 z[[2]]+2 z[[3]]},
        Join[{First[k]-1},z,{Style[g,If[g<0,rust,navy]],Style[v,If[v<0,rust,navy]]}]]],
        FoldList[next[t,b,#1,#2]&,b["point"],b["word"]]],Center],
    line[hint["The starting point here is hypothetical. Every old condition holding on all 63 short prefixes admits it. So do the lower bounds obtained by pulling the gap back through up to three rows. The wider test excludes it before four zeros break the goal."]]
  },Spacings->.78]];

(* Compare programs to their compiled readers on every reachable memory and
   flag combination. Number states by first visit, reading zero before one. *)
ops={"count","end","ever","parity"};
term[op_,i_,c_] := <|"op"->op,"index"->i,"coefficient"->c|>;
termQ[t_,n_] := AssociationQ[t] && Sort[Keys[t]]==={"coefficient","index","op"} &&
  MemberQ[ops,t["op"]] && IntegerQ[t["index"]] && 0<=t["index"]<If[t["op"]==="end",n,2 n] &&
  IntegerQ[t["coefficient"]] && 1<=t["coefficient"]<=10^6;
programQ[p_] := With[{ts=p["terms"],f=p["next"],n=Length[p["next"]]/2},
  AssociationQ[p] && Sort[Keys[p]]==={"next","terms","width"} &&
  IntegerQ[n] && 1<=n<=6 && VectorQ[f,IntegerQ[#] && 0<=#<n&] &&
  DeleteDuplicates[Prepend[f,0]]===Range[0,n-1] && And@@Table[MemberQ[Take[f,2 j],j],{j,n-1}] &&
  IntegerQ[p["width"]] && 1<=p["width"]<=10^6 &&
  ListQ[ts] && Length[ts]<=20 && AllTrue[ts,termQ[#,n]&] &&
  Count[(#["op"]& /@ ts),"ever"]<=1 && Count[(#["op"]& /@ ts),"parity"]<=1 &&
  With[{keys={First[FirstPosition[ops,#["op"]]],#["index"]}& /@ ts},keys===Union[keys]]];
compileReader[p_,g_] := Module[{w,nxt={},pay={},end={},pool={{0,False,False}},j=1,q,hit,odd,u,d},
  Do[w[t["op"],t["index"]]=t["coefficient"],{t,p["terms"]}];w[_,_]=0;
  While[j<=Length[pool],
    {q,hit,odd}=pool[[j++]];
    AppendTo[end,w["end",q]+Total[Map[Function[t,If[(hit && t["op"]==="ever") ||
      (odd && t["op"]==="parity"),t["coefficient"],0]],p["terms"]]]];
    Do[u=2 q+b;d={p["next"][[u+1]],hit || w["ever",u]>0,Xor[odd,w["parity",u]>0]};
      If[!MemberQ[pool,d],AppendTo[pool,d]];
      AppendTo[nxt,First[FirstPosition[pool,d]]-1];AppendTo[pay,p["width"]+w["count",u]],{b,0,1}]];
  <|"next"->nxt,"pay"->pay,"end"->end,"gap"->g|>];
(* Canonical words are empty or end in 1. At a pair of reader states the
   difference of prefix charges is forced by the possible suffix 1. Check
   that suffix on every arrival, then expand each pair only once. *)
priceDifference[a_,r_] := Catch[Module[{todo={{0,0,0,0,1}},i=1,seen=<||>,u,v,d,x,w,j,k,y,z,c},
  If[price[a,0]=!=price[r,0],Throw[0]];
  While[i<=Length[todo],
    {u,v,d,x,w}=todo[[i++]];
    Do[j=1+2 u+b;k=1+2 v+b;y=a["next"][[j]];z=r["next"][[k]];
      c=d+a["pay"][[j]]-r["pay"][[k]];
      If[b===1 && c+a["end"][[1+y]]=!=r["end"][[1+z]],Throw[x+w]];
      If[!KeyExistsQ[seen,pair[u,v]],AppendTo[todo,{y,z,c,x+b w,2 w}]],{b,0,1}];
    seen[pair[u,v]]=True];
  None]];
(* For the M14 reference, unpack its explicit charges into the same terms. *)
unpack[a_] := With[{w=Min[a["pay"]]},
  <|"width"->w,"next"->a["next"],"terms"->Join[
    MapIndexed[If[#1>w,term["count",First[#2]-1,#1-w],Nothing]&,a["pay"]],
    MapIndexed[If[#1>0,term["end",First[#2]-1,#1],Nothing]&,a["end"]]]|>];
featureRows[p_,x_] := Module[{s=0,w=bits[x],visits,values},
  visits=Counts[Table[With[{i=2 s+b},s=p["next"][[i+1]];i],{b,w}]];
  values=Map[Function[t,With[{i=t["index"],n=Lookup[visits,t["index"],0]},
    {Switch[t["op"],"count",n,"end",Boole[s===i],"ever",Boole[n>0],"parity",Mod[n,2]],
      t["coefficient"]}]],p["terms"]];
  Prepend[values,{Length[w],p["width"]}]];
featureName[t_] := With[{i=t["index"]},If[t["op"]==="end",Row[{"Ends in ",i}],
  Row[{Switch[t["op"],"count","Visits","ever","Ever used","parity","Odd visits"],
    "   (state ",Quotient[i,2],", bit ",Mod[i,2],")"}]]];
programView[p_,x_,reference_] := Module[{a=p["args"],m=p["program"],y,l,r,f},
  y=Nest[tick,x,a["gap"]];l=featureRows[m,x];r=featureRows[m,y];f=m["next"];
  Column[{
    title["Which observations make up the price?"],
    line[If[reference,"This rewrites the known M14 charges as width plus observations. M14 fitted the charges directly.",
      "A short program follows a memory state through the word. Each observation contributes its value times its coefficient. Ever used and Odd visits require a flag in the compiled reader."]],
    Row[{hint["Input"],short[x],hint["After "<>ToString[a["gap"]]<>" ticks"],short[y],
      hint["Memory states"],Length[f]/2,hint["Compiled states"],Length[a["end"]]},Spacer[9]],
    Pane[table[{"Observation","Coefficient","Input","Image","Cost before","Cost after"},
      MapThread[{#1,Last[#2],First[#2],First[#3],Times@@#2,Times@@#3}&,
        {Prepend[featureName /@ m["terms"],"Width"],l,r}]],
      ImageSize->{745,UpTo[245]},Scrollbars->Automatic],
    note[Row[{"Total price     ",Style[price[a,x],Bold,teal]," → ",Style[price[a,y],Bold,teal],
      "          Change     ",price[a,y]-price[a,x]}],mint],
    title["Memory starts in state 0"],
    table[{"State","On 0","On 1"},MapIndexed[Prepend[#1,First[#2]-1]&,Partition[f,2]],Center],
    line[hint["Bit scan shows how the compiled reader collects these same charges and the final fee."]]
  },Spacings->.75]];

methods=<|"guided"->"Guided","random"->"Random","ordered"->"Size order"|>;
reference="m14";
labels=Append[methods,reference->"M14 reference"];
budget=144261;
(* Bind the recorded proposal streams to the same release as oel/d27.py.
   Reconstructing the search order still requires the driver's repeat mode. *)
published="abc878828baacc00c910808c8cb6cf72f50cbc58e34b1f2a5199ecc17a59c676";
period[x_] := Module[{y=x,seen=<||>,j=0},
  While[j<=32 && !KeyExistsQ[seen,y],seen[y]=j++;y=tick[y]];
  If[j>32,None,j-seen[y]]];
clockQ[c_] := Module[{ps=Counts[period /@ Range[0,63]],counts},
  counts=KeySort[KeyMap[ToString,KeyDrop[ps,None]]];
  AssociationQ[c] && KeySort[c["periods"]]===counts && c["missing"]===Lookup[ps,None,0] &&
    c["gap"]===FromDigits[First[Keys[TakeLargest[counts,1]]]]];
winnerQ[p_,g_] := AssociationQ[p] && programQ[p["program"]] &&
  KeySort[compileReader[p["program"],g]]===KeySort[p["args"]] && packetQ[p["args"],p["body"]];
statKeys={"screened","fit_calls","no_fit","unsupported","submitted"};
countsQ[{screen_,fit_,miss_,fail_,sub_},n_] := AllTrue[{screen,fit,miss,fail,sub},IntegerQ[#] && #>=0&] &&
  screen+miss+sub===n && 2 sub+miss<=fit<=2 n-screen && fail<=sub;
runQ[r_,g_] := Module[{n=r["attempts"],cs=r["checkpoints"],last,totals,delta,steps},
  If[!KeyExistsQ[methods,r["method"]] || !IntegerQ[n] || !(1<=n<=budget) ||
     !ListQ[cs] || (#["attempts"]& /@ cs)=!=Range[10000,n-1,10000] ||
     !StringQ[r["stream"]] || !StringMatchQ[r["stream"],RegularExpression["[0-9a-f]{64}"]],Return[False]];
  last=Append[r["stats"],"submitted"->r["submitted"]];
  totals=Lookup[#,statKeys]& /@ Append[cs,last];
  delta=Differences[Prepend[totals,ConstantArray[0,Length[statKeys]]]];
  steps=Differences[Join[{0},(#["attempts"]& /@ cs),{n}]];
  And@@MapThread[countsQ,{delta,steps}] && AllTrue[cs,#["submitted"]===#["unsupported"]&] &&
    Switch[r["status"],"exhausted",n===budget && r["winner"]===Null && last["submitted"]===last["unsupported"],
      "proved",last["submitted"]===last["unsupported"]+1 && winnerQ[r["winner"],g],_,False]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d27.discovery.v1" && d["rows"]===rows &&
  clockQ[d["clock"]] && MatchQ[d["runs"],{_Association,_Association,_Association}] &&
  Lookup[d["runs"],"method"]===Keys[methods] && AllTrue[d["runs"],runQ[#,d["clock"]["gap"]]&];
referencePacket[] := Module[{p=raw[referenceFile],a},
  If[!AssociationQ[p] || p["format"]=!="oel.m14.evidence.v1" || p["kind"]=!="proof" ||
    p["candidate"]["rows"]=!=rows || p["candidate"]["method"]=!="priced" ||
    digest[p]=!="d57bf7ca1c00d6da7015be8a4edfc738e9264515bae8dcf688c319923905e05f",
    Return[$Failed]];
  a=p["candidate"]["args"];<|"program"->unpack[a],"args"->a,"body"->p["body"]|>];
D27DiscoveryData[path_String:reportFile] := Quiet[Check[Module[{d=raw[path],h=raw[historyFile],ref=referencePacket[],ps},
  If[!reportQ[d] || digest[d]=!=published || !historyQ[h] || !winnerQ[ref,2],Return[$Failed]];
  ps=Association[(#["method"]->#["winner"])& /@ Select[d["runs"],#["status"]==="proved"&]];
  Join[d,<|"readers"->Append[ps,reference->ref],"history"->h["cases"]|>]],$Failed]];

priceClasses[ps_] := Gather[Keys[ps],priceDifference[ps[#1]["args"],ps[#2]["args"]]===None&];
trailing[0]="—";
trailing[x_Integer?Positive] := IntegerExponent[x,2];
phase[0]=0;
phase[x_Integer?Positive] := (-1)^trailing[x];
pricesView[ps_,x_,go_] := Module[{classes=priceClasses[ps],xs=NestList[tick,x,2],scores,offset,q},
  scores[m_] := price[ps[m]["args"],#]& /@ xs;
  offset=scores["guided"]-scores[reference];
  q=Total /@ Partition[scores[reference],2,1];
  Column[{
    title["Two archived prices give one proof"],
    line["For a positive input, count its trailing zero bits. The phase c is +1 for an even count and −1 for an odd count. Each tick flips the sign. At zero, both prices and the phase stay zero."],
    table[{"Price","Readers agreeing on every input"},MapIndexed[
      {Style[FromCharacterCode[64+First[#2]],Bold,violet],Row[Lookup[labels,#1],"   ·   "]}&,classes]],
    line["Claude observed that the Guided price equals the M14 price plus 2c. After two ticks the offset returns to its starting value. Compare the last column to see the same change for every reader."],
    table[{"Reader","States","Nodes","Start","One tick","Two ticks","Change in two"},
      Join[{{hint["Value"],"","",Sequence@@(short /@ xs),""},
        {hint["Width"],"","",Sequence@@(Length[bits[#]]& /@ xs),""},
        {hint["Trailing zeros"],"","",Sequence@@(trailing /@ xs),""},
        {hint["Phase c"],"","",Sequence@@(phase /@ xs),""},
        {hint["Guided − M14"],"","",Sequence@@offset,Last[offset]-First[offset]}},
        Table[With[{u=m,v=scores[m],p=ps[m]},Join[
          {Button[Style[labels[u],teal,Bold],go[u],Appearance->"Frameless"],Length[p["args"]["end"]],
            Length[p["body"]["nodes"]]},v,{Style[Last[v]-First[v],teal,Bold]}]],{m,Keys[ps]}]]],
    line[hint["The Guided and Random readers both have identical rows and fees at states 0 and 5. Merging those states in Guided recovers the second price in Claude’s earlier five-state search."]],
    note[Row[{"Add adjacent prices to get Q. The offsets cancel for every reader.     ",
      Style["Q(x) = ",Bold,teal],First[q],"     →     ",Style["Q(F(x)) = ",Bold,teal],Last[q]}],mint]
  },Spacings->.85]];

tabs={"Comparison","Prices","Measurement","Orbit","Bit scan","Certificate","Regressions"};
comparison[d_,go_] := Module[{runs=d["runs"],readers=d["readers"],n=Length[d["readers"]]-1,link,compare},
  link[m_] := Button[Style[labels[m],Bold,teal],go[m,"4"],Appearance->"Frameless"];
  compare[m_] := With[{x=priceDifference[readers[m]["args"],readers[reference]["args"]]},
    If[x===None,"Same",Tooltip[Button[Row[{"Differs at ",x}],go[m,ToString[x]]],"The prices differ on this input."]]];
  Column[{
    title["Can OEL build a price that proves repetition on scanner 315?"],
    line["Each search receives the six scanner rows. It chooses a memory that follows the input bits, fits a price on small examples and submits the result to an all-input check. Click a name in teal to inspect a proof."],
    table[{"Method","Tried","Screened","Fit calls","No fit","Submitted","Result","vs M14"},
      Map[Function[r,With[{m=r["method"],s=r["stats"],win=r["status"]==="proved"},
        {If[win,link[m],labels[m]],Column[{r["attempts"],bar[r["attempts"],budget,If[win,teal,rust]]},Alignment->Center],s["screened"],s["fit_calls"],s["no_fit"],r["submitted"],
          If[win,Style["Proved",Bold,teal],Style["At cap",rust]],If[win,compare[m],"—"]}]],runs],Center],
    line[hint["Bars show the share of 144,261 proposals used. A memory can need two fits, first through input 63 and then 511. Screened counts proposals rejected by a conflict. Same means identical prices on all inputs. Open Prices to see why both versions give one proof."]],
    title["How the proposals differ"],
    table[{"Method","Choice of memory"},
      {{"Guided",Pane["Mutate and combine candidates, favoring fewer conflicts on small examples.",515]},
       {"Random",Pane["Draw fresh reachable memories with up to six states.",515]},
       {"Size order",Pane["Enumerate memories by size, numbering states in order of first use.",515]}}],
    note[Row[{Style[n,Bold,navy]," of 3 searches supplied a checked reader.     ",
      link[reference],"     The earlier direct search tried 288,522 priced candidates."}]],
    line[hint["M14 also tried 140,200 binary candidates. Its two-tick search found the same proof at position 122,370. Size order cannot reach six states under this cap. Guided and Random can."]],
    line[hint["Guided included 1,216 fresh draws and 3,262 offspring. Its winner came from breeding. One seeded run cannot establish a reliable advantage."]],
    title["Why compare two ticks?"],
    line["Starting at each value from 0 to 63, look for the first repeat within 32 ticks. One orbit has period one and 63 have period two. This suggests a gap of two. The certificate checks the resulting inequality for every input."]
  },Spacings->.83]];
panel[$Failed,path_] := Column[{Style["Could not check the D2.7 records.",Bold,rust],
  line["Keep the Wolfram packages together and restore the 315 discovery and history files in examples/d2 and the reference packet in examples/m14."],mono[path]}];
panel[d_,path_] := With[{readers=d["readers"],first=First[Keys[d["readers"]]],hist=d["history"],
    choices=Normal[KeyTake[labels,Keys[d["readers"]]]]},
  DynamicModule[{tab="Comparison",method=first,seed="4",k=0,omit=False,case=1,helper=1},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Which[tab==="Comparison","",tab==="Regressions",
        Row[{hint["Fixture"],SetterBar[Dynamic[case],{1->"H01",2->"H02"}],
          hint["Old helper"],PopupMenu[Dynamic[helper],Range[16]]},Spacer[10]],
        True,Column[{
          If[tab==="Prices",Nothing,Row[{hint["Reader"],PopupMenu[Dynamic[method,(method=#;omit=False)&],choices],
            If[MemberQ[{"Bit scan","Orbit"},tab],
              Row[{Checkbox[Dynamic[omit]],Style["Experiment without end fees",rust]},Spacer[6]],Nothing]},Spacer[12]]],
          If[tab==="Certificate",Nothing,
            Row[{hint["Seed"],InputField[Dynamic[seed,(seed=#;k=0)&],String,FieldSize->14,ContinuousAction->False],
              SetterBar[Dynamic[seed,(seed=#;k=0)&],{"0","1","4","68","86","315"}],
              hint["Tick"],Slider[Dynamic[k],{0,horizon,1},ImageSize->130],
              Dynamic[k,TrackedSymbols:>{k}]},Spacer[9]]]
        },Spacings->.7]],TrackedSymbols:>{tab}],
      Dynamic[Module[{p=readers[method],x=seedValue[seed],a},
        a=adjusted[p["args"],omit];
        Which[tab==="Comparison",comparison[d,(method=#1;seed=#2;tab="Measurement";omit=False;k=0)&],
          tab==="Regressions",historyView[hist[[case]],helper],
          tab==="Certificate",certificateView[p],
          x===$Failed,Style["Enter a decimal integer from 0 through 2^256 − 1.",rust],
          tab==="Prices",pricesView[readers,Nest[tick,x,k],(method=#;tab="Measurement";omit=False)&],
          tab==="Measurement",programView[p,Nest[tick,x,k],method===reference],
          tab==="Orbit",orbitView[a,x,k,omit,(k=#;tab="Bit scan")&],
          tab==="Bit scan",scanView[a,Nest[tick,x,k]]]
      ],TrackedSymbols:>{tab,method,seed,k,omit,case,helper}],
      Tooltip[hint["Offline records    •    Local integer checks    •    Use the driver to replay search and Lean."],path]
    },Spacings->1]]];
D27DiscoveryView[path_String:reportFile] := panel[D27DiscoveryData[path],path];
End[];
EndPackage[];
