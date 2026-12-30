(* D2.9. Read the published bounds and reconstruct selected witnesses from
   the six scanner rows. Imported JSON and user inputs are never code. *)
BeginPackage["OrbitEvolutionLab`D29Routes`"];
D29RoutesData::usage="D29RoutesData[] checks the published panel of low-bit prefix conflicts for scanner 14031.";
D29RoutesView::usage="D29RoutesView[] opens the state bounds, prefix pairs and first-zero trajectories.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D28Clocks.wl"}]];
digest=OrbitEvolutionLab`D28Clocks`Private`digest;
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
short=OrbitEvolutionLab`D28Clocks`Private`short;
table=OrbitEvolutionLab`D24Evolution`Private`table;
title=OrbitEvolutionLab`D24Evolution`Private`title;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
note=OrbitEvolutionLab`D24Evolution`Private`note;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d29-routes.json"}]];
published="66b67d5e25c1a5ab6a91be8c73ec90a64602a63d08968b4726ec836516af1e2e";
rows=decode[14031];
cap=1024;
widths=Range[4,16];
tasks=<|"route"->"Route","clock"->"Clock"|>;
colors=<|"route"->teal,"clock"->violet|>;
example={{2,2},{2,3}};
tabs={"Bounds","Cuts","Pair","Orbit"};

(* Stop the instant 0 appears, before the 0 -> 1 -> 0 cycle can change
   the recorded entrance. A repeat away from 0 settles the other cases. *)
advance[x_] := advance[x]=tick[rows,x];
trace[x_Integer?Positive] := Module[{y=x,seen=<||>,n=0,vs,hit},
  While[n<cap && y=!=0 && !KeyExistsQ[seen,y],
    seen[y]=n++;y=advance[y]];
  vs=Append[Keys[seen],y];hit=y===0;
  <|"path"->vs,"ticks"->n,"route"->If[hit,vs[[-2]],None],
    "clock"->If[hit,Mod[-n,3],None],"cycle"->Lookup[seen,y,None]|>];
(* Cache the two required outputs and stop data when looking for a common suffix.
   Reconstruct the actual two paths independently for display. *)
answers[x_] := answers[x]=KeyDrop[trace[x],"path"];
complete[{k_,p_},h_] := p+2^k h;
conflict[a_,b_,m_] := a[m]=!=None && b[m]=!=None && a[m]=!=b[m];
separates[vs_,h_,m_] := With[{xs=complete[#,h]& /@ vs},
  conflict[answers[First[xs]],answers[Last[xs]],m]];
suffix[w_,vs_,m_] := SelectFirst[Range[2^(w-Max[vs[[All,1]]])-1],separates[vs,#,m]&,None];
witness[w_,vs_,m_] := Module[{h=suffix[w,vs,m],xs,paths},
  If[h===None,Return[$Failed]];
  xs=complete[#,h]& /@ vs;paths=trace /@ xs;
  If[Max[xs]>=2^w || !conflict[First[paths],Last[paths],m],Return[$Failed]];
  <|"h"->h,"prefixes"->vs,"inputs"->xs,"traces"->paths|>];

(* Preserve leading zeros within the k low bits. The high completion h
   always ends in 1 in reading order, even for a zero-length prefix. *)
lowWord[{0,0}]="ε";
lowWord[{k_,p_}] := StringReverse[IntegerString[p,2,k]];
highWord[h_] := StringReverse[IntegerString[h,2]];
seedValue[s_String,w_] := If[StringMatchQ[s,RegularExpression["[0-9]{1,5}"]] && 0<FromDigits[s]<2^w,
  FromDigits[s],$Failed];

(* Width and cut summaries are recorded search results. A graph coloring
   bounds clique size only. It need not define compatible transitions. *)
lower[d_,m_] := Length[d[m]["prefixes"]];
cutValues[d_,m_] := Lookup[d["cuts"],m];
best[d_,m_] := Max[cutValues[d,m]];
prefixQ[v_,w_] := MatchQ[v,{_Integer,_Integer}] && 0<=First[v]<w && 0<=Last[v]<2^First[v];
cutSet[c_,m_] := c[m<>"Proof"]["prefixes"];
cutQ[c_,m_,w_] := With[{vs=cutSet[c,m],k=c["k"],hi=c[m<>"Proof"]["upper"]},
  MatchQ[vs,{__List}] && DuplicateFreeQ[vs] && AllTrue[vs,prefixQ[#,w] && First[#]===k&] &&
    IntegerQ[hi] && c[m]===Length[vs] && 1<=c[m]<=hi<=2^k];
proofQ[d_,m_] := With[{vs=d[m]["prefixes"],w=d["width"],hi=d[m]["upper"]},
  MatchQ[vs,{__List}] && DuplicateFreeQ[vs] && AllTrue[vs,prefixQ[#,w]&] &&
  IntegerQ[hi] && 2<=Length[vs]<=hi<=2^w-1 && best[d,m]<=Length[vs]];
caseQ[d_] := With[{w=d["width"],a=d["counts"],cs=d["cuts"]},
  MemberQ[widths,w] && MatchQ[a,{_Integer,_Integer,_Integer,_Integer}] && Min[a]>=0 &&
  Total[a]===2^w-1 && MatchQ[cs,{__Association}] && Lookup[cs,"k"]===Range[0,w-1] &&
  AllTrue[cs,Function[c,AllTrue[Keys[tasks],cutQ[c,#,w]&]]] &&
  AllTrue[Keys[tasks],proofQ[d,#]&]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d29.routes.v1" && d["code"]===14031 && d["limit"]===cap &&
  d["rows"]===rows && MatchQ[d["cases"],{__Association}] && Lookup[d["cases"],"width"]===widths &&
  AllTrue[d["cases"],caseQ];
D29RoutesData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>32*2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]] && digest[d]===published,d,$Failed]]],$Failed]];

(* Use different markers so coinciding curves remain visible. *)
trend[xs_,series_,selected_,label_] := Module[{top=Max[Values[series]],pts},
  pts[m_] := Transpose[{xs,series[m]}];
  Graphics[{
    {sky,Rectangle[{selected-.28,0},{selected+.28,top}]},
    {GrayLevel[.9],Table[Line[{{First[xs],y},{Last[xs],y}}],{y,0,top,Ceiling[top/5]}]},
    {teal,AbsoluteThickness[2],Line[pts["route"]],AbsolutePointSize[11],Point[pts["route"]]},
    {violet,AbsoluteThickness[1.8],Dashed,Line[pts["clock"]],AbsolutePointSize[6],Point[pts["clock"]]}},
    Frame->True,FrameLabel->{label,"State lower bound"},FrameStyle->navy,
    FrameTicks->{{Range[0,top,Ceiling[top/5]],None},{xs,None}},
    PlotRange->{{First[xs]-.35,Last[xs]+.35},{0,top}},PlotRangePadding->Scaled[.055],
    Background->White,ImageSize->700,AspectRatio->.28]];
legend=Row[{Style["Route   •   Last entrance, 1 or 2",Bold,teal],
  Style["Clock   •   Starting phase modulo 3",Bold,violet]},Spacer[35]];
bounds[ds_,w_,open_,cuts_] := With[{d=ds[w]},
  Column[{
    title["How many states must a reader have on scanner 14031?"],
    line["Read each input from its lowest bit to its highest 1. Two prefixes need different states if the same remaining bits force different answers. Each curve shows how many prefixes the search found in one set where every pair has such a completion."],
    legend,trend[widths,AssociationMap[Function[m,lower[#,m]& /@ Values[ds]],Keys[tasks]],w,"Maximum input width"],
    table[{"Question","State lower bound","Best single cut","Clique ceiling",""},
      Table[With[{u=m},{Style[tasks[u],Bold,colors[u]],Style[lower[d,u],Bold,colors[u]],
        Button[best[d,u],cuts[u]],d[u]["upper"],Button["Inspect pair",open[u]]}],{m,Keys[tasks]}],Center],
    line[hint["A clique is a set of pairwise conflicting prefixes. A graph coloring gives the ceiling on clique size in this sample. Even a matching ceiling leaves the minimum reader size open."]],
    title[Row[{"Positive inputs through ",w," bits     •     ",2^w-1," starts"}]],
    table[{"Via 1","Via 2","Other cycle","Unresolved"},{d["counts"]},Center],
    line[hint["Stop at the first zero, the first repeat or tick 1,024. Only paths to zero supply labels here. These finite bounds leave open whether any finite reader works at all widths."]],
    Button["Work through 6 and 7",open["example"]]
  },Spacings->.76]];
cutsView[d_,k_,open_] := Module[{series=AssociationMap[cutValues[d,#]&,Keys[tasks]],w=d["width"]},
  Column[{
    title["What can a single prefix length force?"],
    line["A cut after k bits gives exactly k low bits to each prefix. A common positive high part must still fit in the width limit. Select a cut to inspect both bounds."],
    legend,trend[Range[0,w-1],series,k,"Low bits already read (k)"],
    Row[{hint["Available prefixes"],2^k,hint["Positive high parts"],2^(w-k)-1},Spacer[12]],
    table[{"Task","At this cut","Clique ceiling","Best single cut","Across cuts",""},
      Table[With[{u=m,n=series[m][[1+k]]},{Style[tasks[u],colors[u],Bold],n,
        d["cuts"][[k+1]][u<>"Proof"]["upper"],best[d,u],lower[d,u],
        If[n<2,hint["One prefix"],Button["Inspect pair",open[u]]]}],{m,Keys[tasks]}],Center],
    line[hint["The two curves coincide on this panel. The ceiling applies to the chosen cut’s clique size. Across cuts counts the saved set using prefixes of any length."]],
    note["One reader must handle every length. Even two prefixes of different lengths must give the same answer after the same continuation if the reader reaches the same state. The reader gets no separate position counter."]
  },Spacings->.82]];

(* For an alternative continuation the two answers may agree or a path
   may never supply a label. Neither outcome separates the prefixes. *)
inspect[w_,vs_,m_,""] := witness[w,vs,If[m==="example","route",m]];
inspect[w_,vs_,_,s_String] := Module[{h=seedValue[s,w-Max[vs[[All,1]]]],xs},
  If[h===$Failed,Return[$Failed]];
  xs=complete[#,h]& /@ vs;
  <|"h"->h,"prefixes"->vs,"inputs"->xs,"traces"->(trace /@ xs)|>];
display[None]="—";
display[v_Integer] := v;
bitsView[v_,h_] := Row[{Style[lowWord[v],Bold,navy,14,FontFamily->"Menlo"],
  Style[" │ ",Gray],Style[highWord[h],Bold,teal,14,FontFamily->"Menlo"]}];
pairRow[v_,h_,x_,t_,go_] := {First[v],Last[v],bitsView[v,h],
  Button[Style[x,teal,Bold],go[x],Appearance->"Frameless"],
  If[t["route"]===None,"—",t["ticks"]],display[t["route"]],display[t["clock"]]};
pathText[t_] := With[{vs=t["path"]},
  Row[If[Length[vs]<=7,short /@ vs,Join[short /@ Take[vs,3],{hint["…"]},short /@ Take[vs,-3]]]," → "]];
separation[a_,b_,m_] := Which[a[m]===None || b[m]===None,hint["Unconstrained"],
  conflict[a,b,m],Style["Different",Bold,colors[m]],True,"Same"];
pairView[w_,vs_,m_,s_,go_] := Module[{z=inspect[w,vs,m,s],h,xs,ts,a,b},
  If[z===$Failed,Return[Style[If[s==="","Could not reproduce the saved distinction.",
    Row[{"The high part must be an integer from 1 to ",2^(w-Max[vs[[All,1]]])-1,". Clear it for automatic selection."}]],rust]]];
  h=z["h"];xs=z["inputs"];ts=z["traces"];{a,b}=ts;
  Column[{
    title["Can the reader forget which prefix it saw?"],
    line["The reader sees exactly k bits of p, including zeros. Append the same high part h in green to each. The lowest bit is on the left. The number is x = p + 2ᵏ h. Click either input for its full orbit."],
    Row[{hint[If[s==="","First separating h","Chosen h"]],Style[h,Bold,teal],
      hint["Maximum h"],2^(w-Max[vs[[All,1]]])-1,hint["Width limit"],w},Spacer[10]],
    table[{"k","p","Prefix │ shared bits","Input x","Ticks to 0","Via","Phase"},
      MapThread[pairRow[#1,h,#2,#3,go]&,{vs,xs,ts}],Center],
    title["Paths up to the first zero or repeat"],
    Column[pathText /@ ts,Spacings->.55],
    Row[{hint["Route"],separation[a,b,"route"],Spacer[22],hint["Clock"],separation[a,b,"clock"]},Spacer[9]],
    note[Which[a["route"]===None || b["route"]===None,
      "At least one path gives no forced label in this test. This high part supplies no distinction.",
      conflict[a,b,"route"] || conflict[a,b,"clock"],
      "Whenever a task forces different answers, its reader must distinguish the prefixes. Otherwise the same remaining bits would lead to the same final state and answer.",
      True,"These two inputs force equal answers for both tasks. Another completion can still separate the same two prefixes."],
      If[conflict[a,b,"route"] || conflict[a,b,"clock"],mint,sky]],
    line[hint["Via is the last positive value before zero. With phase 0 at zero, subtract one for each tick back to the input. This gives −t modulo 3. A clock is required to advance only from positive values."]]
  },Spacings->.8]];

stopNote[t_] := Which[t["route"]=!=None,
  note[Row[{"First zero at tick ",t["ticks"]," via ",t["route"],". The forced starting phase is ",
    t["clock"]," when c(0) = 0."}],mint],
  t["cycle"]=!=None,note[Row[{"Tick ",t["ticks"]," repeats tick ",t["cycle"],
    " before reaching zero. Neither first-zero label is imposed by this sample."}]],
  True,note[Row[{"No zero or repeat in ",cap," ticks. This input stays unlabelled."}],apricot]];
orbitView[x_] := With[{t=trace[x]},With[{n=t["ticks"],vs=t["path"]},
  Column[{
    title[Row[{"Scanner 14031 from ",x}]],stopNote[t],
    Pane[table[{"Tick","Value","Width","Low bit first","Ticks left to 0","Phase"},
      Table[With[{v=vs[[i+1]],hit=t["route"]=!=None},{i,short[v],If[v===0,0,IntegerLength[v,2]],
        If[v===0,mono["ε"],If[IntegerLength[v,2]<=30,mono[highWord[v]],Tooltip[mono[StringTake[highWord[v],25]<>"…"],highWord[v]]]],
        If[hit,n-i,"—"],If[hit,Style[Mod[i-n,3],Bold,violet],"—"]}],{i,0,n}],Center],
      ImageSize->{740,UpTo[330]},Scrollbars->Automatic],
    line["Each tick starts the scanner in state 0. Read the low bits first, append two zeros and discard the first emitted bit. Stop at the first zero, a repeated value or the 1,024-tick limit."],
    line[hint["The input width limit restricts the starting value. Intermediate values can be larger. The sample leaves phases on other cycles unconstrained even though a complete clock must also advance there."]]
  },Spacings->.8]]];

available[d_,"example",_,_]=example;
available[d_,m_,False,_] := d[m]["prefixes"];
available[d_,m_,True,k_] := cutSet[d["cuts"][[k+1]],m];
choiceList[vs_] := MapIndexed[First[#2]->Row[{First[#2],"   ",mono[lowWord[#1]]}]&,vs];
modes=Prepend[tasks,"example"->"6 and 7"];
panel[$Failed,file_] := Column[{Style["Could not verify the route report.",Bold,rust],
  line["Keep D28Clocks.wl and D24Evolution.wl beside this viewer and restore examples/d2/d29-routes.json."],mono[file]}];
panel[data_,file_] := With[{ds=AssociationThread[widths,data["cases"]]},
  DynamicModule[{tab="Bounds",w=16,k=8,m="example",fixed=False,i=1,j=2,entry="",seed="6"},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Row[{hint["Maximum width"],
        SetterBar[Dynamic[w,(w=#;k=Min[k,w-1];i=1;j=2;entry="";seed="6")&],widths]},Spacer[10]],
      Dynamic[Module[{vs=available[ds[w],m,fixed,k],options},
        options=choiceList[vs];
        Switch[tab,
          "Bounds","",
          "Cuts",Row[{hint["Cut k"],Slider[Dynamic[k,(k=#;i=1;j=2;entry="")&],{0,w-1,1},ImageSize->215],
            Style[k,Bold,navy]},Spacer[9]],
          "Pair",Column[{
            Row[{hint["Witness"],SetterBar[Dynamic[m,(m=#;i=1;j=2;entry="")&],Normal[modes]],
              If[m==="example",Nothing,Row[{
                SetterBar[Dynamic[fixed,(fixed=#;i=1;j=2;entry="")&],{False->"All cuts",True->"Single cut"}],
                If[fixed,Row[{hint["Cut k"],PopupMenu[Dynamic[k,(k=#;i=1;j=2;entry="")&],Range[0,w-1]]},Spacer[6]],Nothing]
              },Spacer[10]]]},Spacer[10]],
            If[m==="example" || Length[vs]<2,Nothing,
              Row[{hint["Prefixes"],PopupMenu[Dynamic[i,(i=#;entry="")&],Delete[options,j]],
                PopupMenu[Dynamic[j,(j=#;entry="")&],Delete[options,i]],hint[Row[{"of ",Length[vs]}]]},Spacer[8]]],
            If[Length[vs]<2,Nothing,Row[{hint["Try another h"],
              InputField[Dynamic[entry],String,FieldSize->7,ContinuousAction->False],
              Button["Automatic",entry=""],hint["Leave blank for the first separating completion."]},Spacer[8]]]
          },Spacings->.7],
          "Orbit",Row[{hint["Start"],InputField[Dynamic[seed],String,FieldSize->9,ContinuousAction->False],
            SetterBar[Dynamic[seed],If[w===4,{"1","2","6","7"},{"1","2","6","7","23"}]],
            hint[Row[{"Maximum ",2^w-1}]]},Spacer[8]]]
      ],TrackedSymbols:>{tab,w,k,m,fixed,i,j}],
      Dynamic[Module[{d=ds[w],vs,x,open,bestCut,follow},
        open=(m=#1;fixed=#2;i=1;j=2;entry="";tab="Pair")&;
        bestCut=(k=First[FirstPosition[cutValues[d,#],best[d,#]]]-1;i=1;j=2;entry="";tab="Cuts")&;
        follow=(seed=ToString[#];tab="Orbit")&;
        Switch[tab,
          "Bounds",bounds[ds,w,open[#,False]&,bestCut],
          "Cuts",cutsView[d,k,open[#,True]&],
          "Pair",vs=available[d,m,fixed,k];If[Length[vs]<2,
            note["This set contains only one prefix. Select a different cut or use All cuts."],
            pairView[w,vs[[{i,j}]],m,entry,follow]],
          "Orbit",x=seedValue[seed,w];If[x===$Failed,
            Style[Row[{"Enter a positive decimal integer up to ",2^w-1,"."}],rust],orbitView[x]]]
      ],TrackedSymbols:>{tab,w,k,m,fixed,i,j,entry,seed}],
      Tooltip[hint["Offline report    •    Wolfram recomputes the selected orbits. Use the driver for the complete search."],file]
    },Spacings->.95]]];
D29RoutesView[path_String:reportFile] := panel[D29RoutesData[path],path];
End[];
EndPackage[];
