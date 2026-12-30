(* D2.10. Audit the published D2.9 sets without searching for new prefixes. *)
BeginPackage["OrbitEvolutionLab`D210Continuations`"];
D210ContinuationsData::usage="D210ContinuationsData[] checks the published report of shared high words on scanner 14031.";
D210ContinuationsView::usage="D210ContinuationsView[] opens recurrence, prefix pairs and first-zero paths.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D29Routes.wl"}]];
digest=OrbitEvolutionLab`D29Routes`Private`digest;
answers=OrbitEvolutionLab`D29Routes`Private`answers;
separates=OrbitEvolutionLab`D29Routes`Private`separates;
complete=OrbitEvolutionLab`D29Routes`Private`complete;
lowWord=OrbitEvolutionLab`D29Routes`Private`lowWord;
highWord=OrbitEvolutionLab`D29Routes`Private`highWord;
pairView=OrbitEvolutionLab`D29Routes`Private`pairView;
orbitView=OrbitEvolutionLab`D29Routes`Private`orbitView;
seedValue=OrbitEvolutionLab`D29Routes`Private`seedValue;
table=OrbitEvolutionLab`D29Routes`Private`table;
title=OrbitEvolutionLab`D29Routes`Private`title;
line=OrbitEvolutionLab`D29Routes`Private`line;
mono=OrbitEvolutionLab`D29Routes`Private`mono;
hint=OrbitEvolutionLab`D29Routes`Private`hint;
note=OrbitEvolutionLab`D29Routes`Private`note;
navy=OrbitEvolutionLab`D29Routes`Private`navy;
teal=OrbitEvolutionLab`D29Routes`Private`teal;
rust=OrbitEvolutionLab`D29Routes`Private`rust;
tasks=OrbitEvolutionLab`D29Routes`Private`tasks;
colors=OrbitEvolutionLab`D29Routes`Private`colors;
widths=Range[4,16];
tabs={"Recurrence","Endings","Pair","Zero prefixes","Orbit","Lift"};
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d210-continuations.json"}]];
published="d8d77ec104071e782378482ac51cc2bfc7a4119cb0423c9df1b2106833e1f37c";
core[h_] := BitShiftRight[h,IntegerExponent[h,2]];
endings[d_,m_] := d[m]["first"][[All,1]];
usageRow[d_,m_,h_] := SelectFirst[d[m]["first"],First[#]===h&,{h,0,0}];
mixedSets[base_] := AssociationMap[Function[m,AssociationThread[widths,
  #[m]["prefixes"]& /@ base["cases"]]],Keys[tasks]];
taskQ[d_,m_,previous_] := With[{a=d[m],hs=endings[d,m]},
  MatchQ[a["first"],{{_Integer,_Integer,_Integer}..}] && OrderedQ[hs] && DuplicateFreeQ[hs] &&
  AllTrue[a["first"],0<First[#]<2^d["width"] && #[[2]]>0 && 0<=Last[#]<=#[[2]]&] &&
  a["pairs"]===Total[a["first"][[All,2]]] && a["cores"]===Length[DeleteDuplicates[core /@ hs]] &&
  a["reused"]===Length[Intersection[hs,previous]]];
zeroQ[w_,{k_,j_,hits_,opps_,h_}] := 0<=opps<=hits<2^(w-j) && 0<=h<2^(w-j) &&
  (opps===0)===(h===0);
reportQ[r_] := AssociationQ[r] && r["format"]==="oel.d210.continuations.v1" &&
  r["code"]===14031 && MatchQ[r["cases"],{__Association}] && Lookup[r["cases"],"width"]===widths &&
  With[{ds=AssociationThread[widths,r["cases"]]},AllTrue[widths,Function[w,With[{zs=ds[w]["zeros"]},
    MatchQ[zs,{{_Integer,_Integer,_Integer,_Integer,_Integer}..}] &&
    zs[[All,1;;2]]===Subsets[Range[0,w-1],{2}] && AllTrue[zs,zeroQ[w,#]&] &&
    AllTrue[Keys[tasks],taskQ[ds[w],#,If[w===4,{},endings[ds[w-1],#]]]&]]]]];
D210ContinuationsData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]] && digest[d]===published,d,$Failed]]],$Failed]];

(* Bit h-1 marks a completion with this label. Non-hits and high parts
   beyond the width both have no bits set. Intersect only common h. *)
mask[labels_,u_] := FromDigits[Reverse[Boole[#===u]& /@ labels],2];
profile[w_,{k_,p_},m_,limit_:Infinity] := Module[{labels},
  labels=Table[answers[p+2^k h][m],{h,Min[limit,2^(w-k)-1]}];
  mask[labels,#]& /@ If[m==="route",{1,2},{0,1,2}]];
both[a_,b_] := BitAnd[BitOr@@a,BitOr@@b];
different[a_,b_] := BitXor[both[a,b],BitOr@@MapThread[BitAnd,{a,b}]];
firstH[0]=0;
firstH[bits_] := 1+IntegerExponent[bits,2];
another[w_,vs_,m_,h_] := Module[{top=2^(w-Max[vs[[All,1]]])-1,t=h+1},
  While[t<=top && !separates[vs,t,m],++t];If[t<=top,t,0]];

(* Only read through the chosen h before filtering candidate pairs.
   For each match, stop at the next distinction or exhaust the window. *)
atEnding[w_,vs_,m_,h_] := atEnding[w,vs,m,h]=Module[{eligible,masks,ids},
  eligible=Select[vs,2^(w-First[#])>h&];
  masks=profile[w,#,m,h]& /@ eligible;
  ids=Select[Subsets[Range[Length[eligible]],{2}],firstH[different@@masks[[#]]]===h&];
  Map[Function[idx,With[{pair=eligible[[idx]]},{pair,another[w,pair,m,h]}]],ids]];
zeroRow[d_,k_,j_] := SelectFirst[d["zeros"],Take[#,2]==={k,j}&];
zeroPair[k_,j_] := {{k,0},{j,0}};
zeroDefault[{k_,j_,hits_,_,h_},w_] := Which[h>0,h,hits===0,1,True,
  SelectFirst[Range[2^(w-j)-1],Function[t,AllTrue[{k,j},answers[2^# t]["route"]=!=None&]],1]];

jump[x_,go_] := Button[Style[x,Bold,teal],go,Appearance->"Frameless"];
SetAttributes[jump,HoldRest];
usedAt[ds_,m_,h_] := Select[widths,MemberQ[endings[ds[#],m],h]&];
recurrence[ds_,w_,m_,h_,open_] := With[{row=usageRow[ds[w],m,h]},
  Column[{
    title["Which endings recur as the width increases?"],
    line["A reader sees the low bits first. Append the same positive high part h to two prefixes. Route asks how each input first reaches zero. Clock asks for the starting phase of a three-phase clock. Count a distinction only when both inputs hit zero."],
    line["Each pair in the saved D2.9 set uses the smallest h giving different answers. Only counts pairs with no other separating h at that width. Choose an ending above or click a count to open its pairs."],
    table[{"Bits","Pairs","Distinct h","Reused","Odd parts","Only pairs",Row[{"First ",h}],Row[{"Only ",h}]},
      Table[With[{n=v,a=ds[v][m],r=usageRow[ds[v],m,h]},
        {If[n===w,Style[n,Bold,colors[m]],n],a["pairs"],Length[a["first"]],If[n===4,"—",a["reused"]],
          a["cores"],Total[a["first"][[All,3]]],
          If[r[[2]]===0,"—",jump[r[[2]],open[n,h,False]]],
          If[r[[3]]===0,"—",jump[r[[3]],open[n,h,True]]]}],{v,widths}],Center],
    line[hint["Reused counts distinct first endings that were also first at the previous width. The prefix pairs can change. Removing all factors of two groups endings that differ by a binary shift."]],
    note[Row[{"At ",w," bits, ",h," is first for ",row[[2]]," pairs and the only choice for ",row[[3]],
      ". Its odd part is ",core[h],". The other first choices depend on trying smaller integers first."}]],
    line[hint["Any fixed list of r endings gives at most 2ʳ route signatures or 3ʳ phase signatures after filling missing answers. The finite table leaves open whether a rule supplies new endings at every scale."]]
  },Spacings->.7]];
endingRow[ds_,w_,m_,{h_,n_,u_},open_] := {
  jump[h,open[w,h,False]],mono[highWord[h]],core[h],
  Row[usedAt[ds,m,h],"  "],jump[n,open[w,h,False]],If[u===0,0,jump[u,open[w,h,True]]]};
endingView[ds_,w_,m_,open_] := With[{a=ds[w][m]},
  Column[{
    title[Row[{tasks[m],"   •   ",Length[a["first"]]," distinct first endings at ",w," bits"}]],
    line["The table lists every first ending in numerical order. The bits are in reading order, lowest first. A 0 added on the left doubles h and preserves its odd part. The width column tracks where that exact h comes first for some pair."],
    Row[{hint["Pairs"],a["pairs"],hint["Pairs with one choice"],Total[a["first"][[All,3]]],
      hint["Distinct endings required by those pairs"],Count[a["first"],{_,_,_?Positive}]},Spacer[10]],
    Pane[table[{"h","Bits","Odd part","Widths using h","First","Only"},
      endingRow[ds,w,m,#,open]& /@ a["first"],Center],ImageSize->{750,UpTo[395]},Scrollbars->Automatic],
    line[hint["Click h or First for all pairs using that ending first. Click Only for pairs with no alternative within the width limit. The list of first endings need not be the smallest list that works."]]
  },Spacings->.9]];

group[vs_,w_,m_,h_,only_] := With[{ps=atEnding[w,vs,m,h]},
  If[only,Select[ps,Last[#]===0&],ps]];
pairInfo[vs_,w_,m_,h_,only_,i_,entry_,go_] := Module[{ps=group[vs,w,m,h,only],pair,t},
  If[!Between[i,{1,Length[ps]}],Return[note["Select an available pair."]]];
  {pair,t}=ps[[i]];
  Column[{
    Row[{Style[tasks[m],Bold,colors[m]],hint["Pair"],i,hint["of"],Length[ps],
      hint["Smallest separating h"],h,If[t===0,Style["Only choice at this width",Bold,rust],
        Row[{hint["Next separating h"],Style[t,Bold,teal]},Spacer[9]]]},Spacer[10]],
    pairView[w,pair,m,If[entry==="",ToString[h],entry],go]
  },Spacings->.8]];
zeroInfo[d_,k_,j_,entry_,go_] := With[{w=d["width"],z=zeroRow[d,k,j]},
  Column[{
    title["Can the reader tell two runs of zeros apart?"],
    line["After k or j zero bits, append the same h to make 2ᵏ h and 2ʲ h. A length of zero means the empty prefix. The counts below concern Route. The paths also show the two phases."],
    table[{"Lengths","Available h","Both hit zero","Opposite entrances","First opposite h"},
      {{Row[{k," and ",j}],2^(w-j)-1,z[[3]],z[[4]],If[z[[5]]===0,"—",z[[5]]]}},Center],
    line[hint[Which[z[[5]]>0,"Automatic starts at the first opposite pair. Try another h to compare the paths.",
      z[[3]]>0,"No opposite entrances in this window. Automatic shows the first h with both hits. Larger inputs remain open.",
      True,"No h makes both paths hit zero in this window. Automatic shows h = 1. Larger inputs remain open."]]],
    pairView[w,zeroPair[k,j],"route",If[entry==="",ToString[zeroDefault[z,w]],entry],go]
  },Spacings->.72]];

(* The fixed six-zero example has its own controls. Lifted inputs never
   contribute to the panel, even if they happen to fit in sixteen bits. *)
trace=OrbitEvolutionLab`D29Routes`Private`trace;
positions=Range[0,12];
inverse[y_Integer?Positive] := Module[{t=y,q=0,b,x=0,place=1},
  While[t>0 || q=!=0,
    b=Mod[t,2];x+=place BitXor[b,Boole[q=!=0]];place*=2;
    q=If[b===0,0,Mod[q+1,3]];t=Quotient[t,2]];x];
lift[k_] := Module[{m=k+Mod[k,2],hs,h,xs,ts},
  hs=NestList[inverse,9,m];h=2^(m-k) Last[hs];
  xs=h 2^{k,k+6};ts=trace /@ xs;
  <|"steps"->m,"high"->h,"chain"->hs,"starts"->xs,"paths"->Lookup[ts,"path"],"routes"->Lookup[ts,"route"],
    "phases"->Lookup[ts,"clock"]|>];
liftView[k_] := Module[{a=lift[k],m,xs,paths,bits},
  m=a["steps"];xs=a["starts"];paths=a["paths"];bits=IntegerLength[Last[xs],2];
  Column[{
    title["Moving a six-bit gap to a new position"],
    line["Start with 9 and 576. They first enter zero through different values. For prefixes of K and K + 6 zeros, round K up to the nearest even m. Take m inverse steps under A, the unshifted scanner of 1494."],
    Row[{hint["m"],m,hint["Inverse steps"],mono[Row[a["chain"]," → "]]},Spacer[9]],
    line[If[OddQ[k],"K is odd. Double the last result to get h. The extra low zero in h gives the same two starts as the next even position.",
      "K is even. Append the last result as h after each prefix."]],
    table[{"Zeros","Shared h","Start","After m ticks","Via","Phase"},
      Table[{k+6 (i-1),a["high"],xs[[i]],Style[paths[[i,m+1]],Bold,teal],a["routes"][[i]],a["phases"][[i]]},{i,2}],Center],
    line[hint[Row[{"These fixed examples are separate from the counts. The larger input needs ",bits,
      " bits",If[bits>16,", beyond the 16-bit panel.","."]," The panel’s width control does not apply here."}]]],
    Pane[table[{"Tick","Shorter prefix","Longer prefix"},
      Table[Prepend[Table[If[t<Length[path],Style[path[[t+1]],If[t===m,teal,navy],If[t===m,Bold,Plain]],"—"],
        {path,paths}],t],{t,0,Max[Length /@ paths]-1}],Center],ImageSize->{740,UpTo[330]},Scrollbars->Automatic],
    note["Both paths recover 9 and 576 at the highlighted tick. This works at every position because m is even. A single fixed gap still leaves other pairs of lengths to distinguish."]
  },Spacings->.8]];

missing[file_] := Column[{Style["Could not verify the two published panels.",Bold,rust],
  line["Keep D29Routes.wl, D28Clocks.wl and D24Evolution.wl beside this viewer. Restore d29-routes.json and d210-continuations.json in examples/d2."],mono[file]}];
panel[data_,base_,file_] := With[{ds=AssociationThread[widths,data["cases"]],sets=mixedSets[base]},
  DynamicModule[{tab="Recurrence",w=16,m="route",h=1,only=False,i=1,k=0,j=6,entry="",seed="9",pos=6},
    Column[{
      SetterBar[Dynamic[tab,(tab=#;entry="")&],tabs],
      Dynamic[If[tab==="Lift",
        Row[{hint["Shorter length K"],SetterBar[Dynamic[pos],positions]},Spacer[10]],
        Row[{hint["Maximum width"],SetterBar[Dynamic[w,(w=#;If[!MemberQ[endings[ds[w],m],h],h=1];
          k=Min[k,w-2];j=Min[j,w-1];only=False;i=1;entry="";seed="9")&],widths]},Spacer[10]]],
        TrackedSymbols:>{tab}],
      Dynamic[Module[{r=usageRow[ds[w],m,h],n,pick},
        n=If[only,Last[r],r[[2]]];
        pick=(k=#1;j=#2;entry="")&;
        Switch[tab,
          "Recurrence"|"Endings"|"Pair",Column[{
            Row[{SetterBar[Dynamic[m,(m=#;If[!MemberQ[endings[ds[w],m],h],h=1];i=1;entry="";only=False)&],Normal[tasks]],
              If[tab==="Endings",Nothing,Row[{hint["First h"],
                PopupMenu[Dynamic[h,(h=#;i=1;entry="";only=False)&],endings[ds[w],m]],
                hint["Bits"],mono[highWord[h]]},Spacer[9]]]},Spacer[20]],
            If[tab=!="Pair",Nothing,Row[{
              If[Last[r]===0,hint["All have alternatives"],
                SetterBar[Dynamic[only,(only=#;i=1;entry="")&],{False->"All",True->"Only choice"}]],
              hint["Pair"],If[n===1,Nothing,Row[{Button["‹",i=Max[1,i-1];entry=""],
                Slider[Dynamic[i,(i=#;entry="")&],{1,n,1},ImageSize->175,ContinuousAction->False],
                Button["›",i=Min[n,i+1];entry=""]},Spacer[5]]],hint[Row[{i," / ",n}]]
            },Spacer[10]]]},Spacings->.7],
          "Zero prefixes",Row[{hint["k"],PopupMenu[Dynamic[k,(k=#;j=Max[k+1,j];entry="")&],Range[0,w-2]],
            hint["j"],PopupMenu[Dynamic[j,(j=#;entry="")&],Range[k+1,w-1]],
            If[w>6,Button["0 and 6",pick[0,6]],Nothing],If[w>12,Button["0 and 12",pick[0,12]],Nothing],
            If[w>12,Button["6 and 12",pick[6,12]],Nothing]},Spacer[10]],
          "Orbit",Row[{hint["Start"],InputField[Dynamic[seed],String,FieldSize->9,ContinuousAction->False],
            hint[Row[{"Maximum ",2^w-1}]]},Spacer[8]],
          "Lift",""]
      ],TrackedSymbols:>{tab,w,m,h,only,i,k,j}],
      Dynamic[If[MemberQ[{"Pair","Zero prefixes"},tab],
        Row[{hint["Try another h"],InputField[Dynamic[entry],String,FieldSize->7,ContinuousAction->False],
          Button["Automatic",entry=""],hint["Enter a decimal integer and press Return."]},Spacer[8]],""],
        TrackedSymbols:>{tab}],
      Dynamic[Module[{open,go,x},
        open=(w=#1;h=#2;only=#3;i=1;k=0;j=Min[6,w-1];entry="";seed="9";tab="Pair")&;
        go=(seed=ToString[#];tab="Orbit")&;
        Switch[tab,
          "Recurrence",recurrence[ds,w,m,h,open],
          "Endings",endingView[ds,w,m,open],
          "Pair",pairInfo[sets[m][w],w,m,h,only,i,entry,go],
          "Zero prefixes",zeroInfo[ds[w],k,j,entry,go],
          "Orbit",x=seedValue[seed,w];If[x===$Failed,Style[Row[{"Enter a positive decimal integer up to ",2^w-1,"."}],rust],orbitView[x]],
          "Lift",liftView[pos]]
      ],TrackedSymbols:>{tab,w,m,h,only,i,k,j,entry,seed,pos},SynchronousUpdating->False],
      Tooltip[hint["Offline    •    The selected paths run locally. The two published panels stay unchanged."],file]
    },Spacings->.75]]];
D210ContinuationsView[path_String:reportFile] := With[{d=D210ContinuationsData[path],base=OrbitEvolutionLab`D29Routes`D29RoutesData[]},
  If[MemberQ[{d,base},$Failed],missing[path],panel[d,base,path]]];
End[];
EndPackage[];
