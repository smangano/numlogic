(* D2.12. Compare readers on the same canonical inputs and reuse D2.9
   trajectories. Only the order seen by the reader changes. *)
BeginPackage["OrbitEvolutionLab`D212Directions`"];
D212DirectionsData::usage="D212DirectionsData[] checks the published comparisons for reader direction on scanner 14031.";
D212DirectionsView::usage="D212DirectionsView[] opens the matched comparisons, common suffixes and first-zero paths.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D29Routes.wl"}]];
digest=OrbitEvolutionLab`D29Routes`Private`digest;
table=OrbitEvolutionLab`D29Routes`Private`table;
title=OrbitEvolutionLab`D29Routes`Private`title;
line=OrbitEvolutionLab`D29Routes`Private`line;
mono=OrbitEvolutionLab`D29Routes`Private`mono;
hint=OrbitEvolutionLab`D29Routes`Private`hint;
note=OrbitEvolutionLab`D29Routes`Private`note;
navy=OrbitEvolutionLab`D29Routes`Private`navy;
teal=OrbitEvolutionLab`D29Routes`Private`teal;
rust=OrbitEvolutionLab`D29Routes`Private`rust;
violet=OrbitEvolutionLab`D29Routes`Private`violet;
mint=OrbitEvolutionLab`D29Routes`Private`mint;
sky=OrbitEvolutionLab`D29Routes`Private`sky;
widths=OrbitEvolutionLab`D29Routes`Private`widths;
tasks=OrbitEvolutionLab`D29Routes`Private`tasks;
rows=OrbitEvolutionLab`D29Routes`Private`rows;
cap=OrbitEvolutionLab`D29Routes`Private`cap;
answers=OrbitEvolutionLab`D29Routes`Private`answers;
trace=OrbitEvolutionLab`D29Routes`Private`trace;
conflict=OrbitEvolutionLab`D29Routes`Private`conflict;
orbitView=OrbitEvolutionLab`D29Routes`Private`orbitView;
seedValue=OrbitEvolutionLab`D29Routes`Private`seedValue;
display=OrbitEvolutionLab`D29Routes`Private`display;
separation=OrbitEvolutionLab`D29Routes`Private`separation;
pathText=OrbitEvolutionLab`D29Routes`Private`pathText;
cutSet=OrbitEvolutionLab`D29Routes`Private`cutSet;
cutValues=OrbitEvolutionLab`D29Routes`Private`cutValues;
best=OrbitEvolutionLab`D29Routes`Private`best;
lower=OrbitEvolutionLab`D29Routes`Private`lower;
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d212-directions.json"}]];
published="7717738fea5e17ab1a881423cdfb76b3760ba6b12ec90eb4d8aebb4d5e3efe74";
dirs=<|"low"->"Low first","high"->"High first"|>;
modes=<|"full"->"Allow empty","nonempty"->"Nonempty only"|>;
colors=<|"low"->teal,"high"->violet|>;
tabs={"Bounds","Cuts","Pair","Orbit"};
lastCut[w_,mode_] := w-Boole[mode==="nonempty"];
canonical[{k_,p_}] := p>0 && IntegerLength[p,2]===k;
prefixQ[v_,w_,mode_,dir_] := MatchQ[v,{_Integer,_Integer}] && 0<=First[v]<=lastCut[w,mode] &&
  0<=Last[v]<2^First[v] && (First[v]===0 || canonical[v] || dir==="low");
setQ[a_,w_,mode_,dir_] := With[{vs=a["prefixes"],top=a["upper"]},
  MatchQ[vs,{__List}] && DuplicateFreeQ[vs] && AllTrue[vs,prefixQ[#,w,mode,dir]&] &&
  IntegerQ[top] && Length[vs]<=top];
panelQ[a_,w_,mode_,dir_] := With[{cs=a["cuts"]},
  MatchQ[cs,{__Association}] && Lookup[cs,"k"]===Range[0,lastCut[w,mode]] &&
  AllTrue[Keys[tasks],Function[m,setQ[a[m],w,mode,dir] && best[a,m]<=lower[a,m] &&
    AllTrue[cs,Function[c,setQ[c[m<>"Proof"],w,mode,dir] &&
      c[m]===Length[cutSet[c,m]] && AllTrue[cutSet[c,m],First[#]===c["k"]&]]]]]];
caseQ[d_] := With[{w=d["width"],c=d["counts"]},
  MatchQ[c,{_Integer,_Integer,_Integer,_Integer}] && Min[c]>=0 && Total[c]===2^w-1 &&
  AllTrue[Keys[modes],Function[s,AllTrue[Keys[dirs],panelQ[d[s][#],w,s,#]&]]]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d212.directions.v1" && d["code"]===14031 &&
  d["limit"]===cap && d["rows"]===rows && MatchQ[d["cases"],{__Association}] &&
  Lookup[d["cases"],"width"]===widths && AllTrue[d["cases"],caseQ];
D212DirectionsData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>32*2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]] && digest[d]===published,d,$Failed]]],$Failed]];

(* A suffix is {number of bits, value}. The fixed length preserves zeros
   after a high-first prefix. Both completed words must be canonical. *)
word[{0,0},_]="ε";
word[{n_,p_},"low"] := StringReverse[IntegerString[p,2,n]];
word[{n_,p_},"high"] := IntegerString[p,2,n];
complete[{k_,p_},{n_,v_},"low"] := p+2^k v;
complete[{k_,p_},{n_,v_},"high"] := 2^n p+v;
emptyQ[vs_,mode_] := mode==="full" && AllTrue[vs,canonical];
limit[w_,vs_] := w-Max[vs[[All,1]]];
trial[vs_,s_,dir_,m_] := With[{xs=complete[#,s,dir]& /@ vs},
  conflict[answers[First[xs]],answers[Last[xs]],m]];
suffix[w_,vs_,mode_,dir_,m_] := Module[{leading=dir==="low" || MemberQ[vs,{0,0}]},
  If[emptyQ[vs,mode] && trial[vs,{0,0},dir,m],Return[{0,0}]];
  Catch[Do[If[trial[vs,{n,v},dir,m],Throw[{n,v}]],
    {n,1,limit[w,vs]},{v,If[leading,2^(n-1),0],2^n-1}];
  None]];
manual[w_,vs_,mode_,dir_,"ε"] := If[emptyQ[vs,mode],{0,0},$Failed];
manual[w_,vs_,mode_,dir_,s_String] := Module[{n=StringLength[s],v},
  If[n>limit[w,vs] || !StringMatchQ[s,RegularExpression["[01]+"]],Return[$Failed]];
  v=FromDigits[If[dir==="low",StringReverse[s],s],2];
  If[(dir==="low" || MemberQ[vs,{0,0}]) && !canonical[{n,v}],$Failed,{n,v}]];
inspect[w_,vs_,mode_,dir_,m_,entry_] := Module[{s,xs},
  s=If[entry==="",suffix[w,vs,mode,dir,m],manual[w,vs,mode,dir,entry]];
  If[MemberQ[{$Failed,None},s],Return[$Failed]];
  xs=complete[#,s,dir]& /@ vs;
  <|"suffix"->s,"inputs"->xs,"traces"->(trace /@ xs)|>];

(* Use different markers so coinciding curves remain visible. *)
trend[xs_,series_,selected_,label_] := Module[{top=Max[Values[series]],pts},
  pts[m_] := Transpose[{xs,series[m]}];
  Graphics[{
    {sky,Rectangle[{selected-.28,0},{selected+.28,top}]},
    {GrayLevel[.9],Table[Line[{{First[xs],y},{Last[xs],y}}],{y,0,top,Ceiling[top/5]}]},
    {teal,AbsoluteThickness[2],Line[pts["low"]],AbsolutePointSize[11],Point[pts["low"]]},
    {violet,AbsoluteThickness[1.8],Dashed,Line[pts["high"]],AbsolutePointSize[6],Point[pts["high"]]}},
    Frame->True,FrameLabel->{label,"State lower bound"},FrameStyle->navy,
    FrameTicks->{{Range[0,top,Ceiling[top/5]],None},{xs,None}},
    PlotRange->{{First[xs]-.35,Last[xs]+.35},{0,top}},PlotRangePadding->Scaled[.055],
    Background->White,ImageSize->700,AspectRatio->.28]];
legend=Row[{Style["Low first    ━━",Bold,teal],Style["High first    ┅┅",Bold,violet]},Spacer[30]];
intervals[a_,b_,m_] := Which[
  lower[a,m]>b[m]["upper"],"The intervals are disjoint. The largest low-first clique is strictly larger on this sample.",
  lower[b,m]>a[m]["upper"],"The intervals are disjoint. The largest high-first clique is strictly larger on this sample.",
  lower[a,m]===a[m]["upper"]===lower[b,m]===b[m]["upper"],"Both directions attain the same maximum clique size here.",
  True,"The intervals overlap. They do not establish which direction has a larger maximum clique."];
rule[mode_] := If[mode==="full",
  "A suffix may be empty only when both prefixes are already complete positive binary words. Then their required answers alone can separate them.",
  "Every comparison adds at least one bit. Low first in this mode uses the same suffix rule as D2.9."];
bestK[d_,m_] := First[FirstPosition[cutValues[d,m],best[d,m]]]-1;
inherited[d_,m_] := Table[With[{old=lower[d["nonempty"][r],m],new=lower[d["full"][r],m]},
  If[old<=new,Nothing,line[Style[Row[{dirs[r]," found ",new," prefixes directly. The ",old,
    " from Nonempty only still work here. The search has a finite budget, so keep the stronger lower bound of ",old,"."}],Bold,colors[r]]]]],{r,Keys[dirs]}];
summary[ds_,w_,mode_,m_,open_,cuts_] := With[{d=ds[w][mode]},
  Column[{
    title[Row[{tasks[m],"   •   How does the reading direction change the bound?"}]],
    line["Read each start in binary without extra high zeros. Both readers must label exactly the same first hits. A common suffix that forces two answers means the reader must remember which prefix came first."],
    legend,trend[widths,AssociationMap[Function[r,lower[#[mode][r],m]& /@ Values[ds]],Keys[dirs]],w,"Maximum input width"],
    table[{"Reader","Direct lower bound","Clique ceiling","Best one cut","Cut k",""},
      Table[With[{r=u,a=d[u]}, {Style[dirs[r],Bold,colors[r]],Style[lower[a,m],Bold,colors[r]],
        a[m]["upper"],Button[best[a,m],cuts[bestK[a,m]]],bestK[a,m],Button["Inspect pair",open[r,False]]}],
        {u,Keys[dirs]}],Center],
    line[hint["Each saved set is a clique. Every pair has a distinguishing suffix. A graph coloring gives a ceiling on the size of such a set in this sample. It supplies no reader construction."]],
    If[mode==="full",Sequence@@inherited[ds[w],m],Nothing],
    note[intervals[d["low"],d["high"],m]],line[hint[rule[mode]]],
    table[{"Positive starts","Via 1","Via 2","Other cycle","Unresolved"},
      {Prepend[ds[w]["counts"],2^w-1]},Center],
    line[hint["D2.11 proved a 401-state lower bound for both low-first tasks with starts outside this panel. Those witnesses use longer inputs. This comparison keeps the inputs fixed through 16 bits."]]
  },Spacings->.68]];
cutsView[d_,mode_,m_,k_,open_] := With[{a=d[mode],w=d["width"]},
  Column[{
    title[Row[{tasks[m],"   •   Compare after exactly ",k," bits"}]],
    line["A cut fixes the number of bits already read. Low first leaves the high bits to append. High first leaves the low bits, which can contain zeros anywhere."],
    legend,trend[Range[0,lastCut[w,mode]],AssociationMap[cutValues[a[#],m]&,Keys[dirs]],k,"Bits already read (k)"],
    table[{"Reader","At cut k","Clique ceiling","Across cuts",""},
      Table[With[{r=u,b=a[u]["cuts"][[k+1]]},{Style[dirs[r],Bold,colors[r]],b[m],b[m<>"Proof"]["upper"],
        lower[a[r],m],If[b[m]===1,hint["One prefix"],Button["Inspect pair",open[r,True]]]}],{u,Keys[dirs]}],Center],
    line[hint["The ceiling here applies to this cut only. Across cuts uses the saved set where prefixes can have different lengths."]],
    note[rule[mode]],line[hint["At cut zero there is only the empty prefix. At the width limit only an empty suffix can fit."]]
  },Spacings->.85]];

row[p_,s_,dir_,x_,t_,go_] := {First[p],Last[p],
  Row[{Style[word[p,dir],Bold,navy]," │ ",Style[word[s,dir],Bold,teal]},BaseStyle->{FontFamily->"Menlo",FontSize->13}],
  Button[Style[x,teal,Bold],go[x],Appearance->"Frameless"],
  If[t["route"]===None,"—",t["ticks"]],display[t["route"]],display[t["clock"]]};
partial[{n_,v_},q_,"low"] := {q,Mod[v,2^q]};
partial[{n_,v_},q_,"high"] := {q,Quotient[v,2^(n-q)]};
appendSteps[vs_,s_,dir_] := OpenerView[{"Append one suffix bit at a time",
  Column[{line[hint["Each row shows the two values so far. Only the final row supplies inputs to the test."]],
    Pane[table[{"Bits read","Suffix so far","First value","Second value"},
      Table[With[{a=partial[s,q,dir]},Join[{q,mono[word[a,dir]]},complete[#,a,dir]& /@ vs]],{q,0,First[s]}],Center],
        ImageSize->{720,UpTo[190]},Scrollbars->Automatic]}]},False];
pairView[w_,vs_,mode_,dir_,m_,entry_,go_] := Module[{z=inspect[w,vs,mode,dir,m,entry],s,xs,ts,a,b},
  If[z===$Failed,Return[note[If[entry==="","Could not reconstruct this pair.",
    Row[{"Enter at most ",limit[w,vs]," binary digits in reading order. ",
      If[dir==="low","A nonempty suffix must end in 1. ","A complete high-first word must start with 1. "],
      If[emptyQ[vs,mode],"The empty suffix ε is also valid.","The suffix must be nonempty."]," Select Automatic to reset."}]]]]];
  s=z["suffix"];xs=z["inputs"];ts=z["traces"];{a,b}=ts;
  Column[{
    title[Row[{dirs[dir],"    •    ",tasks[m],"    •    Shared suffix ",mono[word[s,dir]]}]],
    line[If[dir==="low","Start with the k low bits of p, in reverse binary order. Append the high bits of v to get x = p + 2ᵏ v. A nonempty suffix ends in 1.",
      "Start with the k high bits of p. Append exactly n low bits of v to get x = 2ⁿ p + v. Keep all zeros in these n positions."]],
    Row[{hint["Suffix length n"],First[s],hint["Value v"],Last[s],hint["Maximum length"],limit[w,vs],
      hint["Empty allowed"],If[emptyQ[vs,mode],"Yes","No"]},Spacer[9]],
    table[{"k","p","Prefix │ suffix","Input","Ticks to 0","Via","Phase"},
      MapThread[row[#1,s,dir,#2,#3,go]&,{vs,xs,ts}],Center],
    line[hint["Read the displayed bits from left to right. ε means no bits. Click either input for its full orbit."]],
    If[First[s]>0,appendSteps[vs,s,dir],hint["Both words finish at the prefix boundary. No further bits are needed."]],
    Column[pathText /@ ts,Spacings->.6],
    Row[{hint["Route"],separation[a,b,"route"],Spacer[22],hint["Clock"],separation[a,b,"clock"]},Spacer[9]],
    note[Which[a[m]===None || b[m]===None,"At least one path lacks a first hit in this sample. It gives no forced answer here.",
      conflict[a,b,m],"Different answers force different states after the two prefixes. Once the reader is in the same state, it cannot tell the prefixes apart from a common suffix.",
      True,"This choice forces equal answers for the selected task. Use Automatic to see a distinguishing suffix."],If[conflict[a,b,m],mint,sky]],
    line[hint["Via is the last positive value before the first zero. With phase 0 at zero, a first hit at tick t forces the starting phase −t modulo three."]]
  },Spacings->.73]];

available[d_,m_,True,k_] := cutSet[d["cuts"][[k+1]],m];
available[d_,m_,False,_] := d[m]["prefixes"];
choices[vs_,dir_] := MapIndexed[First[#2]->Row[{First[#2],"   ",mono[word[#1,dir]]}]&,vs];
panel[$Failed,file_] := Column[{Style["Could not verify the direction report.",Bold,rust],
  line["Restore examples/d2/d212-directions.json and keep D29Routes.wl, D28Clocks.wl and D24Evolution.wl beside this viewer."],mono[file]}];
panel[data_,file_] := With[{ds=AssociationThread[widths,data["cases"]]},
  DynamicModule[{tab="Bounds",w=16,mode="full",m="route",dir="low",fixed=False,k=8,i=1,j=2,entry="",seed="6"},
    Column[{
      Row[{SetterBar[Dynamic[tab],tabs],SetterBar[Dynamic[m,(m=#;i=1;j=2;entry="")&],Normal[tasks]],
        SetterBar[Dynamic[mode,(mode=#;k=Min[k,lastCut[w,mode]];i=1;j=2;entry="")&],Normal[modes]]},Spacer[14]],
      Row[{hint["Maximum width"],SetterBar[Dynamic[w,(w=#;k=Min[k,lastCut[w,mode]];i=1;j=2;entry="";seed="6")&],widths]},Spacer[10]],
      Dynamic[Module[{vs=available[ds[w][mode][dir],m,fixed,k],opts,cut},
        cut=Row[{hint["Cut k"],PopupMenu[Dynamic[k,(k=#;i=1;j=2;entry="")&],Range[0,lastCut[w,mode]]]},Spacer[7]];
        Switch[tab,
          "Bounds","",
          "Cuts",Row[{cut,Slider[Dynamic[k,(k=#;i=1;j=2;entry="")&],{0,lastCut[w,mode],1},ImageSize->270]},Spacer[10]],
          "Pair",opts=choices[vs,dir];Column[{
            Row[{SetterBar[Dynamic[dir,(dir=#;i=1;j=2;entry="")&],Normal[dirs]],
              SetterBar[Dynamic[fixed,(fixed=#;i=1;j=2;entry="")&],{False->"Across cuts",True->"Single cut"}],
              If[fixed,cut,Nothing]},Spacer[12]],
            If[Length[vs]<2,Nothing,Row[{hint["Prefixes"],PopupMenu[Dynamic[i,(i=#;entry="")&],Delete[opts,j]],
              PopupMenu[Dynamic[j,(j=#;entry="")&],Delete[opts,i]],hint[Row[{"of ",Length[vs]}]]},Spacer[9]]],
            If[Length[vs]<2,Nothing,Row[{hint["Try suffix bits"],
              InputField[Dynamic[entry],String,FieldSize->17,ContinuousAction->False],
              Button["Automatic",entry=""],If[emptyQ[vs[[{i,j}]],mode],Button["Empty ε",entry="ε"],Nothing],
              hint["Enter bits and press Return."]},Spacer[8]]]
          },Spacings->.7],
          "Orbit",Row[{hint["Start"],InputField[Dynamic[seed],String,FieldSize->8,ContinuousAction->False],
            hint["The scanner always runs low first. Direction changes only the reader."]},Spacer[9]]]
      ],TrackedSymbols:>{tab,w,mode,m,dir,fixed,k,i,j}],
      Dynamic[Module[{d=ds[w],open,vs,x},
        open=(dir=#1;fixed=#2;i=1;j=2;entry="";tab="Pair")&;
        Switch[tab,
          "Bounds",summary[ds,w,mode,m,open,(k=#;i=1;j=2;entry="";tab="Cuts")&],
          "Cuts",cutsView[d,mode,m,k,open],
          "Pair",vs=available[d[mode][dir],m,fixed,k];If[Length[vs]<2,
            note["Only one prefix occurs in this set. Choose a different cut or switch to Across cuts."],
            pairView[w,vs[[{i,j}]],mode,dir,m,entry,(seed=ToString[#];tab="Orbit")&]],
          "Orbit",x=seedValue[seed,w];If[x===$Failed,
            Style[Row[{"Enter a positive decimal integer up to ",2^w-1,"."}],rust],orbitView[x]]]
      ],TrackedSymbols:>{tab,w,mode,m,dir,fixed,k,i,j,entry,seed}],
      Tooltip[hint["Offline    •    Saved prefix sets from the 14031 panel    •    The selected paths run locally."],file]
    },Spacings->.8]]];
D212DirectionsView[path_String:reportFile] := panel[D212DirectionsData[path],path];
End[];
EndPackage[];
