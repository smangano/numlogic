(* Public D2.21 report. All inputs are digits or bounded menu choices.
   The local traces below never invoke the search or the proof library. *)
BeginPackage["OrbitEvolutionLab`D221Depth`"];
D221DepthData::usage="D221DepthData[] reads the published D2.21 search and checks the selected readers.";
D221DepthView::usage="D221DepthView[] explores insertions, reader traces, orbits and sampled inequalities on 40338.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D220Search.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d221.json"}]];
published="8e0dbdf408df287189e2ec82defd5f3b2be14f8e943bdc38b78e115ddd0f94fa";
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
good=OrbitEvolutionLab`D220Search`Private`good;
insert=OrbitEvolutionLab`D220Search`Private`insert;
score=OrbitEvolutionLab`D220Search`Private`score;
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
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
tabs={"Search","Orbit","Insert W","Bit reader","Challenges"};
modes={"padded","finite"};
seed[s_] := If[StringQ[s] && StringMatchQ[s,RegularExpression["[0-9]{1,12}"]] && good[FromDigits[s]],
   FromDigits[s],$Failed];
short[x_] := With[{s=ToString[x]},If[StringLength[s]<=12,x,
   Tooltip[mono[StringTake[s,6]<>"…"<>StringTake[s,-4]],s]]];

(* Strip one matched low suffix at a time, restoring the original low pair. *)
depth[b_,x_] := Module[{v=x,k=0,n=2^(2+b["length"]),r},
  While[True,
    r=FirstCase[b["map"],{u_,a_}/;a===Mod[v,n]:>u,None];
    If[r===None,Break[]];v=4 Quotient[v,n]+r;k++];
  k];

(* The table encodes an edge as twice the next state plus its charge.
   A stop reads a bit but neither charges it nor advances to a new state. *)
read[r_,mode_,x_] := Module[{s=r["start"][[Mod[x,4]]],w=bits[Quotient[x,4]],a,b,t={}},
  Do[b=If[i>Length[w],0,w[[i]]];a=r["edges"][[1+2s+b]];
    AppendTo[t,{i-1,If[i>Length[w],"padding","written"],b,s,
      If[a<0,"stop",Quotient[a,2]],If[a<0,0,Mod[a,2]]}];
    If[a<0,Break[]];s=Quotient[a,2],
    {i,Length[w]+If[mode==="padded",Length[r["edges"]]/2,0]}];
  t];
measure[None,_,_] := "—";
measure[r_Association,mode_,x_] := Total[Last /@ read[r,mode,x]];
winner[d_,mode_] := First[d["arms"][mode]["fits"],None];
orbit[d_,x_,j_] := NestList[tick[d["rows"],#]&,x,j];
values[d_,x_] := Join[{depth[d["block"],x],score[d["counter"],x]},
  Table[measure[winner[d,k],k,x],{k,modes}]];
challenge[d_,mode_,a_,j_,rule_] := SelectFirst[d["arms"][mode]["challenges"],
  #["a"]===a && #["j"]===j && #["rule"]===rule&];
witness[d_,mode_,c_] := With[{r=winner[d,mode]},
  MapIndexed[Function[{x,i},With[{u=measure[r,mode,x],v=score[d["counter"],x]},
    {First[i]-1,x,u,v,u+c["a"] v}]],orbit[d,c["x"],c["j"]]]];
ends[trace_,rule_] := {Last[Last[trace]],If[rule==="start",Last[First[trace]],Max[Most[trace][[All,5]]]]};

readerQ[r_,mode_] := AssociationQ[r] && MatchQ[r["edges"],{_Integer,_Integer}|{_Integer,_Integer,_Integer,_Integer}] &&
  With[{n=Length[r["edges"]]/2},
    MatchQ[r["start"],{_Integer,_Integer}] && AllTrue[r["start"],0<=#<n&] &&
    AllTrue[r["edges"],-1<=#<2n&] && IntegerQ[r["gain"]] && 0<r["gain"]<=3 &&
    IntegerQ[r["live"]] && 0<=r["live"]<=512 &&
    (mode==="finite" || AllTrue[Range[0,n-1],Function[s,
      Nest[If[#<0,-1,Quotient[r["edges"][[1+2#]],2]]&,s,n]===-1]])];
armQ[d_,mode_] := With[{arm=d["arms"][mode],r=winner[d,mode]},
  AssociationQ[arm] && IntegerQ[arm["tested"]] && IntegerQ[arm["defined"]] &&
  ListQ[arm["fits"]] && Length[arm["fits"]]<=arm["defined"]<=arm["tested"] &&
  If[r===None,arm["challenges"]==={},
    AllTrue[arm["fits"],readerQ[#,mode]&] &&
    AllTrue[{1,2,65,66},measure[r,mode,insert[d["block"],#]]===measure[r,mode,#]+r["gain"]&] &&
    Sort[Lookup[#,{"a","j","rule"}]& /@ arm["challenges"]]===
      Sort[Tuples[{Range[0,8],Range[8],{"start","window"}}]]]];
reportQ[d_] := AssociationQ[d] && d["version"]==="D2.21" && d["width"]===2 &&
  d["rows"]===decode[40338] && d["block"]["length"]===3 && d["block"]["map"]==={{1,14},{2,21}} &&
  OrbitEvolutionLab`D220Search`Private`counterQ[d["counter"],905] &&
  AllTrue[modes,armQ[d,#]&];
D221DepthData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^23 || FileHash[path,"SHA256","HexString"]=!=published,
    $Failed,With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

summary[d_,go_] := Column[{
  title["40338     ·     What can keep track of removable W blocks?"],
  line["W inserts three bits above the two low bits and exchanges 01 and 10. The old counter D does not change. Look for a new score M that gains a fixed positive amount g each time W is inserted."],
  table[{"Reader","Tried","Defined","Fits","Live / 512","Gain g","Rules refuted"},
    Table[With[{r=winner[d,k],a=d["arms"][k]},
      {Capitalize[k],a["tested"],a["defined"],Length[a["fits"]],If[r===None,"—",r["live"]],
       If[r===None,"—",r["gain"]],Count[Lookup[a["challenges"],"x"],_Integer]}],{k,modes}]],
  line["Finite readers stop at the end of the written word. Padded readers keep reading zeros and must halt on a zero tail from every state. Defined counts those that meet the corresponding condition."],
  line["Among the fits, the search first minimizes Live, the number of eight-bit words read without stopping across both low pairs. The next tie breaker favors larger gains. These choices precede the orbit tests."],
  note[Column[{Style["Depth k at a tick implies   k × g ≤ M   at that tick.",Bold,teal,14],
    line["Strip k copies of W. Each costs g and the score left over cannot be negative. An upper bound on M at every future tick would therefore bound the depth for this start."]}],mint],
  Row[Table[With[{label=t},Button[label,go[label]]],{t,Rest[tabs]}],Spacer[12]],
  line[hint["Lean separately identifies the padded score with the known height. The library proves that height stays bounded along each orbit. These panels replay finite examples."]]
},Spacings->1.0];

valueTable[head_,d_,xs_,selected_] := table[{head,"Value","W depth","Counter D","Padded M","Finite M"},
  MapIndexed[Function[{x,i},With[{p=First[i]-1},
    Join[{If[p===selected,Style["▸ "<>ToString[p],Bold,teal],p],short[x]},values[d,x]]]],xs]];
insertView[d_,x_,k_] := Module[{xs=NestList[insert[d["block"],#]&,x,k],v},
  v=Last[xs];
  Column[{
    title[Row[{"Add W to ",x,"     ·     How much does each score change?"}]],
    line["Replace 01 by 01110, or 10 by 10101. Keep everything above that pair. To undo W, reverse the matching replacement. Depth counts how many times it can be undone in succession."],
    valueTable["Copies added",d,xs,k],
    note[Column[{Row[{hint["Before    "],mono[IntegerString[x,2]]}],
      Row[{hint["After       "],mono[IntegerString[v,2]]}]}]],
    line[Row[{"Depth at the start    ",depth[d["block"],x],"      Added    ",k,
      "      Depth now    ",Style[depth[d["block"],v],Bold,teal]}]],
    line[hint["Inserting a block changes the input. Comparing these rows is different from following one orbit."]]
  },Spacings->.8]];

traceView[d_,mode_,x_] := Module[{r=winner[d,mode]},
  If[r===None,Return[Column[{title["No fit for this reader convention."]}]]];
  Module[{trace=read[r,mode,x],edges=r["edges"],u=Quotient[x,4]},
    Column[{
      title[Row[{Capitalize[mode]," reader     ·     What does the selected rule charge?"}]],
      line[Row[{"Input ",x,"     Upper digits   ",mono[If[u===0,"∅",IntegerString[u,2]]],
        "     Low pair   ",mono[IntegerString[Mod[x,4],2,2]],"     Starting state   ",r["start"][[Mod[x,4]]]}]],
      table[{"State","Read 0 → state, charge","Read 1 → state, charge"},
        Table[Prepend[Table[With[{e=edges[[1+2s+b]]},If[e<0,Style["stop",rust,Bold],
          Row[{Quotient[e,2],",  +",Mod[e,2]}]]],{b,0,1}],s],{s,0,Length[edges]/2-1}]],
      line["Skip the low pair. Read the upper digits from right to left. A stop ends the scan without adding to the score."],
      If[trace==={},hint["No written upper digits. This reader stops immediately."],
        Pane[table[{"Position","Source","Digit","State in","State out","Charge"},trace],
          ImageSize->{Automatic,Min[270,36+28 Length[trace]]},Scrollbars->Automatic]],
      note[Row[{Style["M = ",Bold,teal],measure[r,mode,x],"       Gain per W = ",r["gain"],
        "       Depth ≤ ",Floor[measure[r,mode,x]/r["gain"]],"       Actual depth = ",depth[d["block"],x]}],mint]
    },Spacings->.7]]];

(* Each sparkline uses its own vertical scale. The vertical line marks the
   inspection tick. Values are computed on demand from six public rows. *)
spark[v_,i_,color_] := With[{n=Length[v]-1,top=Max[1,Max[v]]},
  Graphics[{{LightGray,Line[{{i,0},{i,top}}]},
    {color,AbsoluteThickness[1.8],Line[Transpose[{Range[0,n],v}]],
     AbsolutePointSize[7],Point[{i,v[[i+1]]}]}},
    PlotRange->{{-.3,n+.3},{-.15top,1.15top}},ImageSize->{340,38},AspectRatio->Full]];
orbitView[d_,x_,n_,i_,inspect_] := Module[{xs=orbit[d,x,n],vs,v,names,colors,s=d["sample"]},
  vs=Transpose[values[d,#]& /@ xs];v=xs[[i+1]];
  names={"W depth","Counter D","Padded M","Finite M"};colors={rust,navy,teal,violet};
  Column[{
    title[Row[{"One start, ",n," ticks     ·     What changed since tick zero?"}]],
    table[{"Score","Start","Tick "<>ToString[i],"Peak","Time  →"},
      Table[With[{z=vs[[j]],color=colors[[j]]},
        If[IntegerQ[First[z]],{Style[names[[j]],color,Bold],First[z],z[[i+1]],Max[z],spark[z,i,color]},
          {names[[j]],"—","—","—","No fit"}]],{j,4}]],
    line[hint["Each row runs from zero to its own maximum. Move the tick marker to compare the four readings."]],
    note[Row[{"At tick ",i,"     value ",v,"     depth ",vs[[1,i+1]],
      "     new W blocks since start ",Style[vs[[1,i+1]]-vs[[1,1]],rust,Bold],
      Spacer[18],Button["Read this value",inspect[i]]}]],
    line["F and W commute. If k blocks can be removed now, the next value still has at least k removable blocks. The question is whether they can keep accumulating from one fixed start."],
    line[StringTemplate["In the saved eight-tick sample, `` of `` starts gained depth. The largest gain was ``. The first start to show it was ``."][
      s["rises"],s["starts"],s["largestRise"],First[s["firstLargest"]]]],
    line[hint["A peak in a finite trace gives no upper bound for later ticks."]]
  },Spacings->.83]];

challengeView[d_,mode_,a_,j_,rule_,go_] := Module[{c,trace,x,l,r},
  If[winner[d,mode]===None,Return[Column[{title["No selected reader for this convention."]}]]];
  c=challenge[d,mode,a,j,rule];x=c["x"];
  If[x===Null,Return[Column[{title["No failure in this sample."],line["The inequality still needs proof."]}]]];
  trace=witness[d,mode,c];{l,r}=ends[trace,rule];
  If[{l,r}=!=Lookup[c,{"lhs","rhs"}] || l<=r,Return[Column[{title["The saved witness did not reproduce."]}]]];
  Column[{
    title[Row[{Capitalize[mode],"     ·     Can D offset a rise in M?"}]],
    line[Row[{"Set P = M + ",a," D. Test whether P at tick ",j," is at most ",
      If[rule==="start","the initial P.","the largest P at earlier ticks."]}]],
    table[{"Tick","Value","M","D","P = M + a D"},
      MapIndexed[Function[{row,p},ReplacePart[row,5->Which[First[p]===j+1,Style[l,rust,Bold],
        Last[row]===r && (rule==="window" || First[p]===1),Style[r,teal,Bold],True,Last[row]]]],trace]],
    note[Row[{"At x = ",x,"     ",Style[l,rust,Bold],"  >  ",Style[r,teal,Bold],
      "     This start breaks the inequality.",Spacer[18],Button["Open orbit",go[x]]}],apricot],
    line["Either inequality, if it held at every eligible start, would bound all later P scores by the largest of the first j scores. A failure rejects this rule alone."],
    line[hint["The notebook recomputes the recorded counterexample. Change a, j or the comparison to inspect another."]]
  },Spacings->.69]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.21 report.",Bold,rust],
  line["Restore examples/d2/d221.json and keep the Wolfram packages beside the notebook."],mono[path]}];
panel[d_,path_] := With[{first=ToString[First[d["sample"]["firstLargest"]]]},
  DynamicModule[{tab="Search",mode="padded",input=first,n=8,i=8,k=2,a=0,j=1,at=0,rule="start"},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[MemberQ[{"Orbit","Insert W","Bit reader"},tab],
        Row[{hint["Start x"],InputField[Dynamic[input,(input=#;at=0)&],String,FieldSize->13,ContinuousAction->False],
          Button["65",input="65";at=0],Button[first,input=first;at=0],Button["1",input="1";at=0],Button["2",input="2";at=0],
          hint["Ends in 01 or 10"]},Spacer[9]],""],TrackedSymbols:>{tab}],
      Dynamic[Switch[tab,
        "Orbit",Row[{hint["Ticks"],SetterBar[Dynamic[n,(n=#;i=Min[i,n])&],{8,16,32}],
          hint["Inspect"],Slider[Dynamic[i],{0,n,1},ImageSize->230],Dynamic[i]},Spacer[10]],
        "Insert W",Row[{hint["Copies to add"],SetterBar[Dynamic[k],Range[0,8]]},Spacer[10]],
        "Bit reader",Row[{SetterBar[Dynamic[mode],{"padded"->"Padded","finite"->"Finite"}],
          hint["Read at tick"],Slider[Dynamic[at],{0,32,1},ImageSize->170],Dynamic[at],
          Button["At start",at=0]},Spacer[10]],
        "Challenges",Row[{SetterBar[Dynamic[mode],{"padded"->"Padded","finite"->"Finite"}],
          hint["a"],PopupMenu[Dynamic[a],Range[0,8]],hint["j"],PopupMenu[Dynamic[j],Range[8]],
          SetterBar[Dynamic[rule],{"start"->"Initial score","window"->"Previous maximum"}]},Spacer[10]],
        _,""],TrackedSymbols:>{tab,n}],
      Dynamic[Module[{x=seed[input]},
        Which[tab==="Search",summary[d,(tab=#)&],
          tab==="Challenges",challengeView[d,mode,a,j,rule,(input=ToString[#];n=8;i=j;at=0;tab="Orbit")&],
          x===$Failed,Column[{note["Enter up to 12 decimal digits. The remainder on division by four must be 1 or 2.",apricot]}],
          tab==="Orbit",orbitView[d,x,n,i,(at=#;tab="Bit reader")&],
          tab==="Insert W",insertView[d,x,k],
          tab==="Bit reader",traceView[d,mode,Last[orbit[d,x,at]]]]
      ],TrackedSymbols:>{tab,mode,input,n,i,k,a,j,rule,at}],
      Tooltip[hint["40338    •    Frozen public search and local examples    •    Offline"],path]
    },Spacings->.86]]];
D221DepthView[path_String:reportFile] := panel[D221DepthData[path],path];
End[];
EndPackage[];
