(* D2.20 · Inspect the public searches and run small local counter checks.
   The notebook reads only the saved evidence. No submitted code runs. *)
BeginPackage["OrbitEvolutionLab`D220Search`"];
D220SearchData::usage="D220SearchData[] reads and checks the saved public D2.20 report.";
D220SearchView::usage="D220SearchView[] opens the comparison of block maps and counters for 40338.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D28Clocks.wl"}]];
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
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
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
tabs={"Results","Blocks","Counters","Try a rule","Tail checks"};
maps={"V","W"};
labels={"x","F(x)","V(x)","W(x)"};
good[x_] := MemberQ[{1,2},Mod[x,4]];

(* Bits above the phase pair are read from right to left, with no padding.
   Each record holds the incoming state, digit, next state and charge. *)
reader[i_] := With[{a=IntegerDigits[i-1,2,10]},
  <|"index"->i,"step"->Take[a,4],"pay"->a[[5;;8]],"stop"->Take[a,-2]|>];
readWord[c_,x_] := readTail[c,Mod[x,2],Quotient[x,4]];
readTail[c_,state_,y_] := Module[{k=state,trace},
  trace=Table[With[{u=k,a=1+2k+b},k=c["step"][[a]];{u,b,k,c["pay"][[a]]}],
    {b,bits[y]}];
  {trace,k,c["stop"][[k+1]]}];
total[w_] := Total[Last /@ First[w]]+Last[w];
score[c_,x_] := total[readWord[c,x]];
suffix[b_,r_] := FirstCase[b["map"],{r,v_}:>v,$Failed];
insert[b_,x_] := If[good[x],2^(2+b["length"]) Quotient[x,4]+suffix[b,Mod[x,4]],$Failed];
points[m_,x_] := Join[{x,tick[m["rows"],x]},insert[#,x]& /@ m["maps"]];
square[m_,x_,i_] := With[{b=m["maps"][[i]],rows=m["rows"]},
  {x,insert[b,x],tick[rows,x],tick[rows,insert[b,x]],insert[b,tick[rows,x]]}];
scores[c_,p_] := score[c,#]& /@ p;
violations[{base_,image_,v_,w_}] := Pick[
  {"the tick raises the score","V fails to add exactly one","W changes it"},
  {image>base,v=!=base+1,w=!=base},True];
diagnostics[m_] := Flatten[Table[points[m,4y+r],{y,0,15},{r,1,2}],1];
firstFailure[samples_,c_] := Module[{v,z},
  Do[v=scores[c,p];z=violations[v];If[z=!={},Return[{p,v,z},Module]],{p,samples}];
  None];

(* Bind the view to the precise snapshot, including which map is charged.
   Checks below also catch mismatched counter row order or numbering. *)
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d220.json"}]];
published="51b1a8aba3e1921549b15386ca0b25d34d09929547ed41be36850ddd275aea84";
ids={"block","counter","offset","proof","no-block","no-counter"};
machine[c_] := FromDigits[Reverse[(2 First[#]+Last[#])& /@ c["task"]["rows"]],6];
counterQ[c_,i_] := AssociationQ[c] && With[{ref=reader[i]},
  AllTrue[Keys[ref],c[#]===ref[#]&]];
byID[d_] := AssociationThread[Lookup[d["cases"],"id"],d["cases"]];
args[c_] := c["result"]["args"];
model[cs_] := <|"rows"->cs["counter"]["task"]["rows"],"maps"->args[cs["counter"]]["blocks"],
  "counters"->(args[cs[#]]["counter"]& /@ {"counter","offset"})|>;
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d220.search.v1" &&
  MatchQ[d["cases"],{__Association}] && Sort[Lookup[d["cases"],"id"]]===Sort[ids] &&
  Module[{cs=byID[d],m,bs},
    If[!AllTrue[Values[cs],StringQ[#["label"]] && StringQ[#["result"]["reason"]] &&
          #["task"]["goal"]==="cycles" && MatchQ[#["task"]["rows"],{{_Integer,_Integer}..}] &&
          #["task"]["rows"]===decode[machine[#]]&],Return[False]];
    m=model[cs];bs=m["maps"];
    Lookup[cs["proof"]["result"]["obligations"],"status"]==={"open","open"} &&
      Lookup[cs["proof"]["result"]["obligations"],"claim"]==={"wait","boundH"} &&
      MatchQ[cs["proof"]["result"]["inductions"],{__String}] &&
      AllTrue[Values[cs],#["result"]["coverage"]===False&] &&
      machine[cs["no-block"]]===13814 && machine[cs["no-counter"]]===25902 &&
      AllTrue[DeleteCases[ids,"proof"],Function[k,
        stat[cs[k],"width"]===2 && stat[cs[k],"limit"]===3 && stat[cs[k],"roots"]===224 &&
        stat[cs[k],"tested"]===If[MemberQ[{"block","no-block"},k],0,1024] &&
        stat[cs[k],"fits"]===If[MemberQ[{"no-block","no-counter"},k],0,2]]] &&
      Length[stat[cs["no-counter"],"blocks"]]===9 &&
      AllTrue[Take[ids,4],machine[cs[#]]===40338 && cs[#]["result"]["status"]==="partial"&] &&
      AllTrue[Take[ids,-2],cs[#]["result"]["status"]==="miss" && args[cs[#]]===Null&] &&
      AllTrue[{"block","counter","offset"},args[cs[#]]["width"]===2&] &&
      MatchQ[bs,{_Association,_Association}] && Lookup[bs,"length"]==={3,3} &&
      Lookup[bs,"map"]==={{{1,9},{2,22}},{{1,14},{2,21}}} &&
      args[cs["block"]]["blocks"]==={First[bs]} && args[cs["offset"]]["blocks"]===bs &&
      counterQ[m["counters"][[1]],905] && counterQ[m["counters"][[2]],908] &&
      AllTrue[m["counters"],Function[c,creditQ[m["rows"],c] && firstFailure[diagnostics[m],c]===None]]];
D220SearchData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^22 ||
      FileHash[path,"SHA256","HexString"]=!=published,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

(* Controls and labels common to the two bit views. *)
badge[s_] := Style[Capitalize[s],Bold,If[s==="partial",violet,rust]];
jump[s_,v_,f_] := Button[Style[s,teal,Bold],f[v],Appearance->"Frameless"];
word[v_,w_] := IntegerString[v,2,w];
chip[s_,fg_,bg_,w_:44] := Framed[Pane[Style[s,13,Bold,fg,FontFamily->"Menlo"],
  ImageSize->{w,21},Alignment->Center],FrameStyle->None,Background->bg,FrameMargins->3];
binary[x_,j_] := With[{u=Quotient[x,2^(j+2)]},Row[{
    chip[If[u===0,"∅",IntegerString[u,2]],navy,sky,109],
    If[j>0,chip[word[Mod[Quotient[x,4],2^j],j],rust,apricot],Nothing],
    chip[word[Mod[x,4],2],teal,mint,30]},Spacer[2]]];
point[s_,x_,j_] := Column[{Row[{hint[s],Style[x,Bold,navy,15]},Spacer[10]],binary[x,j]},Spacings->.35];

stat[c_,k_] := If[c["id"]==="proof","—",First[c["result"]["trace"]][k]];
results[cs_,id_,choose_,open_] := With[{c=cs[id]},
  Column[{
    title["Which local facts can the searches supply?"],
    line["On 40338, 224 starting choices gave two maps. The counter search tried both ways to assign their roles. Two of the 1,024 counters passed. Click a control below for details."],
    table[{"Control","Machine","Maps","Counters tried","Fits","Result"},Table[{
      If[k===id,Style[Row[{"▸ ",k}],Bold,navy],jump[k,k,choose]],
      machine[cs[k]],If[k==="proof","—",Length[stat[cs[k],"blocks"]]],
      stat[cs[k],"tested"],stat[cs[k],"fits"],badge[cs[k]["result"]["status"]]},{k,ids}]],
    line[hint["Fits counts maps for a block search and counter assignments for a counter search. The proof uses a fitted plan."]],
    note[Column[{Style[c["label"],Bold,navy],line[Row[{hint["Within this submission    "],c["result"]["reason"]}]],
      If[MemberQ[{"block","no-block"},id],
        line["For each of four low pairs, try a replacement of 3, 4 or 5 bits. That gives 4 × (8 + 16 + 32) = 224 starting choices. The tick constrains the rest of each map."],Nothing],
      If[id==="proof",Column[{
        line["The argument still needs wait and boundH. Each orbit in the phases must reach a short ending or removable block, and its height must stay bounded."],
        line[Row[{hint["Induction steps    "],mono[StringRiffle[c["result"]["inductions"],"  "]]}]]}],Nothing]}]],
    line[hint["Partial means a local fact or conditional argument passed Lean. A miss concerns the requested search only. None of these results establishes repetition for every start."]],
    Row[{Button["See both routes",open["Blocks"]],Button["Trace the count",open["Counters"]],
      Button["Try a different rule",open["Try a rule"]],Button["Inspect tail checks",open["Tail checks"]]},Spacer[12]],
    line["The search receives six scanner rows and the shapes of the rules. The proof uses a supplied argument. Its expected shape for W still has to agree with the map the search found."]
  },Spacings->.8]];

blocks[m_,x_,i_,inspect_] := Module[{name=maps[[i]],b=m["maps"][[i]],p,u,v,a,h,j},
  {p,u,v,a,h}=square[m,x,i];j=b["length"];
  Column[{
    title[Row[{"40338     ·     Tick before or after inserting ",name,"?"}]],
    line[Row[{"F is one machine tick. ",name," replaces the two low bits using the rule below. The upper word stays intact."}]],
    table[{"Low pair","New suffix","Inserted bits","New low pair"},Table[With[{s=suffix[b,r]},
       {mono[word[r,2]],mono[word[s,j+2]],Style[word[Quotient[s,4],j],rust,Bold],
        Style[word[Mod[s,4],2],teal,Bold]}],{r,1,2}]],
    Grid[{{point["x",p,0],Style[name<>"  →",rust,Bold],point[name<>"(x)",u,j]},
          {Style["F  ↓",teal,Bold],"",Style["F  ↓",teal,Bold]},
          {point["F(x)",v,0],Style[name<>"  →",rust,Bold],point["Common value",a,j]}},
       Alignment->Center,Spacings->{2,.5}],
    line[Row[{chip["upper",navy,sky,60]," unchanged by insertion     ",chip["new",rust,apricot]," inserted bits     ",
      chip["low",teal,mint]," low pair     ∅  empty upper word"}]],
    note[Row[{"F(",name,"(x)) = ",a,"       ",name,"(F(x)) = ",h,"       ",
      Style[If[a===h,"Both paths meet.","Mismatch"],Bold,If[a===h,teal,rust]]}],If[a===h,mint,apricot]],
    line[If[i===1,"V keeps the low pair. It adds one unit even when the upper word is empty.",
      "W exchanges 01 and 10. This changes the initial counter state and leaves the total unchanged."]],
    If[p<4 || v<4,line[hint["A suffix displays all five positions. The counter skips any leading zeros in an actual word."]],Nothing],
    Row[{Button["Trace "<>name<>"(x)",inspect[i+2]],
      hint["Lean checks the identity for every x ending in 01 or 10."]},Spacer[12]]
  },Spacings->.64]];

traceGrid[trace_] := Module[{n=Length[trace],cells},
  If[n===0,Return[note["Empty upper word. There are no digits to read. The initial state sets the terminal charge."]]];
  cells[j_] := Map[Function[t,If[j===4 && t[[4]]===1,chip["+1",rust,apricot,26],
    chip[t[[j]],navy,If[j===2,mint,sky],26]]],trace];
  Grid[{
    Prepend[hint /@ Range[0,n-1],hint["Read order  →"]],
    Prepend[cells[1],"State in"],Prepend[cells[2],"Bit read"],
    Prepend[cells[3],"State out"],Prepend[cells[4],"Charge"]},
    Alignment->{{Left,{Center}},Center},Spacings->{.35,.15}]];
counters[m_,x_,pick_,active_,select_,edit_] := Module[
  {p=points[m,x],c=m["counters"][[active]],v,ns,t,s,end,base,op},
  v=p[[pick]];ns=scores[#,p]& /@ m["counters"];
  {t,s,end}=readWord[c,v];base=Total[Last /@ t];op=c["index"];
  Column[{
    title["40338     ·     Which map changes the count?"],
    table[{"Trace","Value","Upper word","Low pair","Rule 905","Rule 908"},Table[With[{z=p[[j]]},
      {If[j===pick,Style["▸ "<>labels[[j]],Bold,navy],jump[labels[[j]],j,select]],z,
      mono[If[z<4,"∅",IntegerString[Quotient[z,4],2]]],mono[word[Mod[z,4],2]],
      ns[[1,j]],ns[[2,j]]}],{j,4}]],
    line[hint["Click a row to inspect it. Read the upper word from its least significant bit. The table below lists those bits in the order read."]],
    Row[{title[Row[{labels[[pick]]," = ",v}]],hint["Initial state"],Style[Mod[v,2],navy,Bold],
      hint["Final state"],Style[s,navy,Bold],
      Button["Edit rule "<>ToString[op],edit[op]]},Spacer[12]],
    traceGrid[t],
    note[Row[{"Rule ",op,"     ",base," from the digits  +  ",end," at the end  =  ",
      Style[ns[[active,pick]],Bold,teal]}],mint],
    line["A zero earns one unit in state 1. Every other step is free. The two rules always differ by one unit, so every comparison between scores has the same outcome."],
    line[hint["F cannot raise the score in either phase. V raises it. W preserves it. A nonincreasing score can stay constant forever."]]
  },Spacings->.62]];

(* Vary one bit of the 10-bit rule code at a time. No code is evaluated. *)
ruleBits[c_,f_] := With[{a=Join[c["step"],c["pay"],c["stop"]]},
  Grid[{
    Join[{hint["Field"],Item[Style["Next state",navy,Bold],Background->sky]},ConstantArray[SpanFromLeft,3],
      {Item[Style["Charge",rust,Bold],Background->apricot]},ConstantArray[SpanFromLeft,3],
      {Item[Style["End",teal,Bold],Background->mint],SpanFromLeft}],
    Prepend[hint /@ Join[{"00","01","10","11"},{"00","01","10","11"},{"0","1"}],hint["State, bit"]],
    Prepend[Table[With[{i=j},Button[Style[a[[i]],Bold,Which[i<=4,navy,i<=8,rust,True,teal]],
      f[i],ImageSize->{39,30}]],{j,10}],"Toggle"]},
    Alignment->{{Left,{Center}},Center},Spacings->{.45,.5}]];
flip[id_,j_] := 1+BitXor[id-1,2^(10-j)];
trial[samples_,id_,change_,inspect_] := Module[{c=reader[id],bad,p,v,z},
  bad=firstFailure[samples,c];
  Column[{
    title["40338     ·     Try a different counter"],
    line["Ten binary choices give 1,024 counters. The first eight use the current state and bit together. The last two use the final state alone. Change any choice below."],
    ruleBits[c,change],
    line[hint[Row[{"Rule ",id,"     Binary digits of (rule number − 1)     ",mono[word[id-1,10]]}]]],
    line["Check the two recovered maps in their displayed roles. A tick may keep or lower the score. V must add one unit and W must keep the score unchanged."],
    If[bad===None,
      Column[{note["No failure on these 32 starts. Passing a finite sample alone cannot prove the rule.",mint],
        If[MemberQ[{905,908},id],
          Button["See this rule in Counters",inspect[id]],hint["This trial has no attached Lean check."]]},Spacings->1],
      {p,v,z}=bad;
      Column[{note[Row[{"First failure at x = ",First[p],"     ",StringRiffle[z,", "],"."}],apricot],
        table[{"","x","F(x)","V(x)","W(x)"},{Prepend[p,"Value"],Prepend[v,"Score"]}],
        line[hint["A single failure rules out this particular counter for these roles."]]},Spacings->.8]],
    line[hint["This local check uses all 32 values below 64 ending in 01 or 10. It stops at the first failure. The Results tab reads the separate search and proof report."]]
  },Spacings->.85]];

(* Once the low output has been determined, a triple carries the scanner
   state and the states of two copies of the same reader. The extra credit
   bounds the excess cost of the remaining output over the remaining input. *)
edgeStep[rows_,c_,n_,b_] := Module[{q,i,j,p,r,a,u,v,dest},
  {q,i,j,p}=c["credits"][[n]];
  {r,a}=rows[[1+2q+b]];
  {u,v}={1+2i+a,1+2j+b};
  dest=First[FirstPosition[Most /@ c["credits"],{r,c["step"][[u]],c["step"][[v]]},{0}]];
  If[dest===0,Return[$Failed]];
  {a,dest,c["pay"][[u]],c["credits"][[dest,4]],c["pay"][[v]],p}];
edgeQ[{_,_,out_,after_,in_,before_}] := out+after<=in+before;
edgeQ[_] := False;
atEnd[rows_,c_,n_] := Module[{q,i,j,p,w,e},
  {q,i,j,p}=c["credits"][[n]];
  {w,e}=rows[[1+2q]];
  {total[readTail[c,i,e+2rows[[1+2w,2]]]],c["stop"][[1+j]],p}];
creditQ[rows_,c_] := Module[{states=c["credits"]},
  MatchQ[states,{{_Integer,_Integer,_Integer,_Integer}..}] &&
    DuplicateFreeQ[Most /@ states] &&
    AllTrue[states,Function[t,0<=t[[1]]<=2 && 0<=t[[2]]<=1 && 0<=t[[3]]<=1 && t[[4]]>=0]] &&
    And@@Table[c["stop"][[k+1]]<=c["pay"][[2k+1]]+c["stop"][[1+c["step"][[2k+1]]]],{k,0,1}] &&
    And@@Table[With[{v=atEnd[rows,c,n]},
      v[[1]]<=v[[2]]+v[[3]] && AllTrue[{0,1},edgeQ[edgeStep[rows,c,n,#]]&]],{n,Length[states]}]];
tailView[m_,active_,n_,b_,follow_] := Module[
  {c=m["counters"][[active]],rows=m["rows"],a,next,out,after,in,before,w},
  {a,next,out,after,in,before}=edgeStep[rows,c,n,b];
  w=atEnd[rows,c,n];
  Column[{
    title["How can six rows cover an arbitrarily long tail?"],
    line["After the low bits, one counter reads the output and another reads the input. Each row assigns an upper bound, called credit, to the amount by which the remaining output score can exceed the remaining input score."],
    table[{"Row","Scanner","Output state","Input state","Credit","On 0 →","On 1 →"},
      Table[Join[{If[k===n,Style["▸ "<>ToString[k],Bold,navy],jump[k,k,follow]]},
        c["credits"][[k]],Table[With[{j=edgeStep[rows,c,k,t][[2]]},
          jump[If[k===n && t===b,Style[j,Bold,rust],j],j,follow]],{t,0,1}]],{k,Length[c["credits"]]}]],
    Row[{title[Row[{"Row ",n,"    ·    Read ",b,"    ·    Emit ",a}]],
      Button["Follow to row "<>ToString[next],follow[next]]},Spacer[20]],
    note[Column[{
      "Output charge + next credit   ≤   Input charge + current credit",
      Style[Row[{out," + ",after,"   ≤   ",in," + ",before}],Bold,teal,16]}],mint],
    line[Row[{"If the input ends here, the scanner flushes its remaining output. Its score is ",w[[1]],
      ". This is at most the input’s end charge ",w[[2]]," plus credit ",w[[3]],"."}]],
    line[hint["Click a row or destination to explore. Both possible input bits lead back into the table. Induction covers every finite tail. The separate Lean proof also checks padding and the initial low bits."]]
  },Spacings->.76]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.20 report.",Bold,rust],
  line["Restore examples/d2/d220.json and keep D28Clocks.wl and D24Evolution.wl beside the notebook."],mono[path]}];
panel[d_,path_] := With[{cs=byID[d],m=model[byID[d]],samples=diagnostics[model[byID[d]]]},
  DynamicModule[{tab="Results",id="counter",y=16,r=1,i=1,pick=1,active=1,rule=905,edge=1,bit=0},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Switch[tab,
        "Blocks"|"Counters",
          Row[{hint["Upper y"],Slider[Dynamic[y],{0,127,1},ImageSize->135,ContinuousAction->False],
            Dynamic[y],Button["Empty",y=0],Button["16",y=16],
            hint["Low pair"],SetterBar[Dynamic[r],{1->"01",2->"10"}],
            If[tab==="Blocks",SetterBar[Dynamic[i],{1->"V",2->"W"}],
              SetterBar[Dynamic[active],{1->"905",2->"908"}]]},Spacer[10]],
        "Tail checks",Row[{hint["Rule"],SetterBar[Dynamic[active],{1->"905",2->"908"}],
          hint["Input bit"],SetterBar[Dynamic[bit],{0,1}]},Spacer[12]],
        "Try a rule",Row[{hint["Rule"],Slider[Dynamic[rule],{1,1024,1},ImageSize->210,ContinuousAction->False],
          Dynamic[rule],Button["All zero",rule=1],Button["905",rule=905],Button["908",rule=908]},Spacer[10]],
        _,""],TrackedSymbols:>{tab}],
      Dynamic[Module[{inspect,edit,back},
        inspect=(pick=#;tab="Counters")&;
        edit=(rule=#;tab="Try a rule")&;
        back=(active=If[#===905,1,2];tab="Counters")&;
        Switch[tab,
          "Results",results[cs,id,(id=#)&,(tab=#)&],
          "Blocks",blocks[m,4y+r,i,inspect],
          "Counters",counters[m,4y+r,pick,active,(pick=#)&,edit],
          "Try a rule",trial[samples,rule,(rule=flip[rule,#])&,back],
          "Tail checks",tailView[m,active,edge,bit,(edge=#)&]]
      ],TrackedSymbols:>{tab,id,y,r,i,pick,active,rule,edge,bit}],
      Tooltip[hint["Public controls    •    Recorded proof results and local bit calculations"],path]
    },Spacings->.85]]];
D220SearchView[path_String:reportFile] := panel[D220SearchData[path],path];
End[];
EndPackage[];
