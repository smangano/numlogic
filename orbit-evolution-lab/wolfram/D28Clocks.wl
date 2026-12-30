(* D2.8 offline workbench. All scanner and reader rows are data. *)
BeginPackage["OrbitEvolutionLab`D28Clocks`"];
D28ClocksData::usage="D28ClocksData[] validates the published clock panel and rechecks each supplied reader and cycle.";
D28ClocksView::usage="D28ClocksView[] opens the interactive clock panel, evidence, orbit and bit scans.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D24Evolution.wl"}]];
canonical=OrbitEvolutionLab`D24Evolution`Private`canonical;
published="83716eb6128e23bfb1b293d18a6a3eb33d3a9d9c126947d281288d4d720cd122";
digest[d_] := Hash[ExportString[canonical[d],"RawJSON","Compact"->True],"SHA256","HexString"];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d28-clocks.json"}]];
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
codes={315,1494,14031,1611,11286,20358,23643,28724,18015,28707};
scopes=<|"positive"->"Positive","moving"->"Moving"|>;
moduli=Range[2,6];
tabs={"Results","Evidence","Orbit","Bit scan"};
horizon=12;
decode[c_] := {Quotient[#,2],Mod[#,2]}& /@ Reverse[IntegerDigits[c,6,6]];
bits[0]={};
bits[x_Integer?Positive] := Reverse[IntegerDigits[x,2]];
seedValue[s_String] := If[StringMatchQ[s,RegularExpression["[0-9]{1,78}"]] && FromDigits[s]<2^256,
  FromDigits[s],$Failed];
short[x_] := With[{s=ToString[x]},If[StringLength[s]<=14,mono[s],
  Tooltip[mono[StringTake[s,6]<>"…"<>StringTake[s,-5]],s]]];
scan[rows_,x_] := Module[{s=0},Table[With[{u=s,r=rows[[1+2 s+b]]},
  s=First[r];{u,b,s,Last[r]}],{b,Join[bits[x],{0,0}]}]];
image[steps_] := FromDigits[Reverse[Rest[steps[[All,4]]]],2];
tick[rows_,x_] := image[scan[rows,x]];
step[r_,s_,b_] := r["next"][[1+2 s+b]];
path[r_,x_] := FoldList[step[r,#1,#2]&,0,bits[x]];
label[r_,s_] := r["labels"][[1+s]];
phase[Null,_]="—";
phase[r_,x_] := label[r,Last[path[r,x]]];
guard["positive",x_,_] := x>0;
guard["moving",x_,y_] := x=!=y;
advanceQ[g_,c_,d_] := Mod[c+1,g]===d;

(* Traverse prefix states independently of the search. The first scanner
   emission is discarded. Every later emission lines up with the previous
   input bit. Compare them to detect movement, including during the flush.
   Keep both the full image reader and its state at the last output 1. *)
feed[rows_,r_,{q_,prev_,diff_,s_,u_,v_},b_,pad_] := With[
  {row=rows[[1+2 Max[0,q]+b]],i=If[pad,s,step[r,s,b]]},
  With[{z=First[row],e=Last[row]},If[q===-1,{z,b,diff,i,u,v},
    With[{j=step[r,u,e]},{z,b,diff || e=!=prev,i,j,If[e===1,j,v]}]]]];
endQ[rows_,t_,p_] := Module[{r=t["reader"],last},
  If[p[[1]]=!=-1 && p[[2]]===0,Return[True]];
  last=Nest[feed[rows,r,#,0,True]&,p,2];
  !If[t["scope"]==="positive",p[[1]]=!=-1,last[[3]]] ||
    advanceQ[t["g"],label[r,p[[4]]],label[r,last[[6]]]]];
readerQ[r_,g_] := AssociationQ[r] && Sort[Keys[r]]==={"labels","next"} &&
  With[{n=Length[r["labels"]]},1<=n<=4 && VectorQ[r["labels"],IntegerQ[#] && 0<=#<g&] &&
    Length[r["next"]]===2 n && VectorQ[r["next"],IntegerQ[#] && 0<=#<n&]];
prefixCount[rows_,t_] := Module[{r=t["reader"],all={},front={{-1,0,False,0,0,0}}},
  If[!readerQ[r,t["g"]],Return[False]];
  While[front=!={},
    If[!AllTrue[front,endQ[rows,t,#]&],Return[False]];
    all=Join[all,front];
    front=Complement[Flatten[Table[feed[rows,r,p,b,False],{p,front},{b,0,1}],1],all]];
  Length[all]-1];
cycleQ[rows_,t_] := With[{xs=t["cycle"]},
  MatchQ[xs,{__Integer}] && Min[xs]>=0 && DuplicateFreeQ[xs] &&
  Mod[Length[xs],t["g"]]=!=0 && (tick[rows,#]& /@ xs)===RotateLeft[xs] &&
  And@@MapThread[guard[t["scope"],#1,#2]&,{xs,RotateLeft[xs]}]];

(* Compare the supplied reader on all positive words with one of two
   familiar clocks, plus a subsequent comparison on 18015. Only an input
   ending with 1 can complete a positive comparison. *)
benchmark[315,2]="Trailing zeros mod 2";
benchmark[1494,3]="Width mod 3";
benchmark[18015,3]="Shifted width";
benchmark[_,_]=None;
known[315,0]="—";
known[315,x_] := Mod[IntegerExponent[x,2],2];
known[1494,x_] := Mod[Length[bits[x]],3];
known[18015,0]=0;
known[18015,x_] := Mod[Length[bits[x]]+1,3];
matchQ[c_,t_] := Module[{g=t["g"],r=t["reader"],d=t["match"],shift,w,all={},front={{0,0,False}},zs},
  If[benchmark[c,g]===None,Return[True]];
  (* 18015 is a comparison made after the run. Zero uses its own label. *)
  If[c===18015,d=<|"rotation"->0,"zero"->0|>;front={{0,1,False}}];
  shift=Mod[phase[r,1]-known[c,1],g];
  If[KeyExistsQ[d,"witness"],w=d["witness"];
    Return[IntegerQ[w] && w>0 && phase[r,w]=!=Mod[known[c,w]+shift,g]]];
  If[d["zero"]=!=phase[r,0] || d["rotation"]=!=shift,Return[False]];
  While[front=!={},
    all=Join[all,front];
    zs=Table[{step[r,u[[1]],b],Mod[u[[2]]+Boole[c=!=315 || (!u[[3]] && b===0)],g],
      u[[3]] || b===1},{b,0,1},{u,front}];
    If[!AllTrue[Last[zs],label[r,First[#]]===Mod[#[[2]]+shift,g]&],Return[False]];
    front=Complement[Join@@zs,all]];
  True];

(* A finite list of inputs can exclude every reader in the size range.
   Number states in order of first use. A state must be reached before its
   own two transitions are specified. Each bit in a mask stands for one
   labelling with the initial label fixed to zero by rotation. *)
sizes={1,12,216,5248};
shapes[n_] := shapes[n]=Module[{extend},
  extend[f_,k_] := With[{j=Length[f]},Which[
    k>n || j>=2 k || k+2 n-j<n,If[j===2 n && k===n,{f},{}],
    True,Join@@Table[extend[Append[f,v],Max[k,v+1]],{v,0,Min[k,n-1]}]]];
  extend[{},1]];
masks[n_,g_] := masks[n,g]=Module[{assign=Prepend[#,0]& /@ Tuples[Range[0,g-1],n-1]},
  Flatten[Table[FromDigits[UnitStep[-Abs[Mod[assign[[All,j]]-assign[[All,i]]-1,g]]],2],
    {i,1,n},{j,1,n}]]];
(* Follow the same input on every shape in parallel, indexing the flat
   transition table by shape, previous state and bit. *)
survivors[pairs_,n_,g_] := Module[{f=Flatten[shapes[n]],index,init,states,live,ok=masks[n,g]},
  If[Length[shapes[n]]=!=sizes[[n]],Return[$Failed]];
  index=2 n Range[0,sizes[[n]]-1]+1;init=0 index;
  states[x_] := states[x]=Fold[f[[index+2 #1+#2]]&,init,bits[x]];
  live=init-1;
  Table[live=BitAnd[live,ok[[1+n states[First[p]]+states[Last[p]]]]];
    Total[Unitize[live]],{p,pairs}]];
rejectionQ[rows_,t_,limit_:4] := With[{xs=t[If[limit===4,"seeds","lower"]]},
  If[limit===0,Return[xs==={}]];
  MatchQ[xs,{__Integer}] && Min[xs]>=0 && With[{pairs={#,tick[rows,#]}& /@ xs},
    AllTrue[pairs,guard[t["scope"],First[#],Last[#]]&] &&
      AllTrue[Range[limit],Last[survivors[pairs,#,t["g"]]]===0&]]];

kind[t_] := Which[AssociationQ[t["reader"]],"clock",ListQ[t["cycle"]],"cycle",True,"limit"];
trialQ[c_,rows_,t_] := Module[{a=t["counts"],r=t["reader"],n},
  If[!MatchQ[a,{_Integer,_Integer,_Integer,_Integer}] || Min[a]<0 || Min[sizes-a]<0 ||
    !ListQ[t["seeds"]] || !IntegerQ[t["nodes"]],Return[False]];
  If[r===Null,Return[Total[a]===0 && t["nodes"]===0 && t["lower"]==={} &&
    If[t["cycle"]===Null,rejectionQ[rows,t],cycleQ[rows,t]]]];
  readerQ[r,t["g"]] && t["cycle"]===Null && t["seeds"]==={} &&
    (n=Length[r["labels"]];a[[n]]>0 && Total[Take[a,n-1]]===0) &&
    prefixCount[rows,t]===t["nodes"] && matchQ[c,t] && rejectionQ[rows,t,n-1]];
caseQ[d_] := With[{c=d["code"],rows=d["rows"],trials=d["trials"]},
  rows===decode[c] && MatchQ[trials,{__Association}] &&
    (Lookup[#,{"scope","g"}]& /@ trials)===Tuples[{Keys[scopes],moduli}] &&
    AllTrue[trials,trialQ[c,rows,#]&]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d28.clocks.v1" && d["shapes"]===sizes &&
  MatchQ[d["cases"],{__Association}] && Lookup[d["cases"],"code"]===codes && AllTrue[d["cases"],caseQ];
D28ClocksData[path_String:reportFile] := Quiet[Check[If[FileType[path]===File && FileByteCount[path]<=32*2^20,
  With[{d=Import[path,"RawJSON"]},If[digest[d]===published && TrueQ[reportQ[d]],d,$Failed]],$Failed],$Failed]];

(* Matrix cells and details use the same scope and modulus keys. *)
trial[d_,s_,g_] := SelectFirst[d["trials"],#["scope"]===s && #["g"]===g&];
size[t_] := Length[t["reader"]["labels"]];
outcome[t_] := Switch[kind[t],"clock",ToString[size[t]]<>" states","cycle","Cycle","limit","Limit"];
tone=<|"clock"->teal,"cycle"->rust,"limit"->violet|>;
fill=<|"clock"->mint,"cycle"->apricot,"limit"->RGBColor["#E8E6FA"]|>;
cell[c_,t_,go_] := With[{s=t["scope"],g=t["g"],k=kind[t]},
  Tooltip[Button[Style[outcome[t],Bold,tone[k],12],go[c,s,g],ImageSize->{64,24},Background->fill[k]],
    Row[{c,"   ·   ",scopes[s],"   ·   g = ",g,"   ·   Inspect evidence"}]]];
matrix[ds_,go_] := Module[{body,heads,counts},
  heads=Join[{""},Flatten[Table[Prepend[ConstantArray[SpanFromLeft,4],Style[q,Bold,navy]],{q,Values[scopes]}]]];
  body=Table[Prepend[Map[cell[c,#,go]&,ds[c]["trials"]],Style[c,Bold,navy]],{c,codes}];
  counts=Counts[kind /@ Flatten[Lookup[Values[ds],"trials"]]];
  Column[{
    title["Which machines admit a clock?"],
    line["A clock assigns each integer a phase from 0 to g − 1. Each eligible tick must advance the phase by one, wrapping to 0. Choose a cell to see its evidence."],
    Grid[Join[{heads,Prepend[Join[moduli,moduli],Style["Scanner",Bold,navy]]},body],
      Alignment->Center,Spacings->{.32,.28},Background->{None,{sky,sky,{White,GrayLevel[.97]}}}],
    line["Positive checks x > 0, even when the next value is 0. Moving checks F(x) ≠ x, including a move from 0. The columns give the modulus g."],
    table[{"Result","Cases","What it establishes"},MapThread[
      {Style[#1,Bold,tone[#2]],Lookup[counts,#2,0],Pane[#3,545]}&,
      {{"n states","Cycle","Limit"},Keys[tone],{"A clock works on all eligible inputs. The smallest reader has n states.",
        "A cycle contradicts this clock rule at every reader size.",
        "No reader through four states works. Larger readers remain open."}}]],
    note["A clock constrains the length of a return when every edge is eligible. It cannot guarantee that an orbit returns."]
  },Spacings->.72]];

scopeText["positive"]="The rule applies when x > 0, including a step to zero.";
scopeText["moving"]="The rule applies when F(x) ≠ x, including a step from zero.";
seedFor[c_,t_] := ToString[Which[kind[t]==="cycle",First[t["cycle"]],kind[t]==="limit",First[t["seeds"]],
  c===315,68,c===1494,11,c===18015,22,True,1]];
readerTable[r_] := table[{"State","On 0","On 1","Phase at end"},
  Table[{s,step[r,s,0],step[r,s,1],Style[label[r,s],Bold,teal]},{s,0,Length[r["labels"]]-1}],Center];
referenceNote[c_,t_] := With[{b=benchmark[c,t["g"]],d=t["match"]},
  Which[b===None,Nothing,
    c===18015,note["Comparing after the run, the phase on positive values equals (width + 1) mod 3. At zero the phase is 0.",mint],
    KeyExistsQ[d,"witness"],note[Row[{"The known clock ",b," differs after rotation at ",short[d["witness"]],"."}],apricot],
    True,note[Row[{b," matches on every positive input",
      If[d["rotation"]===0,"",Row[{" after adding ",d["rotation"]," modulo ",t["g"]}]],
      ". The phase at zero is ",d["zero"],"."}],mint]]];
clockEvidence[c_,t_,go_] := Column[{
  title[Row[{"A clock with ",size[t]," states"}]],readerTable[t["reader"]],
  line["Start in state 0. Read the lowest bit first, stopping after the highest 1. The final state gives the phase. Zero uses the empty word."],
  referenceNote[c,t],
  line[Row[{"Wolfram rechecked ",t["nodes"]," reachable configurations after nonempty prefixes. It tracks both readers, the scanner and whether the aligned bits differ. It checks every legal ending and tests zero separately."}]],
  If[size[t]>1,line[Row[{Length[t["lower"]]," saved inputs exclude every reader with fewer states. ",
    With[{x=First[t["lower"]]},Button["Try "<>ToString[x],go[ToString[x]]]]}]],Nothing],
  Button["Follow the clock",go[seedFor[c,t]]]
},Spacings->.72];
cycleEvidence[t_,go_] := With[{xs=t["cycle"],g=t["g"]},With[{n=Length[xs]},
  Column[{
    title["A cycle rules out this modulus"],
    note[Row[{"After ",n,If[n===1," eligible tick"," eligible ticks"],", the same value would need a phase ",
      Mod[n,g]," ahead of itself modulo ",g,". No labelling can do this."}],apricot],
    line["Start at a hypothetical phase 0. Each step forces the next phase. The last step returns to the starting value. Click an input to follow the cycle."],
    Pane[table[{"Step","Input","Image","Phase before","Phase after"},
      Table[With[{x=xs[[i]]},{i,Button[short[x],go[ToString[x]],Appearance->"Frameless"],
        short[xs[[Mod[i,n]+1]]],Mod[i-1,g],Style[Mod[i,g],Bold,If[i===n,rust,navy]]}],{i,n}]],
      ImageSize->{740,UpTo[235]},Scrollbars->Automatic]
  },Spacings->.75]]];
limitEvidence[rows_,t_,go_] := Module[{pairs={#,tick[rows,#]}& /@ t["seeds"],counts},
  counts=Transpose[Table[survivors[pairs,n,t["g"]],{n,4}]];
  Column[{
  title["Why did all small readers fail?"],
  note[Row[{Length[pairs]," eligible inputs suffice to reject all ",Total[sizes],
    " transition tables and every assignment of phases through four states."}]],
  line["The input and image end in two states. Their labels must advance by one modulo g. Each row counts the tables still admitting a labelling after this and all earlier inputs. Click an input to inspect it."],
  Pane[table[{"Input","Image","1 state","2 states","3 states","4 states"},MapThread[
    Function[{p,a},With[{x=First[p]},Join[{Button[short[x],go[ToString[x]],Appearance->"Frameless"],short[Last[p]]},a]]],
    {pairs,counts}],Center],ImageSize->{740,UpTo[300]},Scrollbars->Automatic],
  line[hint["The finite list excludes this reader class. A larger reader may work."]]
},Spacings->.75]];
evidence[d_,t_,go_] := Column[{
  line[scopeText[t["scope"]]],
  table[{"Reader states","1","2","3","4"},
    {Prepend[sizes,"Transition tables"],Prepend[t["counts"],"Admit a clock"]},Center],
  line[hint["The search counts reachable transition tables up to state renaming. A table counts once if any phase assignment works."]],
  Switch[kind[t],"clock",clockEvidence[d["code"],t,go],"cycle",cycleEvidence[t,go],
    "limit",limitEvidence[d["rows"],t,go]]
},Spacings->.78];

(* On a skipped edge, there is no constraint on the next phase. *)
tickStatus[False,_,_,_]=hint["Skipped"];
tickStatus[True,_,"—",_]=hint["No reader"];
tickStatus[True,g_,u_,v_] := If[advanceQ[g,u,v],Style["Advances",teal,Bold],Style["Fails",rust,Bold]];
phasePlot[ps_,active_,g_,k_] := Module[{points=Transpose[{Range[0,horizon],ps}]},
  Graphics[{
    {sky,Rectangle[{k-.37,-.42},{k+.37,g-.58}]},
    Table[{GrayLevel[.89],Line[{{0,j},{horizon,j}}]},{j,0,g-1}],
    Table[{If[active[[i]],Directive[teal,AbsoluteThickness[2]],Directive[GrayLevel[.65],Dashed]],
      Line[points[[i;;i+1]]]},{i,horizon}],
    Table[With[{p=points[[j+1]]},{If[j===k,violet,navy],AbsolutePointSize[21],Point[p],
      Text[Style[Last[p],White,Bold,12],p],Text[hint[j],{j,-.9}]}],{j,0,horizon}]},
    PlotRange->{{-.5,horizon+.5},{-1.25,g-.4}},ImageSize->710,AspectRatio->.21,Background->White]];
orbitView[d_,t_,x_,k_,go_] := Module[{r=t["reader"],g=t["g"],xs,ps,active,ref,first,js},
  xs=NestList[tick[d["rows"],#]&,x,horizon];ps=phase[r,#]& /@ xs;
  active=MapThread[guard[t["scope"],#1,#2]&,{Most[xs],Rest[xs]}];
  ref=benchmark[d["code"],g];first=Clip[k-2,{0,horizon-6}];js=Range[first,first+5];
  Column[{
    title["Which ticks must advance the clock?"],line[scopeText[t["scope"]]],
    If[r===Null,note[If[kind[t]==="cycle","The cycle rules out any clock here. The trace still shows the scope of the rule.",
      "No clock with at most four states works here. The trace shows where a larger reader would need to advance."]],
      Column[{phasePlot[ps,active,g,k],hint["Dots show phases. Numbers below show ticks. A dashed edge skips the rule."]}]],
    table[{"Tick","Input","Width",If[ref===None,Nothing,ref],"Image","Applies","Phase","Next","Test"},
      Table[With[{j=i,y=xs[[1+i]],z=xs[[2+i]],a=active[[1+i]],u=ps[[1+i]],v=ps[[2+i]]},
        {Button[Style[j,If[j===k,violet,teal],Bold],go[j]],short[y],Length[bits[y]],
         If[ref===None,Nothing,known[d["code"],y]],short[z],If[a,"Yes","No"],u,v,tickStatus[a,g,u,v]}],{i,js}],Center],
    line[hint[If[d["code"]===18015 && g===3,
      "Shifted width means (width + 1) mod 3 on positive inputs and 0 at zero. Click a tick for its bit scan.",
      "Click a tick for its bit scan. The selected tick is purple. A reader restarts in state 0 at each value."]]],
    line["A clock can wrap around many times while the scanner visits different integers. This trace tests only the displayed steps."]
  },Spacings->.75]];
change[u_,v_] := Row[{u," → ",v}];
scannerTable[rs_] := table[{"State","Bit 0","Bit 1"},
  Table[Prepend[Map[Function[r,Row[{First[r]," / ",Last[r]}]],rs[[1+2 s;;2+2 s]]],s],{s,0,2}],Center];
bitView[d_,t_,x_] := Module[{steps=scan[d["rows"],x],r=t["reader"],y,n=Length[bits[x]],m,xp,yp,a,u,v},
  y=image[steps];m=Length[bits[y]];
  If[r=!=Null,xp=path[r,x];yp=path[r,y]];
  a=guard[t["scope"],x,y];u=phase[r,x];v=phase[r,y];
  Column[{
    title["How does a tick change the phase?"],
    Row[{hint["Input"],short[x],hint["Image"],short[y],hint["Phase"],change[u,v],
      hint["Rule applies"],If[a,"Yes","No"],tickStatus[a,t["g"],u,v]},Spacer[9]],
    line["The scanner reads low bits first and takes two extra zeros. Discard the first emission and trim high zeros. Each reader stops at its own highest 1. Zero has no bits."],
    Pane[table[{"Position","Bit","Scanner","Emit","Use","Input reader","Image reader"},
      Table[With[{s=steps[[j]]},
        {If[j<=n,j-1,Style[Row[{"Flush ",j-n}],violet]],s[[2]],change[s[[1]],s[[3]]],s[[4]],
          Which[j===1,Style["Drop",rust],j>m+1,hint["Trim"],True,Style["Keep",teal]],
          If[r===Null || j>n,"—",change[xp[[j]],xp[[j+1]]]],
          If[r===Null || j===1 || j>m+1,"—",change[yp[[j-1]],yp[[j]]]]}],{j,n+2}],Center],
      ImageSize->{740,UpTo[290]},Scrollbars->Automatic],
    Row[{Column[{title["Scanner"],hint["Next state / emission"],scannerTable[d["rows"]]}],
      If[r===Null,hint["No clock reader in this cell."],
        Column[{title["Clock reader"],hint["Transitions on each bit and final phase"],readerTable[r]}]]},Spacer[35]],
    line[hint["The states in the two reader columns are separate runs of the same table. Empty words finish in state 0."]]
  },Spacings->.8]];

panel[$Failed,path_] := Column[{Style["Could not verify the clock panel.",Bold,rust],
  line["Keep D24Evolution.wl beside the viewer and restore the published examples/d2/d28-clocks.json."],mono[path]}];
panel[data_,file_] := With[{ds=AssociationThread[codes,data["cases"]]},
  DynamicModule[{tab="Results",code=315,scope="positive",g=2,seed="68",k=0},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Results","",Column[{
        Row[{hint["Scanner"],PopupMenu[Dynamic[code],codes],hint["Scope"],
          SetterBar[Dynamic[scope],Normal[scopes]],hint["Modulus g"],SetterBar[Dynamic[g],moduli]},Spacer[10]],
        If[tab==="Evidence",Nothing,
          Row[{hint["Seed"],InputField[Dynamic[seed,(seed=#;k=0)&],String,FieldSize->14,ContinuousAction->False],
            SetterBar[Dynamic[seed,(seed=#;k=0)&],{"0","1","3","11","22","68"}],
            hint["Tick"],Slider[Dynamic[k],{0,horizon-1,1},ImageSize->125],Dynamic[k,TrackedSymbols:>{k}]},Spacer[8]]]
      },Spacings->.7]],TrackedSymbols:>{tab}],
      Dynamic[Module[{d=ds[code],t,x=seedValue[seed],select,follow},
        t=trial[d,scope,g];
        select=(code=#1;scope=#2;g=#3;seed=seedFor[code,trial[ds[code],scope,g]];k=0;tab="Evidence")&;
        follow=(seed=#;k=0;tab="Orbit")&;
        Which[tab==="Results",matrix[ds,select],tab==="Evidence",evidence[d,t,follow],
          x===$Failed,Style["Enter a decimal integer from 0 through 2^256 − 1.",rust],
          tab==="Orbit",orbitView[d,t,x,k,(k=#;tab="Bit scan")&],
          tab==="Bit scan",bitView[d,t,Nest[tick[d["rows"],#]&,x,k]]]
      ],TrackedSymbols:>{tab,code,scope,g,seed,k}],
      Tooltip[hint["Offline checks    •    Use the driver to reproduce the search counts and replay Lean."],file]
    },Spacings->1]]];
D28ClocksView[path_String:reportFile] := panel[D28ClocksData[path],path];
End[];
EndPackage[];
