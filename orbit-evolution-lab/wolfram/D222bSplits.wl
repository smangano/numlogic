(* Read-only D2.22b viewer. The report supplies data, never Wolfram expressions. *)
BeginPackage["OrbitEvolutionLab`D222bSplits`"];
D222bSplitsData::usage="D222bSplitsData[] loads the frozen memory comparison and checks the saved splits.";
D222bSplitsView::usage="D222bSplitsView[] compares the searches and follows a witness through a change of memory.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D222Baseline.wl"}]];
decode=OrbitEvolutionLab`D222Baseline`Private`decode;
bits=OrbitEvolutionLab`D222Baseline`Private`bits;
orbit=OrbitEvolutionLab`D222Baseline`Private`orbit;
seed=OrbitEvolutionLab`D222Baseline`Private`seed;
pinnedQ=OrbitEvolutionLab`D222Baseline`Private`pinnedQ;
viewport=OrbitEvolutionLab`D222Baseline`Private`viewport;
uses=OrbitEvolutionLab`D213Ingredients`Private`uses;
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
size[f_] := Length[f]/2;
edge[f_,s_,b_] := f[[1+2 s+b]];
shapeQ[f_] := ListQ[f] && IntegerQ[size[f]] && size[f]>0 && VectorQ[f,IntegerQ[#] && 0<=#<size[f]&];

(* The old state of each new state is determined by the words that reach
   it. Reconstruct this map from the two tables, even after renumbering. *)
projection[f_,h_] := Catch[Module[{p,todo={0},i=1,q,u,v},
  If[!shapeQ[f] || !shapeQ[h] || size[h]=!=size[f]+1,Return[$Failed]];
  p=ConstantArray[-1,size[h]];p[[1]]=0;
  While[i<=Length[todo],q=todo[[i++]];
    Do[u=edge[h,q,b];v=edge[f,p[[q+1]],b];
      If[p[[u+1]]<0,p[[u+1]]=v;AppendTo[todo,u],If[p[[u+1]]=!=v,Throw[$Failed]]],{b,0,1}]];
  If[Union[p]===Range[0,size[f]-1],p,$Failed]]];
statePath[f_,x_] := FoldList[edge[f,#1,#2]&,0,bits[x]];
visits[f_,x_] := With[{u=uses[f,x]},Join[Last[u],UnitVector[size[f],First[u]+1]]];
change[f_,x_,y_] := visits[f,y]-visits[f,x];

columns[f_,v_,q_] := v[[{1+2 q,2+2 q,1+2 size[f]+q}]];
copies[p_,q_] := Flatten[Position[p,q]]-1;
children[p_] := First[Keys[Select[Counts[p],#>1&]]];
mark[x_] := Which[x<0,Style[x,teal,Bold],x>0,Style[x,rust,Bold],True,hint[0]];
label[q_,s_] := If[q===s,Style[q,violet,Bold],q];
transitions[f_,h_,p_] := With[{s=children[p]},
  viewport[table[{"Old","0 goes to","1 goes to","New","0 goes to","1 goes to"},
    Flatten[Table[Map[Function[u,{label[q,s],edge[f,q,0],edge[f,q,1],
      If[q===s,Style[u,violet,Bold],u],edge[h,u,0],edge[h,u,1]}],copies[p,q]],{q,0,size[f]-1}],1]],
    size[h],230]];
(* Numbering counts visits to each digit edge first, followed by stops.
   Sum the image minus input on the same words for each memory. *)
totals[f_,pairs_] := Total[#[[3]] change[f,#[[1]],#[[2]]]& /@ pairs];
excluded[v_] := Min[v]>=0 && Max[v]>0;
triplet[f_,v_,q_] := mark /@ columns[f,v,q];
effect[f_,h_,p_,pairs_] := With[{s=children[p],a=totals[f,pairs],b=totals[h,pairs]},
  table[{"Memory","State","Δ digit 0","Δ digit 1","Δ stops","Minimum anywhere"},Join[
    {Join[{"Before",s},triplet[f,a,s],{mark[Min[a]]}]},
    Map[Function[u,Join[{"After",Style[u,Bold,violet]},triplet[h,b,u],{mark[Min[b]]}]],copies[p,s]]]]];
(* Read only the written digits low end first. Ending at a state charges
   that state's fee once, even for an empty input. *)
pathRows[f_,h_,p_,x_] := Module[{s=children[p],a=statePath[f,x],b=statePath[h,x],bs=Append[bits[x],"End"]},
  Table[{i-1,bs[[i]],label[a[[i]],s],If[a[[i]]===s,Style[b[[i]],Bold,violet],b[[i]]]},
    {i,Length[bs]}]];
pathView[f_,h_,p_,x_,name_] := With[{r=pathRows[f,h,p,x]},
  Column[{title[Row[{name,"   ",x}]],
    mono[If[x===0,"∅",IntegerString[x,2]]],
    viewport[table[{"Step","Read","Old","New"},r],Length[r],275]},Spacings->.65]];

reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d222b","report.json"}]];
reportSHA="3bf679a7f50f0b4b50351671c8d059d77c89a8729be3993f53b375e4a50ba62d";
ids={315,5022,13814,13815,13820,14247,17169,28706,28935,40338,40374,40554};
methods=<|"guided"->"Guided","random"->"Random","suffix"->"Last digits","ordered"->"Size order"|>;
tabs={"Comparison","Runs","By size","Split","Trace split","Orbit"};
outcomes={"single","joint","infeasible","unresolved","passed"};
frequencies[u_] := Total[Prepend[Lookup[#,outcomes],#["attempts"]]& /@ u["levels"]];
pairs[r_] := With[{e=r["example"]},
  Function[w,{First[w],Last[orbit[r["rows"],First[w],e["gap"]]],Last[w]}] /@ e["weights"]];
exampleQ[r_] := With[{e=r["example"]},
  e===Null || (AssociationQ[e] && MemberQ[{1,2},e["gap"]] &&
    MatchQ[e["weights"],{{_Integer,_Integer}..}] && AllTrue[e["weights"],First[#]>=0 && Last[#]>0&] &&
    ListQ[e["projection"]] && projection[e["before"],e["after"]]===e["projection"] &&
    excluded[totals[e["before"],pairs[r]]])];
won[u_] := u["status"]==="proved";
runQ[u_] := AssociationQ[u] && KeyExistsQ[methods,u["method"]] &&
  MemberQ[{"proved","timeout","exhausted"},u["status"]] && NumberQ[u["elapsed"]] && u["elapsed"]>=0 &&
  IntegerQ[u["largest"]] && u["largest"]>=0 && IntegerQ[u["attempts"]] && u["attempts"]>=0 &&
  MatchQ[u["levels"],{__Association}] && Last[u["levels"]]["states"]===u["largest"] &&
  AllTrue[u["levels"],VectorQ[Lookup[#,Join[{"states","attempts"},outcomes]],IntegerQ[#] && #>=0&]&] &&
  First[frequencies[u]]===u["attempts"] && Last[frequencies[u]]===Boole[won[u]] &&
  If[won[u],OrbitEvolutionLab`D222Baseline`Private`readerQ[u["price"]] &&
    Length[u["price"]["end"]]<=u["largest"],u["price"]===Null];
caseQ[r_] := AssociationQ[r] && decode[r["code"]]===r["rows"] && StringQ[r["family"]] &&
  Sort[Lookup[r["runs"],"method"]]===Sort[Keys[methods]] && AllTrue[r["runs"],runQ] &&
  ListQ[r["extensions"]] && (r["extensions"]==={} ||
    (Sort[Lookup[r["extensions"],"method"]]===Sort[Rest[Keys[methods]]] && AllTrue[r["extensions"],runQ])) &&
  exampleQ[r];
validQ[d_] := AssociationQ[d] && NumberQ[d["seconds"]] && d["seconds"]>0 &&
  MatchQ[d["cases"],{__Association}] && Sort[Lookup[d["cases"],"code"]]===ids && AllTrue[d["cases"],caseQ];
D222bSplitsData[path_String:reportFile] := Quiet[Check[If[!pinnedQ[path,reportSHA],$Failed,
  With[{d=Import[path,"RawJSON"]},If[TrueQ[validQ[d]],
    <|"seconds"->d["seconds"],"cases"->KeySort[AssociationThread[Lookup[d["cases"],"code"],d["cases"]]]|>,$Failed]]],$Failed]];

(* The table always uses the original time budget. Keep a longer challenge
   separate, even if it supplies a different proof of the same task. *)
trial[r_,m_] := SelectFirst[r["runs"],#["method"]===m&];
status[u_] := If[won[u],Style[Row[{Length[u["price"]["end"]]," states"}],Bold,teal],
  If[u["status"]==="timeout",hint["Time limit"],hint["Exhausted"]]];
jump[x_,go_] := Button[Style[ToString[x],teal,Bold],go[x],Appearance->"Frameless"];
coverage[d_,go_] := Module[{cs=Values[d["cases"]],proofs,extra},
  proofs[m_] := Select[cs,won[trial[#,m]]&];
  extra=Select[cs,#["extensions"]=!={}&];
  Column[{
    title[Row[{"Which searches recovered a proof?     ·     ",d["seconds"]," seconds per method and machine"}]],
    line["Select a machine number to compare the runs. A state count gives the size of a successful price reader. A time limit or an exhausted search only describes this run."],
    table[Join[{"Machine","Family"},Values[methods]],
      Table[Join[{jump[r["code"],go],mono[r["family"]]},Table[status[trial[r,m]],{m,Keys[methods]}]],{r,cs}],
      Center],
    table[Join[{"Coverage"},Values[methods]],{
      Prepend[Table[Length[proofs[m]],{m,Keys[methods]}],"Machines"],
      Prepend[Table[Length[Union[#["family"]& /@ proofs[m]]],{m,Keys[methods]}],"Families"]},Center],
    note[Column[{
      line["Guided and Random split one state at a time. Last digits remembers recent bits together with the scanner state. Size order tries small readers first."],
      line[If[extra==={},"These are the original runs. No longer control runs were recorded.",
        Row[{"See Runs for the separate 10× controls on ",Row[jump[#["code"],go]& /@ extra,", "],"."}]]]
    }]],
    line[hint["Families can contain related machines. The totals include the warm-up on 315."]]
  },Spacings->.77]];
key[u_,budget_] := budget<>"  "<>methods[u["method"]];
allRuns[r_] := Association@Flatten[
  Table[With[{k=If[g==="runs","1×","10×"]},(key[#,k]->#)& /@ r[g]],{g,{"runs","extensions"}}]];
choices[r_] := Join[<|"Width only"->Null|>,#["price"]& /@ Select[allRuns[r],won]];
focus[r_,m_] := If[KeyExistsQ[allRuns[r],m],m,First[Keys[allRuns[r]]]];
current[r_,k_] := If[KeyExistsQ[choices[r],k],k,First[Keys[choices[r]]]];
rowsFor[us_,budget_,go_] := Table[With[{k=key[u,budget]},
  {budget,methods[u["method"]],NumberForm[u["elapsed"],{7,3}],u["attempts"],u["largest"],status[u],
   If[won[u],u["price"]["gap"],"—"],If[won[u],Button["Follow",go[k]],""]}],{u,us}];
runView[r_,seconds_,split_,follow_] := With[{e=r["example"]},
  Column[{
    title[Row[{"Machine ",r["code"],"     ·     Family ",r["family"],"     ·     1× = ",seconds," seconds"}]],
    table[{"Time","Method","Seconds","Tables","Largest","Outcome","Stride",""},
      Join[rowsFor[r["runs"],"1×",follow],rowsFor[r["extensions"],"10×",follow]]],
    line["The Tables column counts completed memory trials. Largest gives the largest state count tried. Open By size to see how each run ended."],
    If[e===Null,note["No guided split was saved for this machine."],
      note[Column[{title["One step of guided search"],
        line[Row[{size[e["before"]]," states become ",size[e["after"]]," at stride ",e["gap"],
          ". The old reader fails on a weighted sum of ",Length[e["weights"]]," comparisons."}]],
        Button["Inspect this split",split[]]}],mint]],
    Button["Follow the widths",follow["Width only"]],
    line[hint["A finite sample can eliminate a particular reader. Separating the sample is only a step toward an all-input proof."]]
  },Spacings->1]];
bySize[r_,m_] := With[{us=allRuns[r],k=focus[r,m]},
  Column[{
    title[Row[{r["code"],"     ·     Where did the searches stop?"}]],
    line["The Tables column counts completed trials. The next five columns count stride checks. A table may face both strides. A time limit can interrupt a trial between checks."],
    table[{"Run","Tables","Single","Joint","No fit","Unresolved","Proved"},
      KeyValueMap[Prepend[frequencies[#2],If[#1===k,Style[#1,teal,Bold],#1]]&,us]],
    title[Row[{k,"     ·     Reader size in states"}]],
    viewport[table[{"States","Tables","Single","Joint","No fit","Unresolved","Proved"},
      Lookup[#,Join[{"states","attempts"},outcomes]]& /@ us[k]["levels"]],Length[us[k]["levels"]],237],
    note[Column[{
      line["A single input can rule out a reader at one stride. Joint counts checks that needed a weighted sum of several inputs. Both kinds can avoid the full fit."],
      line["No fit means the solver reported infeasibility. Unresolved records a check that could not decide. Only Proved includes a checked price on all words."]
    }]]
  },Spacings->.87]];

absent[r_] := Column[{title[Row[{"Machine ",r["code"]}]],
  note["No guided split was saved here. Choose another machine to inspect a split.",apricot]}];
splitView[r_,go_] := Module[{e=r["example"],f,h,p,z,s,old,after},
  If[e===Null,Return[absent[r]]];
  {f,h,p}=Lookup[e,{"before","after","projection"}];z=pairs[r];s=children[p];
  old=totals[f,z];after=totals[h,z];
  Column[{
    title[Row[{r["code"],"     ·     Old state ",s," becomes ",Row[copies[p,s]," and "],"     ·     Stride ",e["gap"]}]],
    line["The violet rows share one old state. Each row shows the state reached on each digit. Replacing every new state by its old state gives back the original transitions."],
    transitions[f,h,p],
    line["Choose an input to trace it. Each comparison contributes its weight times the change in visits from input to image. Green marks a decrease."],
    viewport[table[{"Input","Image","Weight","Width change","Weighted change"},
      Table[With[{dw=Length[bits[u[[2]]]]-Length[bits[u[[1]]]]},
        {jump[u[[1]],go],u[[2]],u[[3]],dw,u[[3]] dw}],{u,z}]],Length[z],125],
    line[Row[{"Weighted changes     ·     Width gain   ",Total[Take[old,Length[f]]],
      "     ·     Drop per unit of weight   ",Max[0,-Min[after]]/Total[z[[All,3]]]}]],
    effect[f,h,p,z],
    note[Column[{
      line["Each digit costs at least one. Before the split every count has a nonnegative change, and at least one digit count rises. The weighted price must rise."],
      line[If[excluded[after],"All counts are still nondecreasing in this sum. These same inputs rule out every price on this new reader at this stride.",
        "A count now drops in the weighted sum. The same sum no longer excludes every price. Other comparisons can still rule this reader out."]]
    }],If[excluded[after],apricot,mint]]
  },Spacings->.71]];
traceView[r_,x_,follow_] := Module[{e=r["example"],f,h,p,s,y,z},
  If[e===Null,Return[absent[r]]];
  {f,h,p}=Lookup[e,{"before","after","projection"}];s=children[p];
  y=Last[orbit[r["rows"],x,e["gap"]]];z={{x,y,1}};
  Column[{
    title[Row[{r["code"],"     ·     ",x," → ",y,"     ·     Stride ",e["gap"]}]],
    line["Read the low digit first. Each row shows the states before reading the digit. The last line gives the stopping state. Violet marks visits to the split state and its copies."],
    Row[{pathView[f,h,p,x,"Input"],pathView[f,h,p,y,"Image"]},Spacer[38]],
    line["This comparison alone, with weight one"],
    effect[f,h,p,z],
    line[hint["Add the two new rows column by column to recover the old row. The minimum is over every digit and stop count in that memory."]],
    Button["Follow this input",follow[]]
  },Spacings->.92]];
orbitView[r_,k_,x_,n_,j_] := Module[{a=choices[r][k],raw,t,v,l},
  raw=a===Null;
  t=If[raw,OrbitEvolutionLab`D222Baseline`Private`widthTrace[r["rows"],x,n,0],
    OrbitEvolutionLab`D222Baseline`Private`trace[r["rows"],a,x,n]];
  v=t[[j+1]];
  Column[{
    title[Row[{r["code"],"     ·     ",k,"     ·     Start ",x,If[raw,"",Row[{"     ·     Stride ",a["gap"]}]]}]],
    line[Row[{Style["Width",Bold,rust],If[raw,"",Style["        Price",Bold,teal]],
      If[raw,"",Style["        Initial price for this tick class",Bold,violet]]}]],
    If[raw,OrbitEvolutionLab`D222Baseline`Private`widthChart[t,j],OrbitEvolutionLab`D222Baseline`Private`plot[t,j]],
    table[{"Tick","Value","Width","Price","Ceiling"},{{j,v[[2]],v[[3]],If[raw,"—",v[[4]]],If[raw,"—",v[[5]]]}}],
    If[raw,note["This trace shows observed widths only. The graph alone cannot prove a bound for all future ticks.",apricot],
      l=OrbitEvolutionLab`D213Ingredients`Private`ledger[a,v[[2]]];
      Column[{
        line["The price reader at the selected tick starts in state 0. It reads only the written bits and pays a final fee even for zero."],
        viewport[table[{"State","Read","Next","Charge","Running price"},l],Length[l],192],
        note[Row[{"Every value on this orbit is below 2^",Max[t[[All,5]]],".     Initial prices     ",Row[Take[t[[All,4]],a["gap"]],", "]}],mint]
      },Spacings->.84]]
  },Spacings->.83]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.22b report.",Bold,rust],
  line["Restore examples/d2/d222b/report.json and keep the Wolfram packages beside this notebook."],mono[path]}];
panel[d_,path_] := With[{cs=d["cases"],seconds=d["seconds"]},
  DynamicModule[{tab="Comparison",code=315,input="1",k="Width only",m="1×  Guided",n=8,j=0},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Comparison","",
        Row[{hint["Machine"],PopupMenu[Dynamic[code,(code=#;k="Width only";j=0)&],ids],
          Switch[tab,"By size",Row[{hint["Run"],PopupMenu[Dynamic[focus[cs[code],m],(m=#)&],Keys[allRuns[cs[code]]]]},Spacer[9]],
           "Trace split"|"Orbit",Row[{
            If[tab==="Orbit",PopupMenu[Dynamic[current[cs[code],k],(k=#)&],Keys[choices[cs[code]]]],Nothing],hint["Start"],
            InputField[Dynamic[input,(input=#;j=0)&],String,FieldSize->12,ContinuousAction->False],
            Button["0",input="0";j=0],Button["1",input="1";j=0],
            If[cs[code]["example"]===Null,"",
              With[{x=First[First[cs[code]["example"]["weights"]]]},Button["First witness",input=ToString[x];j=0]]]
          },Spacer[9]],_,""]},Spacer[13]]],TrackedSymbols:>{tab,code}],
      Dynamic[If[tab==="Orbit",Row[{hint["Ticks"],SetterBar[Dynamic[n,(n=#;j=Min[n,j])&],{8,16,32}],
        hint["Inspect"],Slider[Dynamic[j],{0,n,1},ImageSize->240],Dynamic[j]},Spacer[11]],""],TrackedSymbols:>{tab,n}],
      Dynamic[Module[{r=cs[code],x=seed[input]},
        Which[tab==="Comparison",coverage[d,(code=#;k="Width only";j=0;tab="Runs")&],
          tab==="Runs",runView[r,seconds,(tab="Split")&,(k=#;j=0;tab="Orbit")&],
          tab==="By size",bySize[r,m],
          tab==="Split",splitView[r,(input=ToString[#];j=0;tab="Trace split")&],
          x===$Failed,Column[{note["Enter one to twelve decimal digits.",apricot]}],
          tab==="Trace split",traceView[r,x,(j=0;k="Width only";tab="Orbit")&],
          tab==="Orbit",orbitView[r,current[r,k],x,n,j]]
      ],TrackedSymbols:>{tab,code,input,k,m,n,j}],
      Tooltip[hint["D2.22b     •     Saved searches and local arithmetic     •     No solver or model calls"],path]
    },Spacings->.73]]];
D222bSplitsView[path_String:reportFile] := panel[D222bSplitsData[path],path];
End[];
EndPackage[];
