(* D2.22 reads a fixed public task list and offline proof results.
   Following a link to a source is optional. No code is imported from a report. *)
BeginPackage["OrbitEvolutionLab`D222Baseline`"];
D222BaselineData::usage="D222BaselineData[] loads the published tasks and enumeration results.";
D222BaselineView::usage="D222BaselineView[] compares proof coverage, locates the withheld steps and follows individual orbits.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D213Ingredients.wl"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
short=OrbitEvolutionLab`D28Clocks`Private`short;
ledger=OrbitEvolutionLab`D213Ingredients`Private`ledger;
price=OrbitEvolutionLab`D213Ingredients`Private`price;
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
seed[s_] := If[StringQ[s] && StringMatchQ[s,RegularExpression["[0-9]{1,12}"]],FromDigits[s],$Failed];
width[x_] := Length[bits[x]];
orbit[rows_,x_,n_] := NestList[tick[rows,#]&,x,n];
viewport[body_,n_,max_] := Pane[body,ImageSize->{Automatic,Min[max,43+34 n]},Scrollbars->Automatic];
meter[k_,n_,ink_] := Graphics[{{sky,Rectangle[{0,0},{n,1}]},{ink,Rectangle[{0,0},{k,1}]}},
  PlotRange->{{0,n},{0,1}},ImagePadding->None,ImageSize->{165,11},AspectRatio->Full];
readerQ[a_] := AssociationQ[a] && MemberQ[{1,2},a["gap"]] &&
  With[{n=Length[a["end"]]},
    1<=n<=24 && VectorQ[a["end"],IntegerQ[#] && #>=0&] &&
    Length[a["next"]]===2 n && VectorQ[a["next"],IntegerQ[#] && 0<=#<n&] &&
    Length[a["pay"]]===2 n && VectorQ[a["pay"],IntegerQ[#] && #>0&]];

(* The first g prices give one ceiling for each residue class of tick number.
   The finite trace illustrates what the published certificate proves. *)
trace[rows_,a_,x_,n_] := With[{v=orbit[rows,x,n],g=a["gap"]},
  With[{p=price[a,#]& /@ v},Table[{i,v[[i+1]],width[v[[i+1]]],p[[i+1]],p[[1+Mod[i,g]]]},{i,0,n}]]];
plot[t_,i_] := With[{n=Length[t]-1,top=Max[1,Max[t[[All,3;;5]]]]},
  Graphics[{{GrayLevel[.92],Rectangle[{0,0},{n,top}]},
    {White,Table[Line[{{j,0},{j,top}}],{j,0,n}]},
    {navy,AbsoluteThickness[1.3],Line[{{i,0},{i,top}}]},
    Table[With[{xy=t[[All,{1,k}]]},
      {Switch[k,5,Directive[violet,Dashed],4,Directive[teal,AbsoluteThickness[2.5]],3,Directive[rust,AbsoluteThickness[1.5]]],
       Line[xy],AbsolutePointSize[Switch[k,5,13,4,9,3,5]],Point[xy[[i+1]]]}],{k,5,3,-1}]},
   Axes->True,AxesStyle->GrayLevel[.45],Ticks->{Range[0,n,Max[1,n/8]],Automatic},
   PlotRange->{{-.25,n+.25},{-.1top,1.1top}},ImageSize->{650,157},AspectRatio->Full]];

bundle=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d222"}]];
tasksFile=FileNameJoin[{bundle,"tasks.json"}];reportFile=FileNameJoin[{bundle,"report.json"}];
tasksSHA="97cf29a5b78d2498a8974b0e44b01548f61288d881c162514cf2e0bbab45ecda";
reportSHA="256bad6e55f55b92194bd2286ddbce045bdc000fdf986c1c9dc471f1cd0ed729";
reviewFile=FileNameJoin[{bundle,"review.json"}];
reviewSHA="3a6f1895983cfcc2bef7265df48c6e51891ccf4b59e2548136d592c107d164b7";
tabs={"Coverage","Task","Orbit","Read bits","Exclusions"};
kinds=<|"bound"->"Bound","certificate"->"Certificate","whole goal"->"Whole goal"|>;
meaning=<|
  "bound"->"The Lean argument used a bound on every future value. Remove that bound and ask for one that can replace it.",
  "certificate"->"Remove the checked certificate. A replacement can use different charges and different memory.",
  "whole goal"->"Ask for a new proof of eventual repetition. A win here need not recover a helper used by the original proof."|>;
taskQ[t_] := t["rows"]===decode[t["code"]] && KeyExistsQ[kinds,t["kind"]] &&
  MemberQ[Lookup[t["sites"],"kind"],t["kind"]] && AllTrue[t["sites"],
    KeyExistsQ[kinds,#["kind"]] && StringEndsQ[#["path"],".lean"] && IntegerQ[#["line"]] && #["line"]>0&];
resultQ[r_,budget_] := IntegerQ[r["rank"]] && 0<=r["rank"]<=budget &&
  IntegerQ[r["tried"]] && r["tried"]===If[r["rank"]===0,budget,r["rank"]] &&
  r["tried"]===r["screened"]+r["checked"] && AllTrue[r["terms"],MemberQ[events,#]&] &&
  MemberQ[Range[0,4],r["window"]] && (r["direct"]===Null || readerQ[r["direct"]]) &&
  If[r["rank"]===0,r["price"]===Null,readerQ[r["price"]]];
validQ[t_,d_] := AssociationQ[t] && AssociationQ[d] && d["budgets"]==={2048,20480} && d["alphabet"]===events &&
  MatchQ[t["tasks"],{__Association}] && MatchQ[d["results"],{__Association}] &&
  DuplicateFreeQ[Lookup[t["tasks"],"code"]] && Lookup[t["tasks"],"code"]===Lookup[d["results"],"code"] &&
  AllTrue[t["tasks"],taskQ] && AllTrue[d["results"],resultQ[#,Last[d["budgets"]]]&] &&
  And@@MapThread[Function[{task,result},AllTrue[result["exclusions"],exclusionQ[task["rows"],#]&]],
    {t["tasks"],d["results"]}];
pinnedQ[path_,hash_] := FileType[path]===File && FileByteCount[path]<=2^23 &&
  FileHash[path,"SHA256","HexString"]===hash;
D222BaselineData[path_String:reportFile,manifest_String:tasksFile] := Quiet[Check[
  If[!pinnedQ[path,reportSHA] || !pinnedQ[manifest,tasksSHA] || !pinnedQ[reviewFile,reviewSHA],$Failed,
    With[{t=Import[manifest,"RawJSON"],d=Import[path,"RawJSON"],
      extra=Association[(#["code"]->#)& /@ Import[reviewFile,"RawJSON"]]},
      If[TrueQ[validQ[t,d]],<|"base"->t["base"],"budgets"->d["budgets"],
        "cases"->AssociationThread[Lookup[t["tasks"],"code"],MapThread[Function[{a,b},
          Join[a,b,Lookup[extra,a["code"],<|"memory"->Null,"fixed"->Null,"reviewTerms"->{}|>]]],
          {t["tasks"],d["results"]}]]|>,$Failed]]],
  $Failed]];

(* Use distinct goals throughout. Several files can supply the same task. *)
won[r_,limit_] := 0<r["rank"]<=limit;
methods={"1×","10×","Scanner","Window"};
covered[r_,m_,budgets_] := Switch[m,
  "1×",won[r,First[budgets]], "10×",won[r,Last[budgets]],
  "Scanner",AssociationQ[r["direct"]], "Window",r["window"]>0];
countRows[cases_,budgets_] := Table[
  With[{ws=Select[cases,covered[#,m,budgets]&]},
    {m,Length[ws],Length[DeleteDuplicates[Lookup[ws,"family"]]]}],{m,methods}];
flag[ok_,x_] := If[ok,Style[x,teal,Bold],hint["—"]];
jump[r_,go_] := With[{c=r["code"]},Button[Style[ToString[c],teal,Bold],go[c],Appearance->"Frameless"]];
remaining[r_] := r["rank"]===0 && r["direct"]===Null && r["window"]===0 && !excluded[r];
summary[d_,filter_,go_] := Module[{all=Values[d["cases"]],bs=d["budgets"],cs,n,f},
  cs=Switch[filter,"all",all,"remaining",Select[all,remaining],"review",Select[all,#["memory"]=!=Null&],_,Select[all,#["kind"]===filter&]];
  If[cs==={},Return[Column[{title["No tasks remain after these checks."]}]]];
  If[filter==="review",Return[Column[{
    title["Independent review     ·     Results after the frozen run"],
    line["The original controls covered 13 tables. Claude found formulas for the other three allowed by the language. Four-state readers give two further proofs outside it."],
    table[{"Machine","Formula stride","Extra terms","Four-state stride","Reader index"},
      Table[{jump[r,go],If[r["fixed"]===Null,"Excluded",r["fixed"]["gap"]],
        If[r["fixed"]===Null,"—",Length[r["reviewTerms"]]],r["memory"]["gap"],r["readerIndex"]},{r,cs}]],
    line["Click a machine, then choose Orbit. For 14235 switch methods to compare both proofs. For 10134 compare Four states with the Exclusions panel."],
    note["All eight certificates passed Lean. The original ranking and attempt counts are unchanged.",mint]
  },Spacings->1]]];
  n=Length[cs];f=Length[DeleteDuplicates[Lookup[cs,"family"]]];
  Column[{
    title[Row[{"Proof coverage     ·     ",n," machines in ",f," families"}]],
    line[Row[{"Each machine counts once. The full list has ",Total[Length[#["sites"]]& /@ all],
      " source bindings for ",Length[all]," machines. A family ignores the starting state and state names."}]],
    table[{"Method","Machines","Coverage","Families with a win"},
      ({First[#],Row[{#[[2]]," of ",n}],meter[#[[2]],n,If[MemberQ[{"1×","10×"},First[#]],teal,violet]],
        Row[{Last[#]," of ",f}]}& /@ countRows[cs,bs])],
    line[Row[{"Enumeration tries up to ",First[bs]," proposals at 1× and ",Last[bs],
      " at 10×. Both follow the same order. Scanner fits charges to scanner states. Window checks up to four ticks."}]],
    viewport[table[{"Machine","Task","Family","1×","10×","First hit","Scanner","Window"},
      Table[{jump[r,go],kinds[r["kind"]],mono[r["family"]],flag[won[r,First[bs]],"yes"],
        flag[won[r,Last[bs]],"yes"],flag[r["rank"]>0,r["rank"]],flag[AssociationQ[r["direct"]],"yes"],
        flag[r["window"]>0,Row[{"g = ",r["window"]}]]},{r,cs}]],n,255],
    line[hint["Click a machine number to inspect its task. A dash means this method found no proof in budget. Each goal already has a public proof."]],
    note[Column[{Style["After the frozen run",Bold,teal],
      line[Row[{"The review closed all ",Count[all,_?remaining]," baseline gaps. That makes 16 proofs and 14 exclusions. Different four-state memories add 2469 and 10134. Choose Review to inspect all five."}]]}],mint]
  },Spacings->.78]];

sourceLink[base_,s_] := Hyperlink[FileNameTake[s["path"]]<>"   L"<>ToString[s["line"]],
  "https://github.com/smangano/numlogic/blob/"<>base<>"/"<>s["path"]<>"#L"<>ToString[s["line"]]];
taskView[d_,r_,go_,follow_] := Module[{w=r["price"],u=r["direct"],s=r["sites"],ng},
  ng=Select[Values[d["cases"]],#["code"]=!=r["code"] && #["family"]===r["family"]&];
  Column[{
    title[Row[{r["code"],"     ·     ",kinds[r["kind"]],"     ·     Family ",mono[r["family"]]}]],
    line[meaning[r["kind"]]],
    line["The search receives the six transition rows. It must bound every orbit for all time, allowing a different ceiling for each start. Click a link to see an original proof."],
    viewport[table[{"Original Lean source on GitHub","Task at this site"},
      {sourceLink[d["base"],#],kinds[#["kind"]]}& /@ s],Length[s],174],
    Row[{hint["Other starts in this family"],If[ng==={},hint["None in this list"],Row[jump[#,go]& /@ ng,Spacer[10]]]},Spacer[12]],
    table[{"Order","Tried","Sample rejects","Product checks","First hit"},
      {{"By size",r["tried"],r["screened"],r["checked"],flag[r["rank"]>0,r["rank"]]}}],
    note[If[w===Null,
      "No enumerated rule supplied the required ceiling within the larger budget. The original proof still applies.",
      Column[{Style[Row[{"Hit ",r["rank"],"     ·     Stride ",w["gap"],"     ·     ",Length[w["end"]]," reader states"}],Bold,teal],
        line[Row[{"Price  =  ",mono[StringRiffle[Prepend[r["terms"],"width"]," + "]]}]]}]],
      If[w===Null,apricot,mint]],
    line[Row[{"Direct controls     ",hint["Scanner   "],flag[u=!=Null,"yes"],Spacer[20],
      hint["Window   "],flag[r["window"]>0,Row[{"stride ",r["window"]}]]}]],
    If[r["memory"]===Null,Nothing,line[Style[If[r["fixed"]===Null,
      "Review     A four-state reader proves a ceiling outside the 29-count language. Follow its orbit and compare Exclusions.",
      "Review     Choose Review formula or Four states under Orbit to compare the two later proofs."],teal]]],
    Row[{Button["Follow orbit",follow["Orbit"]],Button["Read bits",follow["Read bits"]],
      If[w===Null,Button["Check exclusions",follow["Exclusions"]],""]},Spacer[12]],
    line[hint["One rule has to work on every input. A proof of repetition alone does not determine the entry time or the exact period."]]
  },Spacings->.75]];

(* Uncompiled interpretation of the 29 extra counts, in protocol order.
   A sum of copies is tested independently of the generated price reader. *)
registers={"last","index","parity","state"};
tests=Flatten[Table[{registers[[k]],v},{k,4},{v,0,If[k===4,2,1]}],1];
events=Join[{"zero","one"},Flatten[Table[key<>":"<>First[pair]<>"="<>ToString[Last[pair]],
  {pair,tests},{key,{"zero","one","end"}}]]];
eventValues[rows_,x_] := Module[{z={0,0,0,0},counts=ConstantArray[0,{9,3}],w=bits[x],mask},
  mask[] := Flatten[Table[UnitStep[-Abs[z[[j]]-Range[0,If[j===4,2,1]]]],{j,4}]];
  Do[counts[[All,b+1]]=counts[[All,b+1]]+mask[];
     z={b,1-z[[2]],BitXor[z[[3]],b],First[rows[[1+2 z[[4]]+b]]]},{b,w}];
  counts[[All,3]]=mask[];
  Join[{Count[w,0],Count[w,1]},Flatten[counts]]];
byTerms[rows_,terms_,x_] := width[x]+Total[Lookup[
  AssociationThread[events,eventValues[rows,x]],terms]];
scan=OrbitEvolutionLab`D28Clocks`Private`scan;
available[r_] := Join[If[r["price"]===Null,{},{"Enumeration"}],
  If[r["direct"]===Null,{},{"Scanner"}],If[r["window"]===0,{},{"Window"}],
  If[r["fixed"]===Null,{},{"Review formula"}],If[r["memory"]===Null,{},{"Four states"}],{"Width only"}];
which[r_,key_] := If[MemberQ[available[r],key],key,First[available[r]]];
reader[r_,key_] := Switch[key,"Enumeration",r["price"],"Scanner",r["direct"],
  "Review formula",r["fixed"],"Four states",r["memory"],_,Null];
termsFor[r_,key_] := Switch[key,"Enumeration",r["terms"],"Review formula",r["reviewTerms"],_,None];

(* A window proof protects a width at least g. Smaller inputs may grow. *)
widthTrace[rows_,x_,n_,g_] := With[{v=orbit[rows,x,n]},
  With[{cap=If[g>0,Max[g,width /@ Take[v,g]],None]},
    MapIndexed[{First[#2]-1,#1,width[#1],width[#1],cap}&,v]]];
widthChart[t_,j_] := With[{n=Length[t]-1,top=Max[1,Max[t[[All,3]]]]},
  Graphics[{{GrayLevel[.92],Rectangle[{0,0},{n,top}]},{navy,Line[{{j,0},{j,top}}]},
    {rust,AbsoluteThickness[1.7],Line[t[[All,{1,3}]]],AbsolutePointSize[8],Point[t[[j+1,{1,3}]]]}},
    Axes->True,AxesStyle->GrayLevel[.45],Ticks->{Range[0,n,Max[1,n/8]],Automatic},
    PlotRange->{{-.25,n+.25},{-.1top,1.1top}},ImageSize->{650,157},AspectRatio->Full]];
orbitView[r_,key_,x_,n_,j_,go_] := Module[{a=reader[r,key],t,selected,g,raw=key==="Width only",window=key==="Window"},
  g=Which[raw,0,window,r["window"],True,a["gap"]];
  t=If[a===Null,widthTrace[r["rows"],x,n,g],trace[r["rows"],a,x,n]];
  selected=t[[j+1]];
  Column[{
    title[Row[{r["code"],"     ·     ",key,If[raw,"","     ·     Stride "<>ToString[g]],"     ·     Start ",x}]],
    line[Row[{Style["Width",Bold,rust],If[a===Null,"",Style["        Price",Bold,teal]],
      If[raw,"",Style["        Ceiling",Bold,violet]],Spacer[20],hint["Time runs from left to right. Move the marker to inspect a tick."]}]],
    If[raw,widthChart[t,j],plot[t,j]],
    table[{"Tick","Value","Width","Price","Ceiling",""},
      {{j,short[selected[[2]]],selected[[3]],If[a===Null,"—",selected[[4]]],If[raw,"—",selected[[5]]],
        Button["Read this value",go[]]}}],
    Which[raw,note["The orange line gives the observed width only. A finite trace cannot show whether the orbit always stays bounded.",apricot],
      window,note[Column[{Style[Row[{"Every later value is below 2^",Last[selected]}],teal,Bold],
        line["Use the largest width over the first stride, raised to at least the stride itself. The window certificate keeps this ceiling valid even when a short input grows."]}],mint],
      True,note[Column[{Style[Row[{"Every value is below 2^",Max[t[[All,5]]],"     ·     Initial prices   ",
        Row[Take[t[[All,4]],g],", "]}],teal,Bold],
        line["Each digit costs at least one. Compare prices at ticks one stride apart. The corresponding initial price bounds each later width, and the maximum covers all ticks."]}],mint]],
    line[hint["The notebook recomputes this example from the public rows. The separate Lean check covers every start and every tick for a successful rule."]]
  },Spacings->.87]];
bitView[r_,key_,x_,j_] := Module[{a=reader[r,key],rows=r["rows"],v,data,terms=termsFor[r,key]},
  v=Last[orbit[rows,x,j]];
  data=If[a===Null,scan[rows,v],ledger[a,v]];
  Column[{
    title[Row[{r["code"],"     ·     ",key,"     ·     Tick ",j,"     ·     Value ",short[v]}]],
    line[Row[{"Binary    ",mono[If[v===0,"∅",IntegerString[v,2]]],"      Width    ",width[v]}]],
    If[a===Null,
      Column[{
        line["Read from right to left. The scanner appends two zero inputs to flush its state. Discard its first output. Read the retained outputs low bit first."],
        viewport[table[{"Source","State in","Bit","State out","Raw output","Retain?"},
          MapIndexed[Prepend[Append[#1,If[First[#2]===1,"no","yes"]],If[First[#2]>width[v],"flush","written"]]&,data]],
          Length[data],283],
        note[Row[{"Next value     ",short[tick[rows,v]],"       Width     ",width[tick[rows,v]]}]]
      },Spacings->1],
      Column[{
        line["The price reader starts at state zero. Read only written bits, from right to left. Add the fee at the final state even when the input has no digits."],
        viewport[table[{"State in","Digit","State out","Charge","Running price"},data],Length[data],225],
        note[Row[{"Total price     ",Style[Last[Last[data]],Bold,teal],
          "         End fee     ",Last[data][[4]],If[ListQ[terms],Row[{"         From the formula     ",
          Style[byTerms[rows,terms,v],Bold,teal]}],""]}],mint],
        If[ListQ[terms],line[mono[StringRiffle[Prepend[DeleteDuplicates[terms] /. t_String :>
          If[Count[terms,t]>1,ToString[Count[terms,t]]<>" × "<>t,t],"width"]," + "]]],
          line[hint[If[key==="Four states","This proof uses a separate four-state memory from Claude’s review.",
            "This direct control fits the scanner’s own state. Its prices are independent of the enumeration."]]]]
      },Spacings->.9]]
  },Spacings->.9]];

(* A witness combines inequalities at different starts, all at the same
   stride. Recompute every component even when only one count is displayed. *)
features[rows_,x_] := Prepend[eventValues[rows,x],width[x]];
deltas[rows_,e_] := Map[Function[p,With[{x=First[p]},
  With[{y=Last[orbit[rows,x,e["gap"]]]},{x,y,Last[p],features[rows,y]-features[rows,x]}]]],e["weights"]];
combine[z_] := z[[All,3]].z[[All,4]];
exclusionQ[rows_,e_] := MemberQ[{1,2},e["gap"]] &&
  MatchQ[e["weights"],{{_Integer,_Integer}..}] && AllTrue[e["weights"],0<=First[#]<256 && Last[#]>0&] &&
  With[{s=combine[deltas[rows,e]]},First[s]>0 && Min[Rest[s]]>=0 &&
    s===Prepend[e["termGains"],e["widthGain"]]];
excluded[r_] := Sort[Lookup[r["exclusions"],"gap"]]==={1,2};
exclusionView[d_,r_,g_,term_,go_,inspect_] := Module[
  {e=SelectFirst[r["exclusions"],#["gap"]===g&,None],z,s,all=Values[d["cases"]],both,misses,cs,i},
  both=Select[all,excluded];
  misses=Select[all,#["rank"]===0&];
  cs=Select[misses,AnyTrue[#["exclusions"],Function[h,h["gap"]===g]]&];
  If[e===None,Return[Column[{
    title[Row[{r["code"],"     ·     Stride ",g}]],
    line[If[r["rank"]>0,"This search found a proof. The diagnostic only runs on enumeration misses.",
      "No exclusion was recorded for this stride. See Task for any later proof."]],
    line[Row[{"Exclusions at both strides   ",Length[both]," of ",Length[misses]," enumeration misses."}]],
    If[cs==={},hint["No saved exclusions at this stride."],
      Column[{hint["Inspect a machine with an exclusion at this stride"],Grid[Partition[jump[#,go]& /@ cs,UpTo[8]]]}]]
  },Spacings->1]]];
  z=deltas[r["rows"],e];s=combine[z];i=First[FirstPosition[events,term]]+1;
  Column[{
    title[Row[{r["code"],"     ·     Can any extra counts at stride ",g," work?"}]],
    line["Each row compares the start x with its image y after this stride. The changes below are measured from x to y. Select a count to inspect it, or click a start to follow the orbit."],
    viewport[table[{"Start x","Image y","Weight","Δ width","Δ count","Weight × Δ count"},
      Table[With[{u=v[[4,i]],x=First[v]},
        {Button[Style[ToString[x],teal,Bold],inspect[x],Appearance->"Frameless"],v[[2]],v[[3]],v[[4,1]],u,v[[3]] u}],
        {v,z}]],Length[z],180],
    table[{"Weighted totals","Width",mono[term],"Smallest of 29 counts","Negative counts"},
      {{"Sum of changes",Style[First[s],rust,Bold],s[[i]],Min[Rest[s]],Count[Rest[s],_?Negative]}}],
    note[Column[{Style[Row[{"Every allowed price gains at least ",First[s]," in this weighted sum."}],Bold,rust],
      line["Each price includes width. Adding any number of these counts can only increase or preserve the total gain. If the price never rose, the weighted sum would be at most zero."]}],apricot],
    line[If[excluded[r],"This argument excludes both strides, even beyond the larger budget.",
      "Only the selected stride is excluded by this witness."]],
    line[hint["This exclusion applies to the 29 nonnegative extra counts. It leaves other measurements, strides and proof strategies open."]]
  },Spacings->.86]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.22 files.",Bold,rust],
  line["Restore tasks.json, report.json and review.json in examples/d2/d222 and keep the Wolfram packages beside this notebook."],mono[path]}];
panel[d_,path_] := With[{cases=d["cases"],ids=Keys[d["cases"]],
    start=SelectFirst[Values[d["cases"]],#["rank"]>0&,First[Values[d["cases"]]]]["code"]},
  DynamicModule[{tab="Coverage",filter="all",code=start,key="Enumeration",input="1",n=8,j=0,g=1,term="zero"},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Coverage",
        Row[{hint["Task type"],SetterBar[Dynamic[filter],Join[{"all"->"All"},Normal[kinds],{"remaining"->"Gaps","review"->"Review"}]]},Spacer[10]],
        Row[{hint["Machine"],PopupMenu[Dynamic[code,(code=#;key="Enumeration";j=0)&],ids],
          Switch[tab,"Task",hint["Public source locations and proof attempts"],
            "Exclusions",Row[{hint["Stride"],SetterBar[Dynamic[g],{1,2}],hint["Count"],PopupMenu[Dynamic[term],events]},Spacer[9]],
            _,Row[{hint["Method"],PopupMenu[Dynamic[which[cases[code],key],(key=#)&],available[cases[code]]],
              hint["Start"],InputField[Dynamic[input,(input=#;j=0)&],String,FieldSize->12,ContinuousAction->False],
              Button["0",input="0";j=0],Button["1",input="1";j=0],Button["68",input="68";j=0]},Spacer[8]]]},Spacer[12]]],
          TrackedSymbols:>{tab,code}],
      Dynamic[If[MemberQ[{"Orbit","Read bits"},tab],
        Row[{hint["Ticks"],SetterBar[Dynamic[n,(n=#;j=Min[j,n])&],{8,16,32}],
          hint["Inspect"],Slider[Dynamic[j],{0,n,1},ImageSize->235],Dynamic[j]},Spacer[11]],""],TrackedSymbols:>{tab,n}],
      Dynamic[Module[{r=cases[code],x=seed[input],mode=which[cases[code],key]},
        Which[tab==="Coverage",summary[d,filter,(code=#;j=0;key="Enumeration";tab="Task")&],
          tab==="Task",taskView[d,r,(code=#;key="Enumeration";j=0)&,(tab=#)&],
          tab==="Exclusions",exclusionView[d,r,g,term,(code=#;j=0;key="Enumeration")&,
            (input=ToString[#];j=g;key="Width only";tab="Orbit")&],
          x===$Failed,Column[{note["Enter one to twelve decimal digits.",apricot]}],
          tab==="Orbit",orbitView[r,mode,x,n,j,(tab="Read bits")&],
          tab==="Read bits",bitView[r,mode,x,j]]
      ],TrackedSymbols:>{tab,filter,code,key,input,n,j,g,term}],
      Tooltip[hint["D2.22a    •    Local arithmetic and published proof results    •    No evolution run"],path]
    },Spacings->.74]]];
D222BaselineView[path_String:reportFile,manifest_String:tasksFile] := panel[D222BaselineData[path,manifest],path];
End[];
EndPackage[];
