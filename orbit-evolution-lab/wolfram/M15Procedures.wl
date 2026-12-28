(* Read-only display for a completed M15 comparison. The JSON is inert data. *)
BeginPackage["OrbitEvolutionLab`M15`"];
ReadM15::usage = "ReadM15[] loads and checks the saved M15 summary. ReadM15[path] takes a local JSON file.";
M15Review::usage = "M15Review[] compares four methods and explores recorded proof attempts. M15Review[path] opens a local summary.";
M15Reference::usage = "M15Reference[] reconstructs the two known examples for scanner 13814, separately from the experiment.";
Begin["`Private`"];

snapshot = ExpandFileName[FileNameJoin[{DirectoryName[ExpandFileName[$InputFileName]],
  "..", "examples", "m15", "procedures", "report.json"}]];
methods = {"evolution", "fresh_random", "directed_construction", "informed_deterministic"};
names = AssociationThread[methods, {"Evolution", "Fresh random", "Directed", "Informed"}];
seeds = Range[0, 7];

invalid[s_] := Failure["M15Snapshot", <|"MessageTemplate" -> s|>];
naturalQ[x_] := IntegerQ[x] && x >= 0;
validRecordsQ[records_, attempts_] := Module[{seen = <||>, at = 0},
  ListQ[records] && AllTrue[records, Function[r,
    AssociationQ[r] && r["id"] === 1 + Length[seen] &&
    IntegerQ[r["at"]] && at <= r["at"] <= attempts &&
    AllTrue[Lookup[r, {"kind", "program", "claim", "verdict", "evidence"}], StringQ] &&
    ListQ[r["parents"]] && AllTrue[r["parents"], IntegerQ[#] && KeyExistsQ[seen,#] &] &&
    (at = r["at"]; AssociateTo[seen, r["id"] -> True]; True)]]];
tallyQ[x_] := AssociationQ[x] && AllTrue[Values[x],naturalQ];
validRunQ[r_] := AssociationQ[r] && MemberQ[methods,r["method"]] && MemberQ[seeds,r["seed"]] &&
  NumberQ[r["cpu"]] && 0 < r["cpu"] <= 120 &&
  naturalQ[r["attempts"]] && naturalQ[r["checked"]] && StringQ[r["status"]] &&
  validRecordsQ[r["records"],r["attempts"]] &&
  Count[r["records"], _?(#["verdict"] === "checked" &)] === r["checked"] &&
  tallyQ[r["counts"]] && Total[Values[r["counts"]]] === r["attempts"] &&
  tallyQ[r["calls"]] && Total[Values[r["calls"]]] <= r["attempts"] &&
  naturalQ[r["distinct"]] && naturalQ[r["tables"]] && naturalQ[r["best"]] && r["best"]<Length[levelNames] &&
  SameQ[r["success"], r["status"] === "proved", AnyTrue[r["records"], #["verdict"] === "proved" &]] &&
  If[r["success"], AssociationQ[r["certificate"]] &&
      ListQ[r["certificate"]["reader"]] && validPricesQ[r["certificate"]["prices"]], r["certificate"]===Null];
pairedQ[runs_] := AllTrue[GatherBy[runs,#["seed"]&],
  Function[g, AllTrue[g,StringQ[#["probes"]]&] && Length[DeleteDuplicates[Lookup[g,"probes"]]]===1]];
auditsQ[runs_,audits_] := Module[{wins=Select[runs,#["method"]==="evolution" && #["success"]&],bySeed},
  If[!ListQ[audits] || Length[audits]=!=Length[wins],Return[False]];
  bySeed=Association[(#["seed"] -> #)& /@ wins];
  AllTrue[audits, Function[r,
    validRunQ[r] && r["method"]==="evolution" && KeyExistsQ[bySeed,r["seed"]] &&
    With[{w=bySeed[r["seed"]]},r["mask"]===w["certificate"]["reader"] &&
      r["probes"]===w["probes"] && (!r["success"] || r["certificate"]["reader"]=!=r["mask"])]]] &&
    DuplicateFreeQ[#["seed"]& /@ audits]];

validate[data_] := Which[
  !AssociationQ[data] || data["format"] =!= "oel.m15.v3" || data["methods"] =!= methods ||
    !TrueQ[data["budget"] == 4800], invalid["Expected the four methods and budget of oel.m15.v3."],
  !ListQ[data["runs"]] || Length[data["runs"]] =!= 32 || !AllTrue[data["runs"],validRunQ],
    invalid["Check the 32 slots, CPU and outcome totals, proof flags, price inequalities and record links."],
  !DuplicateFreeQ[Lookup[#,{"method","seed"}]& /@ data["runs"]],
    invalid["Each presentation must occur once per method."],
  !pairedQ[data["runs"]] || !auditsQ[data["runs"],data["audits"]],
    invalid["Check the matched observation streams and deletion runs for evolutionary wins."],
  True, data];

ReadM15[path_:Automatic] := Module[{file = Replace[path, Automatic -> snapshot], text, rules},
  If[!StringQ[file] || !TrueQ[Quiet[Check[FileType[file] === File && FileByteCount[file] <= 2^24,False]]],
    Return[invalid["Could not open a local file of at most 16 MiB. Check the location of report.json."]]];
  text = Quiet[Check[ReadString[File[file]],$Failed]];
  If[!StringQ[text], Return[invalid["Could not read report.json."]]];
  (* RawJSON alone silently discards duplicate keys. *)
  rules = Quiet[Check[ImportString[text,"JSON"],$Failed]];
  If[rules === $Failed || !FreeQ[rules,r:{__Rule} /; !DuplicateFreeQ[First /@ r]],
    Return[invalid["Malformed JSON or duplicate object key."]]];
  validate[Quiet[Check[ImportString[text,"RawJSON"],$Failed]]]];

ink = RGBColor["#19364B"]; muted = RGBColor["#48657A"]; teal = RGBColor["#006F6D"];
amber = RGBColor["#964206"]; wash = RGBColor["#E9F4F3"]; warm = RGBColor["#FCEBD9"];
label[s_] := Style[s,12,muted];
title[s_] := Style[s,15,Bold,ink];
prose[s_,w_:700] := Pane[Style[s,13,ink],w];
frame[c_] := Framed[Column[c,Spacings->1],FrameMargins->15,FrameStyle->RGBColor["#D4E2E6"],Background->White];
secs[n_] := NumberForm[N[n],{6,2},NumberPadding->{"","0"}];
metric[r_,"proof"] := If[r["success"],"Yes","–"];
metric[r_,"cpu"] := secs[r["cpu"]];
metric[r_,key_] := r[key];
grid[slots_,key_,active_,jump_] := Grid[
  Prepend[Table[
    Join[{Style[names[m],12,Bold,ink]},
      Table[With[{r = slots[m][s], picked = active === {m,s}, k = m, p = s},
        Button[Style[metric[r,key],11,If[picked, Bold, Plain], If[r["success"],teal,ink]],
          jump[k,p], Background->Which[picked,warm,r["success"],wash,True,White], ImageSize->{65,26}]],
        {s,seeds}],
      {Style[Count[Values[slots[m]], _?(TrueQ[#["success"]]&)],13,Bold,teal]}], {m,methods}],
    label /@ Join[{"Method"},seeds,{"Proofs"}]], Spacings->{.45,.4},Alignment->Center];

recordText[r_] := Column[{
  Row[{title[Row[{"#",r["id"],"   ",r["kind"]}]],
    Style[r["verdict"],13,Bold,Switch[r["verdict"],"proved",teal,"rejected",amber,_,muted]]},Spacer[12]],
  label["Program"], Pane[Style[r["program"],12,ink,FontFamily->"Menlo"], {325,UpTo[90]},Scrollbars->Automatic],
  label["Claim"], prose[r["claim"],325],
  label["Evidence"], prose[r["evidence"],325]},Spacings->.4];
links[{},_] := label["None"];
links[ids_,go_] := Grid[Partition[Table[With[{j = i}, Button[Row[{"#",j}],go[j]]],{i,ids}],UpTo[7]]];
archive[{},___] := prose["No highlights saved for this slot."];
archive[records_,index_,follow_,go_] := Module[{r=records[[index]], prior, later, next},
  prior = Select[Take[records,index-1],MemberQ[r["parents"],#["id"]]&];
  later = If[TrueQ[follow], Select[Drop[records,index],MemberQ[#["parents"],r["id"]]&], {}];
  next = If[later =!= {},First[later],If[prior =!= {},Last[prior],None]];
  Column[{
    Row[{label["Earlier premises"],links[r["parents"],go]},Spacer[10]],
    If[follow,Row[{label["Later uses"],links[#["id"]& /@ later,go]},Spacer[10]],Nothing],
    Grid[{ {label["Selected record"],label[Which[later =!= {},"First subsequent use",prior =!= {},"Most recent premise",True,""]] },
      {recordText[r],If[next === None,prose["No linked record in this view.",325],recordText[next]]}},
      Alignment->{Left,Top},Spacings->{2,.55}]
    },Spacings->.7]];

levelNames = {"No gain", "Sample gain", "Exact gain", "Exact gain and motion", "Sample region", "Sample table", "Verified proof"};
distribution[r_] := Module[{out=Reverse[SortBy[Normal[r["counts"]], Last]],calls=r["calls"],total=Max[1,r["attempts"]]},
  Column[{
    label[Row[{r["distinct"]," distinct comparisons   ·   ",r["tables"]," candidate tables   ·   Level ",r["best"],"  ",levelNames[[r["best"]+1]]}]],
    label[Row[{"Archived helper calls    Gain  ",Lookup[calls,"gain",0],"    Motion  ",Lookup[calls,"motion",0]}]],
    Grid[Prepend[Map[Function[entry,With[{x=Last[entry]/total},
      {Style[First[entry],12,ink],Last[entry],Row[{NumberForm[N[100 x],{4,1}],"%"}],
       Graphics[{{wash,Rectangle[{0,0},{1,1}]},{teal,Rectangle[{0,0},{x,1}]}},
         PlotRange->{{0,1},{0,1}},AspectRatio->Full,ImagePadding->0,ImageSize->{195,10}]}]],out],
      label /@ {"Outcome","Attempts","Share",""}],Alignment->{{Left,Right,Right,Left},Center},Spacings->{1.5,.3}]
  },Spacings->.6]];

runView[r_] := With[{records = r["records"], n = Length[r["records"]]},
  DynamicModule[{index = 1, follow = False},
    Column[{
      Row[{title[names[r["method"]]],label[Row[{"Presentation ",r["seed"]}]],
        Style[If[r["success"],"Complete proof","No complete proof"],13,Bold,If[r["success"],teal,amber]],
        label[r["status"]]},Spacer[14]],
      Row[{label[Row[{secs[r["cpu"]]," CPU s"}]],label[Row[{r["attempts"]," attempts"}]],
        label[Row[{r["checked"]," intermediate claims checked"}]]},Spacer[14]],
      OpenerView[{"Attempt outcomes and calls to earlier helpers",distribution[r]}],
      If[r["success"],OpenerView[{"Check the 120 signed inequalities",priceView[r["certificate"]["prices"]]}],Nothing],
      If[n > 0, Row[{
        Button["First",index=1],Button["Previous",index=Max[1,index-1]],
        If[n>1,Slider[Dynamic[index],{1,n,1},ImageSize->114],Nothing],
        Button["Next",index=Min[n,index+1]],Button["Last",index=n],
        Dynamic[label[Row[{"Highlight ",index," / ",n,"   ·   ",If[records[[index]]["at"]===0,"Setup",Row[{"Proposal ",records[[index]]["at"]}]]}]],TrackedSymbols:>{index}],
        Checkbox[Dynamic[follow]],label["Reveal later uses"]},Spacer[7]],Nothing],
      Dynamic[archive[records,index,follow,
          Function[id,index=First[FirstPosition[(#["id"]& /@ records),id]]]],
        TrackedSymbols:>{index,follow}]
    },Spacings->.8]]];

slotView[r_,None] := runView[r];
slotView[r_,audit_Association] := Column[{
  runView[r],
  OpenerView[{Style["Deletion run for this presentation",13,Bold,ink],
    Column[{
      prose[Row[{"Excluded reader    ",ToString[audit["mask"],InputForm]}]],
      prose[If[audit["success"],Row[{"The rerun closed the goal with reader    ",
        ToString[audit["certificate"]["reader"],InputForm]}],
        "The rerun did not close the goal. A miss does not establish that the reader was necessary."]],
      runView[audit]},Spacings->.8]}]},Spacings->.8];
comparison[err_Failure] := Style[err["MessageTemplate"],13,amber];
(* Avoid sending the full raw transition logs into every dynamic selector. *)
compact[r_] := If[r["success"],
    Join[r,<|"certificate"->KeyTake[r["certificate"],{"prices","reader"}]|>],r];
comparison[d_Association] := With[{runs=d["runs"], audits=compact /@ d["audits"],
    slots=GroupBy[compact /@ d["runs"],#["method"]&,
    Function[group,Association[(#["seed"] -> #)& /@ group]]]},
  DynamicModule[{m=First[methods],s=0,key="proof"},
    Column[{
      Row[{title[Row[{Count[Lookup[runs,"success"],True]," / 32 complete proofs"}]],
        label[Row[{secs[Total[Lookup[runs,"cpu"]]]," CPU s across primary slots"}]]},Spacer[25]],
      label[Row[{Length[audits]," deletion runs     ·     ",secs[Total[#["cpu"]& /@ Join[runs,audits]]],
        " of 4,800 CPU s including deletion runs"}]],
      prose["Each column repeats the same problem with different names and samples. Click a cell to inspect its saved highlights. Intermediate checks guide search but earn no wins."],
      SetterBar[Dynamic[key],{"proof"->"Complete proof","cpu"->"CPU seconds",
        "attempts"->"Attempts","checked"->"Checked claims"}],
      Dynamic[grid[slots,key,{m,s},Function[{method,presentation},m=method;s=presentation]],
        TrackedSymbols:>{m,s,key}],
      Dynamic[slotView[slots[m][s],SelectFirst[audits,#["method"]===m && #["seed"]===s&,None]],
        TrackedSymbols:>{m,s}]
    },Spacings->.9]]];

M15Review[path_:Automatic] := DynamicModule[{reload=0},frame[{
  Row[{title["M15    |    Proof history   P"],Button["Reload snapshot",reload++,Method->"Queued"]},Spacer[24]],
  Dynamic[reload;comparison[ReadM15[path]],TrackedSymbols:>{reload},SynchronousUpdating->False]}]];

(* The scanner is shared by the offline price audit and two public examples. *)
rows = Partition[QuotientRemainder[#,2]& /@ Reverse[IntegerDigits[13814,6,6]],2];
states = {"A","B","C"};
baseDigits = {29,10,23,9,20,27};
vDigits = {23,9,21,26,29,11};
wDigits = {15,21,27,29,11,23};
initial = {0,1,0,1,1,1};
width[n_] := If[n==0,0,IntegerLength[n,2]];
scan[{i_,u_}] := Module[{q=initial[[i+1]],next,old,b},
  Table[old=q; b=BitGet[u,j]; next=rows[[1+q,1+b]]; q=First[next];
    {j,states[[old+1]],b,states[[q+1]],Last[next]}, {j,0,width[u]+1}]];
advance[p_] := {Mod[First[p]+1,6],FromDigits[Reverse[Rest[scan[p][[All,5]]]],2]};
counter[{i_,u_}] := Module[{q=Mod[i,2],total=0},
  Do[If[BitGet[u,j]==1,q=1-q,total+=q;q=1],{j,0,width[u]-1}];total];
mark[{i_,u_}] := Module[{j=Mod[i+1,2]},While[BitGet[u,j]==1,j+=2];j];
(* Rebuild the admissible moves from the reference word. Keep the signed
   change separate from the residue used for the next lookup. *)
priceMove[{d_,i_,r_,g_}] := Module[{bits,q,delta,nextGap},
  bits=Flatten[Reverse[IntegerDigits[#,2,5]]& /@ wDigits[[{i+1,1+Mod[i+3,6]}]]];
  q=Fold[rows[[#1+1,#2+1,1]]&,initial[[1+i]],Take[bits,r]];
  If[g==1,q=3-q];
  delta=If[q==2,-1,1];
  nextGap=Which[delta<0,0,d==1,g,True,1-g];
  {{d,Mod[i+1,6],Mod[r+delta,10],nextGap},delta}];
priceEdges = Map[Function[key,Prepend[priceMove[key],key]],
    Select[Tuples[{Range[0,1],Range[0,5],Range[0,9],Range[0,1]}],OddQ[#[[2]]+#[[3]]]&]];
offset[{d_,i_,r_,g_}] := 1 + g + 2 (r + 10 (i + 6 d));
slack[prices_,{a_,b_,delta_}] := prices[[offset[a]]] - prices[[offset[b]]] - delta;
validPricesQ[v_] := ListQ[v] && Length[v]===240 && AllTrue[v,IntegerQ[#] && 0<=#<65536&] &&
  Length[priceEdges]===120 && AllTrue[priceEdges,slack[v,#]>=0&];
priceRow[p_,edge_] := Module[{a=First[edge],b=edge[[2]],delta=Last[edge]},
  Column[{
    Grid[Prepend[Table[Join[{If[k===a,"Before","After"]},k,{p[[offset[k]]]}],{k,{a,b}}],
      label /@ {"","Climb bit","Phase","Height mod 10","Gap","Price"}],
      Background->{None,{1->wash}},Spacings->{1.5,.35}],
    Style[Row[{"Height change   ",If[delta==1,"+1","−1"],"     ·     Price before − price after − height change = ",slack[p,edge]}],12,Bold,teal]
  },Spacings->.6]];
priceView[p_] := DynamicModule[{j=1},
  Column[{
    prose["Wolfram checked all 120 allowed transitions. The height plus its price cannot increase. Only the table index wraps around at ten. The Lean proof handles the remaining steps of the argument."],
    Row[{label["Row"],Slider[Dynamic[j],{1,120,1},ImageSize->220],Dynamic[j,TrackedSymbols:>{j}]},Spacer[10]],
    Dynamic[priceRow[p,priceEdges[[j]]], TrackedSymbols:>{j}]
  },Spacings->.6]];

events[seed_] := Module[{t=0, p, fixed, act="Base", count=0, out={}, rem, phase, target},
  p={First[FirstPosition[baseDigits, Mod[seed,32]]]-1,Quotient[seed,32]};
  fixed=p; target=If[seed==159485,2,3];
  While[t<=22,
    If[act=!=None,AppendTo[out,{t,act,p,fixed}]];
    If[count>=target,Break[]];
    phase=First[p];rem=Mod[Last[p],32];
    Which[
      rem==vDigits[[1+phase]],act="V";count++;p={Mod[phase+2,6],Quotient[Last[p],32]},
      rem==wDigits[[1+phase]],act="W";count++;p={Mod[phase+3,6],Quotient[Last[p],32]},
      True,act=None;t++;p=advance[p];fixed=advance[fixed]]];
  out];
diagram[p_] := Module[{u=Last[p], pos=mark[p], size=width[Last[p]]},
  Grid[Table[{label[{"Cell","Bit"}[[r]]]} ~Join~
    Table[Item[Style[If[r==1,j,BitGet[u,j]],11,If[j==pos,Bold,Plain],
          Which[j==pos,amber,j>=size,muted,True,ink]],
        Background->Which[j==pos,warm,j>=size,RGBColor["#E1EBF1"],True,wash]],
      {j,0,Max[size+1,pos]}],{r,1,2}],Spacings->{.65,.3},Alignment->Center]];
ruleView[] := Column[{
  prose["Read each bit from the low end. The row determines the next state and one emitted bit. Discard the first emission. Two high zeros suffice to flush these rows."],
  Grid[Prepend[Flatten[Table[With[{entry=rows[[q,b+1]]},
    {states[[q]],b,states[[First[entry]+1]],Last[entry]}],{q,1,3},{b,0,1}],1],
    label /@ {"State","Input","Next","Emitted"}],Spacings->{2,.45},Background->{None,{1->wash}}],
  Grid[{{label["Phase"],Sequence@@Range[0,5]},
    {label["Start"],Sequence@@states[[initial+1]]},
    {label["Base"],Sequence@@baseDigits},{label["V"],Sequence@@vDigits},
    {label["W"],Sequence@@wDigits}},Spacings->{2,.45},Background->{None,{1->wash}}]
  },Spacings->.7];
wireView[p_] := Column[{
  prose[Row[{"Starting with phase ",First[p]," and word ",Last[p],", one tick would give phase ",
    First[advance[p]]," and word ",Last[advance[p]],". The highlighted rows read high padding."}]],
  Pane[Grid[Prepend[Map[Function[x,ReplacePart[x,5->If[First[x]==0,Row[{Last[x],"  dropped"}],Last[x]]]],scan[p]],
    label /@ {"Cell","State","Input bit","Next","Output bit"}],
    Spacings->{1.8,.35},Background->{None,{1->wash,(width[Last[p]]+2)->warm,(width[Last[p]]+3)->warm}}],
    {580,UpTo[248]},Scrollbars->Automatic]
  },Spacings->.65];
referencePanel[seed_,event_,cut_,tab_] := Module[{ev=events[seed],j,rec,p},
  j=Min[event,Length[ev]]; rec=ev[[j]]; p=rec[[cut]];
  Column[{
    Grid[Prepend[Table[With[{r=e[[cut]]},
      {e[[1]],e[[2]],First[r],Last[r],width[Last[r]],counter[r],mark[r]}],{e,ev}],
      label /@ {"Tick","Event","Phase","Remainder","Bits","Defect","Mark"}],
      Alignment->Center,Spacings->{1.4,.45},Background->{None,{1->wash,(1+j)->warm}}],
    Switch[tab,"O",Column[{
      prose[If[cut==3,
        "Move past every identified block. V advances the phase by two and W by three. Each removal takes zero ticks.",
        "Keep the cut immediately above the base. The event column still shows when the moving cut could advance. No further blocks leave this copy."]],
      diagram[p],
      prose["Cells run low to high. Orange marks the first zero where phase plus cell is odd. Blue cells are high padding. The defect counter stops at the last real one."],
      Style[If[seed==159485,"The moving cut spends one defect on V and none on W, all at tick zero.",
        "The moving cut goes from 12 bits to 13 after three removals. This defeats strict width descent."],12,Bold,teal]
      },Spacings->.8],"G",ruleView[],"B",wireView[p]]
  },Spacings->.9]];
M15Reference[] := DynamicModule[{show=False,seed=159485,event=1,cut=3,tab="O"},
  frame[{
    Row[{title["Reference examples    |    13814"],Checkbox[Dynamic[show]],label["Reveal reference"]},Spacer[14]],
    Dynamic[If[!show,prose["These examples illustrate the known argument. They are separate from the recorded attempts."],
      Column[{
        Row[{label["Input"],SetterBar[Dynamic[seed, (seed=#;event=1)&],{159485,73737}],
          SetterBar[Dynamic[cut],{3->"Move cut",4->"Keep cut fixed"}]},Spacer[14]],
        Row[{label["Event"],SetterBar[Dynamic[event],Range[If[seed==159485,3,4]]],
          SetterBar[Dynamic[tab],{"O"->"O   Orbit","G"->"G   Scanner rows","B"->"B   Bit wires"}]},Spacer[14]],
        Dynamic[referencePanel[seed,event,cut,tab],TrackedSymbols:>{seed,event,cut,tab}]
      },Spacings->1]],TrackedSymbols:>{show,seed}]}]];
End[];
EndPackage[];
