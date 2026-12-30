(* D2.14. The notebook reads a saved derivation as data. It never evaluates
   a name, a formula or Lean text taken from the report. *)
BeginPackage["OrbitEvolutionLab`D214Rediscovery`"];
D214RediscoveryData::usage="D214RediscoveryData[] checks the saved D2.14 report and replays the local counterexamples. Supply a file path to check a copy.";
D214RediscoveryView::usage="D214RediscoveryView[] explores the proposed hypotheses, proof dependencies and two applications of the recovered implication.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D213Ingredients.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d214","report.json"}]];
readerQ=OrbitEvolutionLab`D213Ingredients`Private`readerQ;
readerTable=OrbitEvolutionLab`D213Ingredients`Private`readerTable;
digitTable=OrbitEvolutionLab`D213Ingredients`Private`digitTable;
ledger=OrbitEvolutionLab`D213Ingredients`Private`ledger;
price=OrbitEvolutionLab`D213Ingredients`Private`price;
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
seedValue=OrbitEvolutionLab`D28Clocks`Private`seedValue;
short=OrbitEvolutionLab`D28Clocks`Private`short;
digest=OrbitEvolutionLab`D28Clocks`Private`digest;
table=OrbitEvolutionLab`D24Evolution`Private`table;
title=OrbitEvolutionLab`D24Evolution`Private`title;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
note=OrbitEvolutionLab`D24Evolution`Private`note;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;

(* f is the charge for the low bit and t the price of the remaining word.
   At zero the price is the terminal charge, with no bit to combine. *)
ops=<|"fee"->"f","tail"->"t","min"->"min(f, t)","max"->"max(f, t)","mul"->"f × t","add"->"f + t"|>;
bounds=<|"id"->"n","succ"->"n + 1","linear"->"2 n + 1","square"->"n² + 1","pow2"->"2ⁿ"|>;
indices=<|"i"->"i","g"->"g","i+g"->"i + g","i%g"->"i mod g","i*2"->"2 i","i*g"->"i × g"|>;
guards={"any","positive"};
relations=<|"any"->"Any pair","ge"->"new ≥ old","le"->"new ≤ old","eq"->"new = old","lt"->"new < old"|>;
removals=<|"add"->"Add charges","pow2"->"Use the bound 2ⁿ","i*g"->"Sample at multiples of g",
  "down"->"Bound a nonincreasing sequence","image"->"Bound a function of bounded naturals",
  "smaller"->"Pass a bound to smaller values","pigeon"->"Use the pigeonhole principle",
  "pull"->"Lift a repetition from a subsequence"|>;
combine[op_,f_,t_] := Switch[op,"fee",f,"tail",t,"min",Min[f,t],"max",Max[f,t],"mul",f t,"add",f+t];
bound[b_,n_] := Switch[b,"id",n,"succ",n+1,"linear",2 n+1,"square",n^2+1,"pow2",2^n];
time[k_,i_,g_] := Switch[k,"i",i,"g",g,"i+g",i+g,"i%g",If[g===0,i,Mod[i,g]],"i*2",2 i,"i*g",i g];
guardQ[guard_,n_] := n>=If[guard==="positive",1,0];
foldWitnessQ[r_] := With[{w=r["counterexample"],b=r["envelope"]},
  (* For fixed t, the largest x admitted by the tail is 2 B(t) - 1. *)
  If[w===Null,
    And@@Flatten[Table[bound[b,t]>0 && Min[31,2 bound[b,t]-1]<bound[b,combine[r["op"],f,t]],
      {t,0,6},{f,If[r["guard"]==="positive",1,0],4}]],
    AssociationQ[w] && With[{x=w["x"],t=w["tail"],f=w["fee"]},
    VectorQ[{x,t,f},IntegerQ] && 0<=x<=31 && 0<=t<=6 && guardQ[r["guard"],f] && f<=4 &&
    If[x===0,0>=bound[b,t],
      Quotient[x,2]<bound[b,t] && x>=bound[b,combine[r["op"],f,t]]]]]];
timeFails[k_,i_,g_,kind_] := With[{delta=time[k,i+1,g]-time[k,i,g]},If[kind==="collision",delta<=0,delta=!=g]];
timeWitnessQ[r_,kind_] := With[{w=r[kind],k=r["index"]},
  If[w===Null,FreeQ[Table[timeFails[k,i,g,kind],{i,0,5},{g,If[r["guard"]==="positive",1,0],4}],True],
    AssociationQ[w] && With[{i=w["i"],g=w["g"]},
      IntegerQ[i] && 0<=i<=5 && IntegerQ[g] && g<=4 && guardQ[r["guard"],g] && timeFails[k,i,g,kind]]]];
allows[k_,new_,old_] := Switch[k,"any",True,"ge",new>=old,"le",new<=old,"eq",new===old,"lt",new<old];
pairs[k_] := Select[Tuples[Range[0,3],2],allows[k,First[#],Last[#]]&];
relationQ[r_] := With[{w=r["counterexample"],ps=pairs[r["relation"]]},
  r["permitted"]===Length[ps] && If[w===Null,AllTrue[ps,First[#]<=Last[#]&],
    AssociationQ[w] && MemberQ[ps,{w["new"],w["old"]}] && w["new"]>w["old"]]];
stepsQ[ss_] := MatchQ[ss,{__Association}] && Lookup[ss,"id"]===Range[Length[ss]] &&
  AllTrue[ss,Function[s,StringQ[s["rule"]] && StringQ[s["fact"]] && ListQ[s["uses"]] &&
    AllTrue[s["uses"],IntegerQ[#] && 0<#<s["id"]&]]];
casesQ[cs_] := MatchQ[cs,{_Association,_Association}] && Lookup[cs,"code"]==={23649,315} &&
  Lookup[cs,"gap"]==={1,2} && AllTrue[cs,#["rows"]===decode[#["code"]] &&
    readerQ[#["reader"]] && #["gap"]===#["reader"]["gap"] && IntegerQ[#["credits"]] && #["credits"]>0&];

(* Each matrix cell links to one saved example. A failure of induction
   rejects that proof step. It need not be a counterexample on a scanner. *)
jump[label_,arg_,go_,color_:teal] := Button[Style[label,Bold,color],go[arg],Appearance->"Frameless"];
foldCard[r_] := With[{w=r["counterexample"],b=r["envelope"],op=r["op"]},
  Column[{
    Row[{hint["New price"],mono[ops[op]],hint["Charge"],If[r["guard"]==="any","f ≥ 0","f ≥ 1"],
      hint["Bound B(n)"],mono[bounds[b]]},Spacer[14]],
    If[w===Null,note["This choice survived the finite tests. A positive charge makes the new bound at least twice the old one. The Proof tab follows the general argument.",mint],
      With[{x=w["x"],t=w["tail"],f=w["fee"]},
        If[x===0,note[Row[{"At zero the terminal price can be ",t,". The required inequality  0 < ",bound[b,t],"  fails."}],apricot],
          With[{p=combine[op,f,t]},
            Column[{
              Row[{"x = ",x,"      f = ",f,"      t = ",t,"      New price = ",p}],
              note[Row[{"The tail fits     ",Quotient[x,2]," < ",bound[b,t],
                "          The whole input fails     ",x," ≥ ",bound[b,p]}],apricot]
            }]]]]]
  },Spacings->.6]];
foldView[fs_,sel_,pick_] := Module[{cell},
  cell[op_,guard_,b_] := With[{j=First[FirstPosition[fs,r_Association /;
      r["op"]===op && r["guard"]===guard && r["envelope"]===b]]},
    With[{w=fs[[j]]["counterexample"]},
      jump[Row[{If[j===sel,"▸ ",""],If[w===Null,"Pass",w["x"]]}],j,pick,If[w===Null,teal,rust]]]];
  Column[{
    title["Which price could bound every input?"],
    line["Try to prove x < B(price) one bit at a time. The low bit costs f. The remaining integer ⌊x/2⌋ has price t. Each column chooses a bound B(n) and each row combines f and t."],
    table[Join[{"New price","Charge"},Values[bounds]],
      Flatten[Table[Join[{mono[ops[op]],If[g==="any","f ≥ 0","f ≥ 1"]},cell[op,g,#]& /@ Keys[bounds]],
        {op,Keys[ops]},{g,guards}],1],Center],
    line[hint["Choose a number to inspect the failing input x. Zero tests the empty word. Pass means the finite tests found no failure."]],
    foldCard[fs[[sel]]]
  },Spacings->.68]];
timeCard[r_,kind_] := With[{w=r[kind],k=r["index"]},
  Column[{
    Row[{hint["Time T(i)"],mono[indices[k]],hint["Stride"],If[r["guard"]==="any","g ≥ 0","g ≥ 1"],
      hint["Test"],If[kind==="collision","T(i + 1) > T(i)","T(i + 1) = T(i) + g"]},Spacer[13]],
    If[w===Null,note[If[r["collision"]===Null && r["alignment"]===Null,
      "Both tests passed. With g positive, i × g advances by exactly g and each new time is later.",
      "This test passed. Inspect the other test in the same column group to see why the choice failed."],mint],
      With[{i=w["i"],g=w["g"]},With[{a=time[k,i,g],b=time[k,i+1,g]},
        note[Row[{"i = ",i,"     g = ",g,"          T(i) = ",a,"     T(i + 1) = ",b,"          ",
          If[kind==="collision","Time did not advance.",Row[{"Expected ",a+g," at the next sample."}]]}],apricot]]]]
  },Spacings->.65]];
timeView[ts_,sel_,pick_] := Module[{cell},
  cell[k_,g_,kind_] := With[{j=First[FirstPosition[ts,r_Association /; r["index"]===k && r["guard"]===g]]},
    With[{w=ts[[j]][kind]},
      jump[Row[{If[sel==={j,kind},"▸ ",""],If[w===Null,"Pass",Row[{w["i"],", ",w["g"]}]]}],
        {j,kind},pick,If[w===Null,teal,rust]]]];
  Column[{
    title["When should the proof sample the orbit?"],
    line["A comparison covers exactly g ticks. To get a repetition we need equal values at distinct times. Test the sampling rule T(i) for both requirements."],
    table[{"Time T(i)","Later?   g ≥ 0","+ g?   g ≥ 0","Later?   g ≥ 1","+ g?   g ≥ 1"},
      Table[Prepend[Flatten[Table[cell[k,g,test],{g,guards},{test,{"collision","alignment"}}]],mono[indices[k]]],
        {k,Keys[indices]}],Center],
    line[hint["Choose a failing pair i, g or inspect a Pass. The first two tests allow a zero stride. In Lean, i mod 0 equals i."]],
    timeCard[ts[[First[sel]]],Last[sel]],
    line["If g = 0, sampling i × g gives the same time again. If g = 2, sampling every tick takes steps of one, so the given comparison does not connect successive samples."]
  },Spacings->.85]];

(* The proof needs only times i*g. Intervening prices are shown to explain
   why a one-tick rise does not contradict the supplied comparison. *)
horizon=12;
orbit[c_,x_] := With[{xs=NestList[tick[c["rows"],#]&,x,horizon]},
  MapIndexed[{First[#2]-1,#1,price[c["reader"],#1]}&,xs]];
samples[tr_,g_] := tr[[1;;-1;;g]];
repeatNote[ss_] := Module[{seen=<||>},
  Do[With[{x=row[[2]],k=First[row]},
    If[KeyExistsQ[seen,x],Return[Row[{"The value ",short[x]," repeats at sampled ticks ",seen[x]," and ",k,"."}],Module]];
    seen[x]=k],{row,ss}];
  "No sampled value has repeated yet in this view."];
pricePlot[tr_,g_,k_] := Module[{pts=tr[[All,{1,3}]],ss=samples[tr,g][[All,{1,3}]],lo,hi},
  {lo,hi}=MinMax[pts[[All,2]]];
  Graphics[{
    {GrayLevel[.65],AbsoluteThickness[1.7],Line[pts]},
    {teal,AbsoluteThickness[2.4],Line[ss]},
    Table[With[{j=v[[1]],p=v[[3]],x=v[[2]]},
      {If[Divisible[j,g],teal,rust],AbsolutePointSize[8],
        Tooltip[Point[{j,p}],Row[{"Tick ",j,"    x = ",x,"    Price ",p}]]}],{v,tr}],
    {navy,AbsolutePointSize[15],Point[pts[[1+k]]],White,AbsolutePointSize[7],Point[pts[[1+k]]]}
  },Frame->{{True,False},{True,False}},FrameStyle->GrayLevel[.65],LabelStyle->Directive[navy,11],
    FrameTicks->{{If[hi-lo<=8,Range[lo,hi],Automatic],None},{Range[0,horizon],None}},
    PlotRange->{{-.35,horizon+.35},{lo-.45,hi+.45}},ImagePadding->{{40,12},{24,10}},
    AspectRatio->.2,ImageSize->735]];
sampleRow[{k_,x_,p_}] := {k,short[x],Length[bits[x]],p};
exampleView[c_,x_,k_,pick_] := Module[{tr,ss,a=c["reader"],g=c["gap"],y,p,fee,first,ok},
  If[x===$Failed,Return[note["Enter a decimal integer from 0 through 2^256 − 1 and press Return.",apricot]]];
  tr=orbit[c,x];ss=samples[tr,g];{y,p}=tr[[k+1,{2,3}]];first=tr[[1,3]];fee=Last[ledger[a,y]][[4]];
  ok=Max[Differences[ss[[All,3]]]]<=0 && AllTrue[ss,#[[2]]<2^#[[3]]&];
  Column[{
    title[Row[{"Price by tick      •      Scanner ",c["code"],"      •      g = ",g}]],
    Row[{Style["●  Sampled price",teal,Bold],If[g===1,hint["Every tick is sampled."],
      Style["●  Intervening price",rust]],hint["The ring marks the selected tick."]},Spacer[19]],
    pricePlot[tr,g,k],
    Row[Prepend[Table[With[{j=i},If[j===k,Style[j,navy,Bold],
      jump[j,j,pick,If[Divisible[j,g],teal,rust]]]],{i,0,horizon}],hint["Choose tick"]],Spacer[18]],
    table[{"Sample tick","Value","Bits","Price","Tick + g","Value","Bits","Price"},
      With[{i=Min[Quotient[k,g] g,horizon-g]},
        {Join[sampleRow[tr[[1+i]]],sampleRow[tr[[1+i+g]]]]}],Center],
    If[ok,note[Column[{Row[{"Every displayed sample satisfies  x < 2^price ≤ 2^",first,"."}],repeatNote[ss]}],mint],
      note["This trace violates the sampled bound. Check the supplied reader.",apricot]],
    title[Row[{"Tick ",k,"      •      Value ",short[y],"      •      Price ",p}]],
    Row[{hint["Bit charges"],p-fee,hint["End fee"],fee,
      hint[If[Divisible[k,g],"Sampled by the proof.","Between samples. This price can exceed the initial price."]]},Spacer[10]],
    OpenerView[{"Inspect the low bits, scanner and charges at this tick",
      Column[{line["The scanner drops its first emission and flushes with two zeros. The reader charges for the canonical bits, then pays its end fee. Zero has no bits."],
        Pane[digitTable[c["rows"],a,y],ImageSize->{745,UpTo[240]},Scrollbars->Automatic],
        readerTable[a]}]}],
    line[hint["The two readers come from M14. The general argument is independent of these tables. The displayed values are a local calculation."]]
  },Spacings->.62]];

tabs={"Overview","Bit price","Sampling","Comparison","Proof","Examples"};
overview[s_,cs_,go_,demo_] := With[{a=s["chosen"]},
  Column[{
    title["Can a price explain why a value must repeat?"],
    line["The designers supplied a low-bit reader, the tests for an input bound and a nonincreasing price, induction and elementary proof rules. They asked for equal values at two distinct times and withheld the existing argument."],
    table[{"Supplied choices","Selected for the proof","Inspect"},
      {{"Combine a bit charge f with the remaining price t",mono[ops[a["op"]]],jump["Bit price","Bit price",go]},
       {"Allow zero charges or require positive charges","f ≥ 1",""},
       {"Choose an upper bound B(n) on the input",mono[bounds[a["envelope"]]],""},
       {"Build a sample time from i and the stride g",mono[indices[a["index"]]],jump["Sampling","Sampling",go]},
       {"Allow g = 0 or require a positive stride","g ≥ 1",""},
       {"Compare prices separated by g ticks","P(x(t + g)) ≤ P(x(t))",jump["Comparison","Comparison",go]}}],
    note["Write x(t) for the value at tick t. At ticks 0, g, 2g, … the price never exceeds its initial value. Every sampled integer is smaller than 2 raised to that initial price. Infinitely many distinct times and finitely many possible values force a repetition.",mint],
    title["Apply the general implication to two familiar readers"],
    table[{"Scanner","Stride g","Reader states","Credit rows","Inspect a trace"},
      Table[With[{code=c["code"]},{code,c["gap"],Length[c["reader"]["end"]],c["credits"],
        jump[If[code===315,"A one-tick price rise","A growing value"],code,demo]}],{c,cs}],Center],
    line["The M14 examples enter after the general proof. A separate scanner check uses a table of credits to establish the price comparison for every input."],
    line[hint["D2.14 tests whether the lab can reconstruct a known argument. The examples are supplied applications."]]
  },Spacings->.82]];
comparisonView[s_,go_] := With[{k=s["chosen"]["relation"]},
  Column[{
    title["How much must the price change?"],
    line["Try all 16 pairs of old and new prices from 0 through 3. The lab asks which comparisons exclude every rise. Among the survivors it prefers the one that allows the most pairs."],
    table[{"Comparison","Allowed pairs","Example rise","Decision"},
      Table[With[{r=a["relation"],w=a["counterexample"]},
        {mono[relations[r]],a["permitted"],If[w===Null,"—",Style[Row[{w["old"]," → ",w["new"]}],rust]],
          Which[r===k,Style["Selected",Bold,teal],w===Null,"More restrictive",True,"Permits a rise"]}],
        {a,s["relations"]}],Center],
    note["Requiring a strict decrease would rule out equal prices on a cycle. Allowing equality lets the argument cover fixed points and repeated values.",mint],
    Row[{Button["Follow the proof",go[]],hint["A repeated price alone cannot establish a repeated value."]},Spacer[10]],
    title["Which ingredients did this proof search need?"],
    table[{"Removed","Role","Proof found?"},
      Table[{mono[a["remove"]],removals[a["remove"]],If[a["proved"],"Yes","No"]},{a,s["ablations"]}]],
    line[hint["Each row removes one option or rule. A failed search only concerns the supplied proof language and this run."]]
  },Spacings->.72]];
stepLinks[{},_] := hint["None"];
stepLinks[ids_,pick_] := Row[jump[ToString[#],#,pick]& /@ ids,Spacer[10]];
proofView[ss_,count_,sel_,pick_] := With[{v=ss[[sel]],next=Lookup[Select[ss,MemberQ[#["uses"],sel]&],"id",{}]},
  Column[{
    title[Row[{"The proof uses ",Length[ss]," of ",count," derived facts"}]],
    line["The measurement is the price P. Its upper bound on the integer is 2^P, called the envelope. Select a step or a numbered link to follow the proof in either direction."],
    Pane[table[{"Step","Rule","Uses","Result"},
      Table[With[{j=u["id"]},{If[j===sel,Style[Row[{"▸ ",j}],Bold,navy],jump[j,j,pick]],
        mono[u["rule"]],stepLinks[u["uses"],pick],Pane[Style[u["fact"],12],ImageSize->420]}],{u,ss}]],ImageSize->{745,UpTo[360]},Scrollbars->Automatic],
    title[Row[{"Step ",sel,"     •     ",mono[v["rule"]]}]],
    note[mono[v["fact"]],mint],
    If[v["uses"]==={},hint["No earlier facts are required."],
      table[{"Uses","Earlier fact"},Table[With[{i=j},{jump[i,i,pick],Pane[mono[ss[[i]]["fact"]],ImageSize->615]}],
        {j,v["uses"]}]]],
    Row[{hint["Used by"],stepLinks[next,pick]},Spacer[10]],
    line[hint["The designers supplied the rules. Search chose how to combine them. The driver checks the resulting general theorem in Lean before loading either scanner."]]
  },Spacings->.72]];

(* Bind the displayed proof and application data. Replaying the separate
   Lean files and checking their hashes remains the driver’s job. *)
published="2e305e7ae53f86836b0e5739e49f5f49418f7e3308b4f25b7b40fc86dda57937";
searchQ[s_] := AssociationQ[s] && With[{fs=s["folds"],ts=s["timing"],a=s["chosen"]},
  AssociationQ[a] && Lookup[a,{"op","guard","envelope","index","stride","relation"}]===
    {"add","positive","pow2","i*g","positive","le"} &&
  MatchQ[fs,{__Association}] && Sort[Lookup[fs,{"op","guard","envelope"}]]===Sort[Tuples[{Keys[ops],guards,Keys[bounds]}]] &&
  AllTrue[fs,foldWitnessQ] && MatchQ[ts,{__Association}] &&
  Sort[Lookup[ts,{"index","guard"}]]===Sort[Tuples[{Keys[indices],guards}]] &&
  AllTrue[ts,timeWitnessQ[#,"alignment"] && timeWitnessQ[#,"collision"]&] &&
  Sort[Lookup[s["relations"],"relation"]]===Sort[Keys[relations]] && AllTrue[s["relations"],relationQ] &&
  Sort[Lookup[s["ablations"],"remove"]]===Sort[Keys[removals]] && AllTrue[s["ablations"],BooleanQ[#["proved"]]&] &&
  stepsQ[s["steps"]] && IntegerQ[s["facts"]] && s["facts"]>=Length[s["steps"]]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d214.rediscovery.v1" &&
  casesQ[d["cases"]] && searchQ[d["search"]] && digest[KeyTake[d,{"cases","search"}]]===published;
D214RediscoveryData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2*2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

defaultSeed[315]="4";
defaultSeed[23649]="68";
panel[$Failed,path_] := Column[{Style["Could not verify the D2.14 report.",Bold,rust],
  line["Restore examples/d2/d214/report.json and keep D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl beside the viewer."],mono[path]}];
panel[d_,path_] := With[{s=d["search"],ds=AssociationThread[Lookup[d["cases"],"code"],d["cases"]]},
  DynamicModule[{tab="Overview",code=315,seed="4",k=0,step=Length[s["steps"]],
    fold=First[FirstPosition[s["folds"],r_Association /;
      r["op"]==="add" && r["guard"]==="any" && r["envelope"]==="pow2"]],
    trial={First[FirstPosition[s["timing"],r_Association /; r["index"]==="i*g" && r["guard"]==="any"]],"collision"}},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Examples",
        Column[{
          Row[{hint["Scanner"],SetterBar[Dynamic[code,(code=#;seed=defaultSeed[#];k=0)&],Keys[ds]],
            hint["Input x"],InputField[Dynamic[seed,(seed=#;k=0)&],String,FieldSize->14,ContinuousAction->False],
            SetterBar[Dynamic[seed,(seed=#;k=0)&],{"0","1","4","68"}],hint["Press Return after typing."]},Spacer[10]]
        }],""],TrackedSymbols:>{tab}],
      Dynamic[Module[{},
        Switch[tab,
          "Overview",overview[s,Values[ds],(tab=#)&,(code=#;seed=defaultSeed[#];k=0;tab="Examples")&],
          "Bit price",foldView[s["folds"],fold,(fold=#)&],
          "Sampling",timeView[s["timing"],trial,(trial=#)&],
          "Comparison",comparisonView[s,(tab="Proof")&],
          "Proof",proofView[s["steps"],s["facts"],step,(step=#)&],
          "Examples",exampleView[ds[code],seedValue[seed],k,(k=#)&]]
      ],TrackedSymbols:>{tab,fold,trial,step,code,seed,k}],
      Tooltip[hint["Local report    •    Rejection examples checked here    •    Search and Lean replay run separately."],path]
    },Spacings->.74]]];
D214RediscoveryView[path_String:reportFile] := panel[D214RediscoveryData[path],path];
End[];
EndPackage[];
