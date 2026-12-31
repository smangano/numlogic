(* D2.15. The saved report is data. No tactic text is evaluated. *)
BeginPackage["OrbitEvolutionLab`D215Transfer`"];
D215TransferData::usage="D215TransferData[] checks the published tactic, transfer and source measurements. Supply a local path to check a copy.";
D215TransferView::usage="D215TransferView[] compares the frozen generator, the clock extension and the Lean tactics, then illustrates the clock implication.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D24Evolution.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d215","report.json"}]];
canonical=OrbitEvolutionLab`D24Evolution`Private`canonical;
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
sky=OrbitEvolutionLab`D24Evolution`Private`sky;

tabs={"Transfer","Tactics","Clock"};
goals=<|"price"->"Price","clock"->"Clock","positive"->"Positive control","negative"->"Negative control"|>;
tasks={"price","clock"};
tactics={"try?","grind","solve_by_elim","simp_all","omega"};
outcomes=<|"proved"->"Proved","open"->"Open","resource"->"Limit","unsupported"->"Unsupported"|>;
colors=<|"proved"->teal,"open"->rust,"resource"->violet,"unsupported"->violet|>;
description["price"]="Price     A reader adds a positive charge per bit and a final fee. If its price never rises over a fixed positive stride, some value occurs at two distinct times.";
description["clock"]="Clock     A label starts below g and advances by one modulo g at every step up to tick n. If the value at n equals the initial value, then g divides n.";
description["positive"]="Positive control     Given a < b for natural numbers, prove a < b.";
description["negative"]="Negative control     Try to prove a + 1 ≤ a for every natural number a. This false inequality must stay unproved.";
meaning["proved"]="Lean accepted a complete proof of the given statement.";
meaning["open"]="Lean received the statement. This tactic left a goal unsolved.";
meaning["resource"]="The run reached a resource limit. Its proof status remains unknown.";
meaning["unsupported"]="The frozen generator cannot express the requested statement. It never gets to attempt a proof.";
jump[label_,id_,go_,color_:teal] := Button[Style[label,Bold,color],go[id],Appearance->"Frameless"];
verdict[v_] := Style[outcomes[v],Bold,colors[v]];

(* For n > 0, use the candidate cycle of distinct values 0 through n-1
   followed by 0. The forced final phase must be the label already on 0.
   With n = 0 the example has one value and no step obligations. *)
segment[g_,n_,p_] := Table[With[{x=If[i===n,0,i]},
  {i,x,Mod[p+i,g],Mod[p+x,g]}],{i,0,n}];
phaseTable[tr_] := With[{rows=Transpose[tr]},
  table[Prepend[First[rows],"Tick"],
    {Prepend[rows[[2]],"Value"],Prepend[rows[[4]],"Label on value"],
      Prepend[MapThread[Style[#1,Bold,If[#1===#2,teal,rust]]&,{rows[[3]],rows[[4]]}],"Required label"]},Center]];
proofTable[ss_] := table[{"Step","Rule","Uses","Result"},
  Table[{r["id"],mono[r["rule"]],If[r["uses"]==={},"—",Row[r["uses"],", "]],
    Pane[Style[r["fact"],12],ImageSize->390]},{r,ss}]];
clockView[g_,n_,p_,ss_] := Module[{tr=segment[g,n,p],target,q,r},
  target=Last[tr][[3]];{q,r}=QuotientRemainder[n,g];
  Column[{
    title["Can the last step return to the starting value?"],
    line["Take distinct values until the final tick, then return to 0. Give 0 the starting label. Each step must advance the label by one modulo g, including the step back to 0."],
    phaseTable[tr],
    line[hint["The label on a value is fixed. The required label at tick i is (starting label + i) mod g."]],
    note[Which[
      n===0,"At zero ticks the return is immediate. There are no steps to check and every positive g divides zero.",
      target===p,Row[{"The return works. The required label is ",target," and 0 already has that label."}],
      True,Row[{"The last step requires label ",target,". Value 0 already has label ",p,", so this step breaks the clock law."}]],
      If[target===p,mint,apricot]],
    Row[{hint["Final label required"],mono[Row[{"(",p," + ",n,") mod ",g," = ",target}]],
      hint["Division"],mono[Row[{n," = ",q," × ",g," + ",r}]]},Spacer[14]],
    title["Why divisibility follows"],
    line["Induction adds one to the label on each step. Returning to the same value restores its original label. Cancelling that label leaves n mod g = 0. A return time need not be the shortest possible period."],
    OpenerView[{"Proof steps supplied by the clock extension",proofTable[ss]}],
    line[hint["This example checks a proposed cycle. The general implication assumes a return and the clock law. A clock alone cannot guarantee a return."]]
  },Spacings->.86]];

(* The five tactics each receive the exact statement. Importing D214Base
   gives access to lemmas without naming them in the tactic invocation. *)
contexts={{"price","Std"},{"price","D214Base"},{"clock","Std"},{"clock","D214Base"},
  {"positive","Std"},{"negative","Std"}};
guided={{"price","induction","induction g <;> grind"},
  {"clock","induction","induction g <;> grind"},{"clock","induction","induction n <;> grind"}};
roster=Join[Flatten[Table[Append[c,t],{c,contexts},{t,tactics}],1],guided];
trialKey=Lookup[#,{"goal","context","tactic"}]&;
trialIndex[ts_,key_] := First[FirstPosition[trialKey /@ ts,key]];
trialView[ts_,sel_,pick_] := Module[{cell,r=ts[[sel]],counts},
  counts=Counts[Lookup[Select[ts,MemberQ[tasks,#["goal"]]&],"verdict"]];
  cell[key_] := With[{j=trialIndex[ts,key]},With[{v=ts[[j]]["verdict"]},
    jump[Row[{If[j===sel,"▸ ",""],outcomes[v]}],j,pick,colors[v]]]];
  Column[{
    title["Can Lean finish a supplied statement?"],
    Row[{hint["Price and clock only"],Sequence@@Table[
      Row[{verdict[v],Lookup[counts,v,0]},Spacer[5]],{v,{"proved","open","resource"}}]},Spacer[17]],
    line["Choose a result to inspect the goal. Std supplies the standard library. D214Base also imports five elementary facts from D2.14. The tactic receives no advice about which facts to use."],
    table[Join[{"Goal","Import"},mono /@ tactics],
      Table[Join[{goals[First[c]],Last[c]},cell[Append[c,#]]& /@ tactics],{c,contexts}],Center],
    title["Separate trials with human guidance"],
    line[hint["With Std only, a person specifies the induction variable before Lean runs grind on each case."]],
    table[{"Goal","Tactic","Result"},Table[{goals[First[key]],mono[Last[key]],cell[key]},{key,guided}]],
    Row[{mono[r["tactic"]],hint[If[r["context"]==="induction","Std with induction",r["context"]]],
      verdict[r["verdict"]]},Spacer[12]],
    note[Column[{line[description[r["goal"]]],line[meaning[r["verdict"]]]},Spacings->.42],
      If[r["verdict"]==="proved",mint,sky]],
    line[hint["Lean used one thread, a setting of 200,000 heartbeats and up to 120 seconds per compiler call. Limit means a resource cutoff. The tactics overlap, and these runs cover only the listed invocations."]]
  },Spacings->.65]];

(* The same linear scale compares the two source files within each unit.
   New and reused count applications of mathematical rules in the proof. *)
units=<|"lines"->"Physical lines","bytes"->"UTF-8 bytes"|>;
sourceNames=<|"extension"->"Clock extension","direct"->"Direct Lean proof"|>;
costView[cost_,unit_] := With[{cap=Max[#[unit]& /@ Values[cost]]},
  table[{"Implementation",units[unit],"Relative size"},
    Table[With[{v=cost[key][unit]},
      {sourceNames[key],v,Graphics[{{sky,Rectangle[{0,0},{1,1}]},
        {If[key==="extension",teal,violet],Rectangle[{0,0},{v/cap,1}]}},
        PlotRange->{{0,1},{0,1}},PlotRangePadding->None,AspectRatio->12/340,ImageSize->{340,12}]}],
      {key,Keys[sourceNames]}]]];
transferView[ds_,goal_,choose_,compare_,demo_] := With[{row=ds[goal]},
  Column[{
    title["Could the unchanged price generator prove the clock theorem?"],
    line["D2.14 supplied the structure of the price theorem, proof fragments and a way to connect them. Only the frozen result counts as transfer without edits."],
    table[{"Goal","Frozen","With extension","New steps","Reused steps"},
      Table[With[{r=ds[key]},
        {jump[Row[{If[goal===key,"▸ ",""],goals[key]}],key,choose],verdict[r["frozen"]],verdict[r["extended"]],
          r["new_rules"],r["reused_rules"]}],{key,tasks}],Center],
    line[hint["Select a goal. Steps count applications of mathematical rules in the derivation. The count excludes code that connects rules."]],
    note[Column[{line[description[goal]],line[If[row["frozen"]==="unsupported",meaning["unsupported"],
      "The unchanged generator produced the same price theorem and proof as D2.14."]]},Spacings->.44]],
    Row[{Button[Row[{"Compare tactics on ",goals[goal]}],compare[goal]],
      Button["Try a clock return",demo[]]},Spacer[12]]
  },Spacings->.68]];

trialsQ[ts_] := MatchQ[ts,{__Association}] && Sort[trialKey /@ ts]===Sort[roster] &&
  AllTrue[ts,Switch[#["goal"],"positive",#["verdict"]==="proved","negative",#["verdict"]==="open",
    _,MemberQ[{"proved","open","resource"},#["verdict"]]]&];
transferQ[rs_] := MatchQ[rs,{_Association,_Association}] && Sort[Lookup[rs,"goal"]]===Sort[tasks] &&
  AllTrue[rs,#["frozen"]===If[#["goal"]==="price","proved","unsupported"] && #["extended"]==="proved" &&
    VectorQ[Lookup[#,{"new_rules","reused_rules"}],Function[n,IntegerQ[n] && n>=0]]&];
costQ[c_] := AssociationQ[c] && Sort[Keys[c]]===Sort[Keys[sourceNames]] &&
  AllTrue[Values[c],AssociationQ[#] && VectorQ[Lookup[#,Keys[units]],Function[n,IntegerQ[n] && n>0]]&];
stepsQ[ss_,rs_] := MatchQ[ss,{__Association}] &&
  Length[ss]===SelectFirst[rs,#["goal"]==="clock"&]["new_rules"] &&
  Lookup[ss,"id"]===Range[Length[ss]] &&
  AllTrue[ss,Function[r,StringQ[r["rule"]] && StringQ[r["fact"]] && ListQ[r["uses"]] &&
    AllTrue[r["uses"],IntegerQ[#] && 0<#<r["id"]&]]];
published="cb2671cd9972c5178730511ceeb57e3458aef59b8ea87091a85b02add90e83f0";
digest[d_] := Hash[ExportString[canonical[KeyTake[d,{"trials","transfer","cost","clock_steps"}]],"RawJSON","Compact"->True],"SHA256","HexString"];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d215.transfer.v1" &&
  trialsQ[d["trials"]] && transferQ[d["transfer"]] && costQ[d["cost"]] &&
  stepsQ[d["clock_steps"],d["transfer"]] && digest[d]===published;
D215TransferData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.15 report.",Bold,rust],
  line["Restore examples/d2/d215/report.json and keep D24Evolution.wl beside this viewer."],mono[path]}];
panel[d_,path_] := With[{ts=d["trials"],ss=d["clock_steps"],ds=AssociationThread[Lookup[d["transfer"],"goal"],d["transfer"]],cost=d["cost"]},
  DynamicModule[{tab="Transfer",goal="clock",trial=trialIndex[ts,{"clock","Std","try?"}],
    unit="lines",g=3,n=6,p=2},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[tab==="Clock",Column[{
        Row[{hint["Modulus g"],SetterBar[Dynamic[g,(g=#;p=Mod[p,#])&],Range[6]],
          hint["Starting label"],SetterBar[Dynamic[p],Range[0,g-1]]},Spacer[10]],
        Row[{hint["Return tick n"],SetterBar[Dynamic[n],Range[0,12]]},Spacer[10]]
      },Spacings->.6],""],TrackedSymbols:>{tab,g}],
      Dynamic[Module[{compare},
        compare=(trial=trialIndex[ts,{#,"Std","try?"}];tab="Tactics")&;
        Switch[tab,
          "Transfer",Column[{
            transferView[ds,goal,(goal=#)&,compare,(tab="Clock")&],
            Row[{title["How much source did the clock require?"],SetterBar[Dynamic[unit],Normal[units]]},Spacer[15]],
            costView[cost,unit],
            line["The extension includes its imports, statement, rules, proof text and interface. The direct Lean proof supplies a reference. Both counts include blank lines."],
            line[hint["These figures measure one implementation. They set no minimum and exclude the test harness and viewer."]]
          },Spacings->.68],
          "Tactics",trialView[ts,trial,(trial=#)&],
          "Clock",clockView[g,n,p,ss]]
      ],TrackedSymbols:>{tab,goal,unit,trial,g,n,p}],
      Tooltip[hint["Local report    •    The driver runs Lean and checks proofs separately."],path]
    },Spacings->.76]]];
D215TransferView[path_String:reportFile] := panel[D215TransferData[path],path];
End[];
EndPackage[];
