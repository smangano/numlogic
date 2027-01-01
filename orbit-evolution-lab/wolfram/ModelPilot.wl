(* Read only the frozen manifest, the scripted example and an optional sanitized
   local export. Never open the journal or trigger measurement from this viewer. *)
BeginPackage["OrbitEvolutionLab`ModelPilot`"];
ModelPilotView::usage="ModelPilotView[] opens the local pilot review notebook.";
ModelPilotData::usage="ModelPilotData[] validates the local manifest and the scripted example.";
Begin["`Private`"];

lab=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],".."}]];
folder=FileNameJoin[{lab,"examples","d2","examiner"}];
localFile=FileNameJoin[{lab,"runs","pilot-report.json"}];
manifestSHA="06b60fab22ecd7faaefded3ad57f8dca110383bb720296f9c430d63ab7d1b900";
exampleSHA="aaafe63c38465640a5751d8afefb49efb6dcf203774fab99103dbf19a5408d44";
tabs={"Overview","Pair detail","Repair rates","Manifest"};
arms={"feedback","retry"};
schedule=Flatten[Table[<|"pair"->p,"arm"->a|>,{p,4},{a,If[OddQ[p],arms,Reverse[arms]]}]];
statuses={"partial","context","unproved","rejected","resource","malformed","incomplete","proved",
  "miss","refuted","inconclusive","qualification","qualification-missing"};
quantities={"calls","unknownCalls","inputTokens","outputTokens","reasoningTokens","chargedMicros","heldMicros"};
keysQ[a_,k_] := AssociationQ[a] && Sort[Keys[a]]===Sort[k];
naturalQ[n_] := IntegerQ[n] && n>=0;
hexQ[s_] := StringQ[s] && StringMatchQ[s,RegularExpression["[0-9a-f]{64}"]];
sum[rows_,key_] := Total[#[key]& /@ rows];

manifestQ[m_] := AssociationQ[m] && m["version"]===1 && m["stage"]==="synthetic" &&
  hexQ[m["sourceSHA256"]] && hexQ[m["promptsSHA256"]] && m["model"]==="gpt-6.2-sol" &&
  m["toolchain"]==="leanprover/lean4:v4.29.0" && MatchQ[m["arms"],{__Association}] &&
  (KeyTake[#,{"pair","arm"}]& /@ m["arms"])===schedule &&
  Lookup[m,{"table","inputRate","outputRate","limitMicros","maxCalls"}]==={0,2,10,3584000,48} &&
  Lookup[m["rule"],{"turns","input","firstOutput","output"}]==={4,12000,12000,24000} &&
  Lookup[m["finder"],{"turns","input","firstOutput","output"}]==={2,8000,4000,8000} &&
  Lookup[m["transport"],{"host","countPath","createPath","timeoutSeconds","maxRetries","cache","reasoning","tier","format"}]===
    {"api.openai.com","/v1/responses/input_tokens","/v1/responses",900,0,"explicit-no-breakpoints","medium","default","text"};

usageQ[a_,n_] := AllTrue[Lookup[a,quantities],naturalQ] && a["calls"]<=6n &&
  a["unknownCalls"]<=Min[1,a["calls"]] && (a["heldMicros"]>0)===(a["unknownCalls"]>0) &&
  (a["unknownCalls"]===0 || a["cachedTokens"]===Null) && a["inputTokens"]<=64000n && a["reasoningTokens"]<=a["outputTokens"]<=32000n &&
  (a["cachedTokens"]===Null || (naturalQ[a["cachedTokens"]] && a["cachedTokens"]<=a["inputTokens"])) &&
  a["chargedMicros"]===2a["inputTokens"]+10a["outputTokens"] && a["chargedMicros"]+a["heldMicros"]<=448000n;
slotQ[a_] := keysQ[a,Join[quantities,{"cachedTokens","pair","arm","status","credit","ruleTurn","finderTurn"}]] &&
  MemberQ[statuses,a["status"]] && a["credit"]===(a["status"]==="proved") &&
  naturalQ[a["ruleTurn"]] && naturalQ[a["finderTurn"]] && a["ruleTurn"]<=4 && a["finderTurn"]<=2 &&
  a["ruleTurn"]+a["finderTurn"]<=a["calls"] && (!a["credit"] || Min[a["ruleTurn"],a["finderTurn"]]>0) && usageQ[a,1];
stageQ[s_,rows_,field_,n_] := keysQ[s,{"turns","repairAttempts","repairSuccesses"}] &&
  ListQ[s["turns"]] && Length[s["turns"]]===n &&
  With[{ts=s["turns"]},
    And@@Table[With[{x=ts[[i]]},
      keysQ[x,{"turn","calls","successes"}] && x["turn"]===i && naturalQ[x["calls"]] &&
      x["successes"]===Count[rows,a_/;a[field]===i] && x["successes"]<=x["calls"]<=
        If[i===1,Length[rows],ts[[i-1]]["calls"]-ts[[i-1]]["successes"]]],{i,n}] &&
    s["repairAttempts"]===ts[[2]]["calls"] && s["repairSuccesses"]===sum[Rest[ts],"successes"]];
reportQ[d_,mode_] := keysQ[d,{"version","mode","status","manifestSHA256","limitMicros","availableMicros",
    "totals","rule","finder","proofs","attempts"}] &&
  d["manifestSHA256"]===manifestSHA && d["version"]===1 && d["mode"]===mode &&
  MemberQ[{"completed","halted","running"},d["status"]] && d["limitMicros"]===3584000 &&
  naturalQ[d["availableMicros"]] && With[{rows=d["attempts"],t=d["totals"]},
    ListQ[rows] && Length[rows]<=8 && AllTrue[rows,slotQ] &&
    (KeyTake[#,{"pair","arm"}]& /@ rows)===Take[schedule,Length[rows]] &&
    d["proofs"]===Count[rows,a_/;a["credit"]] && keysQ[t,Append[quantities,"cachedTokens"]] && usageQ[t,8] &&
    And@@(t[#]===sum[rows,#]& /@ quantities) &&
    t["cachedTokens"]===If[FreeQ[rows,Null],sum[rows,"cachedTokens"],Null] &&
    d["limitMicros"]===d["availableMicros"]+t["chargedMicros"]+t["heldMicros"] &&
    (d["status"]=!="completed" || (Length[rows]===8 && t["unknownCalls"]===0 && FreeQ[rows,"partial"])) &&
    stageQ[d["rule"],rows,"ruleTurn",4] && stageQ[d["finder"],rows,"finderTurn",2] &&
    t["calls"]===sum[d["rule"]["turns"],"calls"]+sum[d["finder"]["turns"],"calls"]];

read[p_,sha_:None] := If[FileType[p]===File && 0<FileByteCount[p]<=2^19 &&
  (sha===None || FileHash[p,"SHA256","HexString"]===sha),Import[p,"RawJSON"],$Failed];
ModelPilotData[] := Quiet@Check[Module[{m=read[FileNameJoin[{folder,"pilot.json"}],manifestSHA],
    f=read[FileNameJoin[{folder,"pilot-rehearsal.json"}],exampleSHA]},
  If[TrueQ[manifestQ[m] && reportQ[f,"fake"]],<|"manifest"->m,"example"->f|>,$Failed]],$Failed];
localReport[] := Quiet@Check[With[{d=read[localFile]},If[TrueQ[reportQ[d,"live"]],d,$Failed]],$Failed];

navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];violet=RGBColor["#58529A"];muted=RGBColor["#506675"];
rust=RGBColor["#A34318"];mint=RGBColor["#DAF0EA"];sky=RGBColor["#EAF1F6"];apricot=RGBColor["#FCEBD9"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily->"Menlo",12,navy];
line[s_] := Pane[s,ImageSize->740];
note[s_,c_:sky] := Framed[line[s],Background->c,FrameStyle->None,FrameMargins->9];
table[head_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ head],Alignment->{Left,Center},
  Spacings->{1.45,.6},Background->{None,{sky,{White,GrayLevel[.97]}}}];
usd[n_Integer] := "$"<>ToString[Quotient[n,10^6]]<>"."<>IntegerString[Mod[n,10^6],10,6];
value[Null]="unknown";value[n_Integer] := n;
turn[0]="—";turn[n_Integer] := n;
rate[_,0] := hint["No trials"];
rate[s_,n_] := Row[{s," / ",n,"    ",Round[100s/n],"%"}];
bar[parts_,colors_,cap_,w_] := With[{xs=Prepend[Accumulate[parts],0]/cap},
  Graphics[Table[{colors[[i]],Rectangle[{xs[[i]],0},{xs[[i+1]],1}]},{i,Length[parts]}],
    ImageSize->w,PlotRange->{{0,1},{0,1}},PlotRangePadding->None,AspectRatio->14/w]];

overview[d_] := With[{t=d["totals"],fake=d["mode"]==="fake"},
  Column[{
    title[Row[{If[fake,"Scripted rehearsal","Local pilot snapshot"],"   ·   ",Capitalize[d["status"]]}]],
    table[{"Recorded attempts","Generation calls","Rules accepted","Finders frozen","Proofs on table 0"},
      {{Row[{Length[d["attempts"]]," / 8"}],Row[{t["calls"]," / 48"}],sum[d["rule"]["turns"],"successes"],
        sum[d["finder"]["turns"],"successes"],d["proofs"]}}],
    Which[
      t["unknownCalls"]>0,note["Unconfirmed usage. The driver retains the full reservation. Token totals cover confirmed responses only.",apricot],
      d["status"]==="halted" && t["calls"]===0,note["The pilot halted before reserving any generation. The reason stays private.",apricot],
      fake,note["These replies are scripted. The rehearsal makes no paid calls.",mint],
      True,note["Reconcile these local estimates with provider records separately. This snapshot cannot verify a charge.",mint]],
    title[If[fake,"Simulated cost at full rates","Estimated cost at full rates"]],
    bar[{t["chargedMicros"],t["heldMicros"],d["availableMicros"]},{violet,rust,sky},d["limitMicros"],744],
    Grid[{{Style["■  Estimate",violet,Bold],Style["■  On hold",rust,Bold],Style["Unused",muted,Bold],Style["Pilot ceiling",navy,Bold]},
      mono[usd[#]]& /@ {t["chargedMicros"],t["heldMicros"],d["availableMicros"],d["limitMicros"]}},
      Alignment->Left,Spacings->{4,.4}],
    table[{"Input","Of which cached","Generated","Of which reasoning","Calls with unknown usage"},
      {{t["inputTokens"],value[t["cachedTokens"]],t["outputTokens"],t["reasoningTokens"],t["unknownCalls"]}}],
    line[hint["Reasoning is included in generated tokens. The estimate prices all input at the full rate. A hold is unresolved, and an unused balance does not authorize another run."]],
    line["The scanner on table 0 always outputs zero. A checked instance tests the connection between proposals and proofs. It cannot establish mathematical originality."]
  },Spacings->.85]];

pairDetail[d_,p_] := With[{rows=Select[d["attempts"],#["pair"]===p&]},
  Column[{
    title[Row[{"Pair ",p," of 4    ·    ",Capitalize[schedule[[2p-1]]["arm"]]," first"}]],
    If[rows==={},note["This pair has no recorded attempts."],
      Column[{table[{"Arm","Calls","Rule turn","Finder turn","Outcome","Credit"},
        {Capitalize[#["arm"]],#["calls"],turn[#["ruleTurn"]],turn[#["finderTurn"]],#["status"],If[#["credit"],"Yes","No"]}& /@ rows],
        line[hint["The turn numbers mark the first accepted rule and the first usable finder. A dash means no recorded success in that stage."]],
        table[{"Arm","Input","Cached","Generated","Reasoning","Estimate","Hold"},
          {Capitalize[#["arm"]],#["inputTokens"],value[#["cachedTokens"]],#["outputTokens"],#["reasoningTokens"],
            usd[#["chargedMicros"]],usd[#["heldMicros"]]}& /@ rows],
        If[Length[rows]===1,note["Only one arm has a record. This pair is incomplete.",apricot],
          line[hint["The per-attempt ceiling is $0.448. Values cover known usage at full rates."]]]
      },Spacings->.9]],
    line["Both arms use compiler feedback for repairs. Only Feedback can remember earlier rule drafts. Neither arm sees earlier finder code during rule design."],
    line["A usable finder can return no certificate. Credit requires a verified instance on the synthetic scanner."]
  },Spacings->.9]];

repair[d_] := Column[{
  title["Which attempts recovered after a first draft?"],
  table[{"Stage","Attempts retried","Later success","Recovery rate"},
    Table[With[{s=d[k]},{Capitalize[k],s["repairAttempts"],s["repairSuccesses"],rate[s["repairSuccesses"],s["repairAttempts"]]}],
      {k,{"rule","finder"}}]],
  line[hint["Recovery counts attempts that reached a second turn and then succeeded. Each attempt counts once, even after several revisions."]],
  title["Success on each turn"],
  table[{"Stage","Turn","Calls","Successes","Of calls on turn","Successes per eight slots"},
    Flatten[Table[Table[{Capitalize[k],t["turn"],t["calls"],t["successes"],rate[t["successes"],t["calls"]],
      bar[{t["successes"],8-t["successes"]},{If[k==="rule",teal,violet],sky},8,164]},
      {t,d[k]["turns"]}],{k,{"rule","finder"}}],1]],
  line["Rule success means Lean accepted the implication. Finder success means the program passed the synthetic input check. It may still find no witness."],
  line[hint["A later success alone cannot establish that feedback caused the improvement."]]
},Spacings->.8];

draftTable[m_,speed_] := table[{"Stage","Turns","Input per turn","First cap","Shared output","First draft","Repair"},
  Table[With[{stage=m[k]},Join[{Capitalize[k]},Lookup[stage,{"turns","input","firstOutput","output"}],
    (Row[{Ceiling[#/speed]," s"}]& /@ {stage["firstOutput"],stage["output"]-500})]],{k,{"rule","finder"}}]];

manifest[m_] := Column[{
  title["Frozen pilot settings"],
  table[{"Model","Synthetic table","Pairs","Generation calls","Socket timeout","Automatic retries"},
    {{m["model"],m["table"],4,m["maxCalls"],Row[{m["transport"]["timeoutSeconds"]," s"}],m["transport"]["maxRetries"]}}],
  line[hint["The timeout applies to individual socket waits during input counting and generation, including connection setup. A request can take longer overall."]],
  title["How long could a draft or a repair take?"],
  DynamicModule[{speed=20},Column[{
    Row[{hint["Assumed output tokens per second"],Spacer[12],SetterBar[Dynamic[speed],{10,20,40,72,80}]}],
    Dynamic[draftTable[m,speed],TrackedSymbols:>{speed}]
  }]],
  line[hint["First draft uses its full cap. Repair shows a separate case where a 500-token draft leaves the rest of the shared output for one revision. Times include reasoning tokens and round up to whole seconds. Queue and network delays are excluded."]],
  line[Row[{"USD per million tokens     Input $",m["inputRate"],"     Output $",m["outputRate"],
    "     •     Maximum ",usd[m["limitMicros"]],"     •     Rounded ceiling $3.59"}]],
  title["If a request fails"],
  line["A preflight refusal creates no generation reservation. A refusal or timeout after generation dispatch leaves the full amount on hold. Either failure stops the pilot."],
  line[hint["HTTP status and filtered error identifiers stay in the private journal. The summary omits the cause of a halt."]],
  title["SHA-256 digests"],
  Grid[{{"Manifest file",mono[manifestSHA]},{"Source",mono[m["sourceSHA256"]]},{"Prompts",mono[m["promptsSHA256"]]}},
    Alignment->Left,Spacings->{2,.55}],
  line[hint["These values identify the pinned manifest. Only the driver checks the current source and prompt files. A matching report digest does not establish its provenance or authorize spending."]]
},Spacings->.85];

body[d_,m_,tab_,p_] := Which[
  tab==="Manifest",manifest[m],
  d===$Failed,Column[{title["No valid local pilot report"],note["This view requires a sanitized runs/pilot-report.json for this manifest. Reevaluate after replacing the file. The scripted example remains available under Rehearsal.",apricot]}],
  tab==="Overview",overview[d],tab==="Pair detail",pairDetail[d,p],tab==="Repair rates",repair[d]];
panel[$Failed] := Column[{title["The frozen pilot files did not validate."],note["Use a complete matching checkout of the notebook and its two JSON examples.",apricot]}];
panel[data_] := DynamicModule[{m=data["manifest"],f=data["example"],local=$Failed,mode="fake",tab="Overview",p=1},
  Column[{
    Row[{SetterBar[Dynamic[mode,(If[#==="live",local=localReport[]];mode=#)&],
      {"fake"->"Rehearsal","live"->"Local report"}],Spacer[18],
      Dynamic[If[mode==="fake",Style["FAKE CLIENT    •    $0 spent",Bold,teal],
        Style["UNAUDITED LOCAL EXPORT    •    Read only",Bold,rust]],TrackedSymbols:>{mode}]}],
    Row[{SetterBar[Dynamic[tab],tabs],Spacer[16],
      Dynamic[If[tab==="Pair detail",Row[{hint["Pair"],Spacer[6],SetterBar[Dynamic[p],Range[4]]}],""],TrackedSymbols:>{tab}]}],
    Dynamic[body[If[mode==="fake",f,local],m,tab,p],TrackedSymbols:>{mode,f,local,m,tab,p}],
    hint["Offline viewer     •     No provider connection or run controls"]
  },Spacings->.95],UnsavedVariables:>{m,f,local,mode}];
ModelPilotView[] := panel[ModelPilotData[]];
End[];
EndPackage[];
