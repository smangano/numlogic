(* Inspect local fake-client records and proposed prompt text as inert data.
   The viewer never calls a provider, starts a process or evaluates prompt text. *)
BeginPackage["OrbitEvolutionLab`MeteredDriver`"];
MeteredDriverData::usage="MeteredDriverData[] validates seven local fake-client runs and both prompt sets.";
MeteredDriverView::usage="MeteredDriverView[] opens the call ledger, paired attempts and exact prompt examples.";
Begin["`Private`"];

folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner"}]];
meterSHA="86e2db18d8de9377f010eb13dceea6257d3520bee00cf5452a846d898891e1c1";
promptsSHA="0fd6cfebe64be64d9f33b9516de2708367a89b6e4bc5ddfba6c6ab69c0b889fc";
warmupSHA="a4a319529f58411f86645092ae446b2d8ec3d7720308e44c03c4c9ff1bc1c5d1";
tabs={"Call ledger","Paired attempts","Prompt review"};
scenarios={"normal"->"Normal","bad-json"->"Invalid JSON","cutoff"->"Cut off",
  "all-cutoff"->"Both cut off","missing-usage"->"Missing usage",
  "cap"->"Insufficient funds","pilot"->"All four pairs"};
objectives={"warmup"->"Warm-up","prompts"->"Ambitious objective"};
examples={"initial"->"Initial rule","repair"->"Rule repair",
  "feedback"->"Earlier attempts","finder"->"Initial finder","finderRepair"->"Finder repair"};
navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];violet=RGBColor["#58529A"];
muted=RGBColor["#506675"];rust=RGBColor["#A34318"];mint=RGBColor["#DAF0EA"];
sky=RGBColor["#EAF1F6"];apricot=RGBColor["#FCEBD9"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily->"Menlo",12,navy];
line[s_,w_:736] := Pane[s,ImageSize->w];
note[s_,color_:sky] := Framed[line[s],FrameStyle->None,Background->color,FrameMargins->9];
table[head_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ head],Alignment->{Left,Center},
  Spacings->{1.5,.55},Background->{None,{sky,{White,GrayLevel[.97]}}}];

(* Integer millionths of a dollar throughout. The input hold uses the whole
   allowance, even if the local preflight count is much smaller. *)
inputLimit["rule"]=12000;inputLimit["finder"]=8000;
firstOutput["rule"]=12000;firstOutput["finder"]=4000;
sharedOutput["rule"]=24000;sharedOutput["finder"]=8000;
firstHold=2 inputLimit["rule"]+10 firstOutput["rule"];
reserve[c_] := 2 inputLimit[c["kind"]]+10 c["maxOutput"];
price[c_] := 2 c["inputTokens"]+10 c["outputTokens"];
usd[v_Integer] := "$"<>ToString[Quotient[v,10^6]]<>"."<>IntegerString[Mod[v,10^6],10,6];
showCount[Null] := "unknown";
showCount[n_Integer] := n;
values[{},_] := {};
values[cs_,key_] := Lookup[cs,key];
naturalQ[x_] := IntegerQ[x] && x>=0;
usageQ[c_] := With[{u=Lookup[c,{"inputTokens","outputTokens","reasoningTokens"}]},
  If[u==={Null,Null,Null},c["outcome"]==="unreconciled" && c["heldMicros"]===reserve[c] && c["chargedMicros"]===0,
    c["outcome"]=!="unreconciled" && AllTrue[u,naturalQ] && u[[3]]<=u[[2]] &&
    (c["outcome"]=!="incomplete" || u[[2]]===c["maxOutput"]) &&
    u[[1]]===c["countedInput"] && u[[2]]<=c["maxOutput"] &&
    c["chargedMicros"]===price[c] && c["heldMicros"]===0]];
callQ[c_] := AssociationQ[c] && MemberQ[{"feedback","retry"},c["arm"]] &&
  MemberQ[{"finder","rule"},c["kind"]] && StringQ[c["outcome"]] &&
  AllTrue[Lookup[c,{"pair","turn","history","countedInput","maxOutput","reservedMicros",
    "chargedMicros","heldMicros","availableMicros"}],naturalQ] &&
  1<=c["pair"]<=4 && 1<=c["turn"]<=If[c["kind"]==="rule",4,2] &&
  0<c["countedInput"]<=inputLimit[c["kind"]] && 0<c["maxOutput"]<=
    If[c["turn"]===1,firstOutput[c["kind"]],sharedOutput[c["kind"]]] &&
  c["history"]<=If[c["kind"]==="rule" && c["arm"]==="feedback",c["pair"]-1,0] &&
  c["reservedMicros"]===reserve[c] && usageQ[c];
runQ[r_] := Module[{cs,free},
  If[!AssociationQ[r] || r["spent"]=!=0 || !MemberQ[{"completed","halted"},r["status"]] ||
    !StringQ[r["reason"]] || !AllTrue[Lookup[r,{"limitMicros","chargedMicros","heldMicros","availableMicros"}],naturalQ],
    Return[False]];
  cs=r["calls"];free=r["limitMicros"];
  ListQ[cs] && AllTrue[cs,callQ] &&
    AllTrue[cs,Function[c,free>=c["reservedMicros"] &&
      (free=free-c["chargedMicros"]-c["heldMicros"])===c["availableMicros"]]] &&
    free===r["availableMicros"] && Total[values[cs,"chargedMicros"]]===r["chargedMicros"] &&
    Total[values[cs,"heldMicros"]]===r["heldMicros"] &&
    (r["heldMicros"]===0 || (r["status"]==="halted" && Last[cs]["heldMicros"]===r["heldMicros"]))];
(* Each stage starts with a bounded first draft. Any later turn can
   draw on the whole remaining allowance for that stage. *)
stageQ[{},_] := True;
stageQ[cs_,kind_] := Module[{used=values[Most[cs],"outputTokens"]},
  values[cs,"turn"]===Range[Length[cs]] && AllTrue[used,naturalQ] &&
    values[cs,"maxOutput"]===Prepend[sharedOutput[kind]-Accumulate[used],firstOutput[kind]]];
attemptQ[cs_] := With[{rules=Select[cs,#["kind"]==="rule"&],finders=Select[cs,#["kind"]==="finder"&]},
  Length[rules]>0 && cs===Join[rules,finders] && stageQ[rules,"rule"] && stageQ[finders,"finder"] &&
    FreeQ[Most[values[cs,"outcome"]],"incomplete"] &&
    FreeQ[Most[values[rules,"outcome"]],"accepted"] &&
    FreeQ[values[rules,"outcome"],"proved"] && FreeQ[values[finders,"outcome"],"accepted"] &&
    (Length[finders]<2 || MemberQ[{"rejected","resource","malformed"},First[finders]["outcome"]])];
(* In the halted cutoff control the first two replies are incomplete.
   Each belongs to a different attempt in pair 1. *)
script=<|"normal"->{"accepted","proved"},"bad-json"->{"malformed","accepted","proved"},
  "cutoff"->{"incomplete"},"all-cutoff"->{"incomplete","incomplete"},
  "missing-usage"->{"unreconciled"},"cap"->{},
  "pilot"->Flatten[ConstantArray[{"rejected","accepted","rejected","proved"},8]]|>;
stops=<|"all-cutoff"->"first two replies incomplete","missing-usage"->"missing usage",
  "cap"->"insufficient budget"|>;
slots=Flatten[Table[If[OddQ[p],{{p,"feedback"},{p,"retry"}},{{p,"retry"},{p,"feedback"}}],{p,4}],1];
slot[c_] := Lookup[c,{"pair","arm"}];
scheduleQ[r_] := Module[{s=r["scenario"],cs=r["calls"],groups},
  groups=SplitBy[cs,slot];
  values[cs,"outcome"]===script[s] &&
    r["status"]===If[KeyExistsQ[stops,s],"halted","completed"] &&
    r["reason"]===Lookup[stops,s,"end of simulated schedule"] &&
    r["limitMicros"]===Switch[s,"cap",firstHold-1,"pilot"|"all-cutoff",3584000,_,448000] &&
    (slot[First[#]]& /@ groups)===Take[slots,Switch[s,"cap",0,"all-cutoff",2,"pilot",8,_,1]] &&
    AllTrue[groups,attemptQ]];
promptsQ[set_] := AssociationQ[set] && AllTrue[Lookup[set,Keys[examples]],
  Function[p,AssociationQ[p] && AllTrue[Lookup[p,{"instructions","input"}],StringQ]]];
validQ[d_] := AssociationQ[d] && d["version"]===3 && d["model"]==="gpt-6.2-sol" &&
  d["spent"]===0 && d["approvedPairs"]===0 && MatchQ[d["runs"],{__Association}] &&
  Lookup[d["runs"],"scenario"]===Keys[scenarios] && AllTrue[d["runs"],runQ] &&
  AllTrue[d["runs"],scheduleQ] && AllTrue[Lookup[d,Keys[objectives]],promptsQ] &&
  d["warmup"]["initial"]["instructions"]=!=d["prompts"]["initial"]["instructions"];
read[file_,digest_] := With[{p=FileNameJoin[{folder,file}]},
  If[FileType[p]===File && FileByteCount[p]<=2^22 && FileHash[p,"SHA256","HexString"]===digest,
    Import[p,"RawJSON"],$Failed]];
MeteredDriverData[] := Quiet@Check[Module[{d=read["meter.json",meterSHA]},
  If[!AssociationQ[d],Return[$Failed]];
  d=Join[d,<|"warmup"->read[FileNameJoin[{"offline","prompts.json"}],warmupSHA],
    "prompts"->read["prompts.json",promptsSHA]|>];
  If[TrueQ[validQ[d]],d,$Failed]],$Failed];

run[d_,s_] := SelectFirst[d["runs"],#["scenario"]===s&];
balances[r_,n_] := Module[{c=r["calls"][[n]],charged,held,free,v},
  charged=Total[values[Take[r["calls"],n-1],"chargedMicros"]];
  held=Total[values[Take[r["calls"],n-1],"heldMicros"]];
  free=r["limitMicros"]-charged-held;v=c["reservedMicros"];
  {{charged,held,free},{charged,held+v,free-v},
   {charged+c["chargedMicros"],held+c["heldMicros"],c["availableMicros"]}}];
bar[values_,cap_] := With[{ends=Prepend[Accumulate[values],0]/Max[1,cap]},
  Graphics[Table[{{violet,rust,mint}[[k]],Rectangle[{ends[[k]],0},{ends[[k+1]],1}]},
    {k,3}],PlotRange->{{0,1},{0,1}},PlotRangePadding->None,AspectRatio->0.058,ImageSize->245]];
outcome[r_,c_] := Which[
  c["heldMicros"]>0,note["The client did not report usage. Keep the whole amount on hold and stop. A zero charge here means the amount is unknown.",apricot],
  r["scenario"]==="bad-json" && c["turn"]===1 && c["kind"]==="rule",note["The next draft gets the malformed JSON and the parser error. This call still uses its reported tokens.",apricot],
  c["outcome"]==="incomplete",note[Column[{
    line["The driver charges the reported tokens and closes this attempt. The partial text never reaches Lean or a repair prompt. It earns no proof credit.",708],
    line[Which[
      r["scenario"]==="cutoff","The single scheduled attempt is over, so the schedule is complete even though the proof is unfinished.",
      c["arm"]==="feedback","Advance one call to see the retry arm start its own attempt with a fresh allowance.",
      True,"The first two replies were incomplete. The driver halts before pair 2, even with funds available."],708]}],apricot],
  c["kind"]==="finder" && c["outcome"]==="rejected",note[Row[{
    "The program failed the synthetic test. The next finder turn can use ",sharedOutput["finder"]-c["outputTokens"],
    " more output tokens. It receives no target results."}],apricot],
  True,note[Row[{"After accounting for this call, ",Style[usd[c["reservedMicros"]-c["chargedMicros"]],Bold,teal],
    " returns to the available balance. The fake client spent no money."}],mint]];
ledger[r_,n_] := Module[{c,rows},
  If[r["calls"]==={},Return[Column[{
    title["The request stopped before dispatch"],
    note[Row[{"The initial rule request needs a hold of ",mono[usd[firstHold]],". The balance falls short by ",mono[usd[firstHold-r["limitMicros"]]],". No call was made."}],apricot],
    table[{"Limit","Calls","Charged","Held","Available"},
      {{usd[r["limitMicros"]],0,usd[r["chargedMicros"]],usd[r["heldMicros"]],usd[r["availableMicros"]]}}],
    line[hint[r["reason"]]]},Spacings->.9]]];
  c=r["calls"][[n]];rows=balances[r,n];
  Column[{
    title[Row[{"Pair ",c["pair"],"    ·    ",Capitalize[c["arm"]],"    ·    ",Capitalize[c["kind"]]," ",c["turn"],
      "    ·    ",Style[c["outcome"],If[c["heldMicros"]>0 || c["outcome"]==="incomplete",rust,teal]]}]],
    line[Row[{"Simulated limit   ",mono[usd[r["limitMicros"]]],Spacer[28],
      "Final schedule status   ",Style[r["status"],Bold,navy],Spacer[28],
      "Proofs credited   ",Count[values[r["calls"],"outcome"],"proved"]}]],
    table[{"Balance","Charged","Held","Available","Share of limit"},
      MapThread[Function[{name,v},{name,Style[usd[v[[1]]],violet],Style[usd[v[[2]]],rust],
        Style[usd[v[[3]]],teal],bar[v,r["limitMicros"]]}],{{"Before","Reserved","After"},rows}]],
    table[{"This call","Input tokens","Output tokens","Of which reasoning","Simulated USD"},
      {{"Preflight count",c["countedInput"],"—","—","—"},
       {"Reservation",inputLimit[c["kind"]],c["maxOutput"],"included",usd[c["reservedMicros"]]},
       {"Usage",showCount[c["inputTokens"]],showCount[c["outputTokens"]],showCount[c["reasoningTokens"]],
         If[c["heldMicros"]>0,"unknown",usd[c["chargedMicros"]]]}}],
    line[hint["Balances include earlier calls. The hold covers the full input allowance. Simulated rates per million tokens are $2 for input and $10 for output, including reasoning."]],
    outcome[r,c]
  },Spacings->.78]];

armCalls[r_,pair_,arm_] := Select[Range[Length[r["calls"]]],
  Function[i,With[{c=r["calls"][[i]]},c["pair"]===pair && c["arm"]===arm]]];
summary[r_,pair_,arm_] := With[{calls=r["calls"][[armCalls[r,pair,arm]]]},
  With[{rules=Select[calls,#["kind"]==="rule"&]},
    {Capitalize[arm],Length[rules],Max[Prepend[values[rules,"history"],0]],
      Total[values[rules,"outputTokens"]],Length[calls]-Length[rules],
      Total[values[Drop[calls,Length[rules]],"outputTokens"]],usd[Total[values[calls,"chargedMicros"]]]}]];
paired[r_,pair_,visit_] := Module[{selected},
  selected=Sort[Join[armCalls[r,pair,"feedback"],armCalls[r,pair,"retry"]]];
  Column[{
    title[Row[{"Pair ",pair," of 4    ·    Scripted attempts"}]],
    line["Both arms can repair their rule and finder. Only the feedback arm remembers earlier rule attempts. Neither arm sees earlier finder source when proposing a rule."],
    table[{"Arm","Rule turns","Prior attempts","Rule output","Finder turns","Finder output","Charged"},
      summary[r,pair,#]& /@ {"feedback","retry"}],
    line[hint["Prior attempts shows the largest history count for any rule turn. Rule turns share 24,000 output tokens and finder turns share 8,000. The first turns can each use at most half."]],
    table[{"Call","Arm","Stage","History","Max output","Used","Outcome"},
      Table[With[{c=r["calls"][[k]],i=k},
        {Button[Style[ToString[i],Bold,violet],visit[i],ImageSize->44],Capitalize[c["arm"]],
          Row[{Capitalize[c["kind"]]," ",c["turn"]}],c["history"],c["maxOutput"],showCount[c["outputTokens"]],c["outcome"]}],
        {k,selected}]],
    note["Click a call number for its balance. The fake client supplies the answers, so a difference between arms here says nothing about the value of feedback."]
  },Spacings->.78]];
review[d_,objective_,example_,field_] := With[{s=d[objective][example][field]},
  Column[{
    title[Row[{example/.examples,"    ·    ",Capitalize[field],"    ·    ",StringLength[s]," characters"}]],
    line[Which[
      MemberQ[{"finder","finderRepair"},example],"Both objectives use the same finder prompts. Switch to Initial rule and compare Instructions to see the difference.",
      objective==="warmup","The rehearsal asks for a short proof. A narrow condition is enough if at least one scanner code and legal certificate pass the check.",
      True,"The original objective asks for a condition that covers as many unseen tables as possible. The ledger uses the warm-up prompts."]],
    line[Switch[example,
      "initial","Read the starting request. Does any wording suggest a particular proof method?",
      "repair","Look for the earlier draft and compiler feedback. Can the author locate the error?",
      "feedback","Inspect the information from a prior attempt. Does it reveal a hidden table or hint?",
      "finder","Check which parts of the proposed rule reach the finder. Does the request reveal a target?",
      "finderRepair","Inspect the first finder and its diagnostic. Is there enough feedback to fix the program without learning the target?"]],
    Framed[Pane[Style[s,FontFamily->"Menlo",FontSize->12,FontColor->navy,LineBreakWithin->False],
      {734,290},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,FrameMargins->10,Background->sky],
    line[hint["Exact proposed text for review. Scroll to read it. The notebook never evaluates the text."]]
  },Spacings->.7]];
navigate[r_,i_,move_] := With[{n=Length[r["calls"]]},
  If[n==0,hint["No calls"],Row[{Button["‹",move[Max[1,i-1]],ImageSize->32],
    Slider[Dynamic[i,move],{1,Max[2,n],1},ImageSize->156,ContinuousAction->False,Enabled->(n>1)],
    Button["›",move[Min[n,i+1]],ImageSize->32],hint[Row[{"Call ",i," of ",n}]]},Spacer[8]]]];
panel[$Failed] := Column[{title["The saved rehearsal could not be verified."],
  line["Use a complete checkout with matching metering and prompt files. No data have been evaluated."],mono[folder]}];
panel[data_] := DynamicModule[{d=data,tab="Call ledger",scenario="normal",call=1,pair=1,
  objective="warmup",ex="initial",field="instructions"},
  Column[{
    Row[{Style["FAKE CLIENT",Bold,teal],Spacer[16],hint["Paid calls   0     ·     Spent   $0.00     ·     Approved pairs   0"],Spacer[20],hint[data["model"]]}],
    SetterBar[Dynamic[tab],tabs],
    Dynamic[Switch[tab,
      "Call ledger",Row[{PopupMenu[Dynamic[scenario,(scenario=#;call=1)&],scenarios],
         navigate[run[d,scenario],call,(call=#)&]},Spacer[14]],
      "Paired attempts",Row[{hint["Pair"],SetterBar[Dynamic[pair],Range[4]]},Spacer[9]],
      "Prompt review",Row[{SetterBar[Dynamic[objective],objectives],PopupMenu[Dynamic[ex],examples],
        SetterBar[Dynamic[field],{"instructions"->"Instructions","input"->"Input"}]},Spacer[12]]],
      TrackedSymbols:>{tab,scenario,call}],
    Dynamic[Switch[tab,
      "Call ledger",ledger[run[d,scenario],call],
      "Paired attempts",paired[run[d,"pilot"],pair,(scenario="pilot";call=#;tab="Call ledger")&],
      "Prompt review",review[d,objective,ex,field]],TrackedSymbols:>{tab,scenario,call,pair,objective,ex,field}],
    Tooltip[hint["Local replay     ·     No external requests     ·     No approval or reserve access"],folder]
  },Spacings->.8],UnsavedVariables:>{d}];
MeteredDriverView[] := panel[MeteredDriverData[]];
End[];
EndPackage[];
