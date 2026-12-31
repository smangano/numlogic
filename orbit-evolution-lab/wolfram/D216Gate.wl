(* D2.16. Read recorded outcomes as data and compute short scanner traces.
   The notebook does not execute a submission, a solver or Lean. *)
BeginPackage["OrbitEvolutionLab`D216Gate`"];
D216GateData::usage="D216GateData[] checks the local controls and plan results. Supply a file path to check a copy of the report.";
D216GateView::usage="D216GateView[] compares challenge statements, control verdicts, solver plans and short example orbits.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D213Ingredients.wl"}]];
readerQ=OrbitEvolutionLab`D213Ingredients`Private`readerQ;
price=OrbitEvolutionLab`D213Ingredients`Private`price;
witnessQ=OrbitEvolutionLab`D213Ingredients`Private`witnessQ;
uses=OrbitEvolutionLab`D213Ingredients`Private`uses;
readerTable=OrbitEvolutionLab`D213Ingredients`Private`readerTable;
shape=OrbitEvolutionLab`D213Ingredients`Private`shape;
ordered=OrbitEvolutionLab`D213Ingredients`Private`ordered;
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d216","report.json"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
seedValue=OrbitEvolutionLab`D28Clocks`Private`seedValue;
short=OrbitEvolutionLab`D28Clocks`Private`short;
digest=OrbitEvolutionLab`D28Clocks`Private`digest;
table=OrbitEvolutionLab`D24Evolution`Private`table;
title=OrbitEvolutionLab`D24Evolution`Private`title;
line=OrbitEvolutionLab`D24Evolution`Private`line;
mono=OrbitEvolutionLab`D24Evolution`Private`mono;
hint=OrbitEvolutionLab`D24Evolution`Private`hint;
note=OrbitEvolutionLab`D24Evolution`Private`note;
teal=OrbitEvolutionLab`D24Evolution`Private`teal;
rust=OrbitEvolutionLab`D24Evolution`Private`rust;
violet=OrbitEvolutionLab`D24Evolution`Private`violet;
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;

familiar={7998,315,23649,11502,25902,28350};
outcomes=<|"proved"->"Proved","miss"->"Miss","unsupported"->"Unsupported","rejected"->"Rejected"|>;
colors=<|"proved"->teal,"miss"->navy,"unsupported"->violet,"rejected"->rust|>;
jump[label_,id_,go_,color_:teal] := Button[Style[label,Bold,color],go[id],Appearance->"Frameless"];
verdict[v_] := Style[outcomes[v],Bold,colors[v]];

goals=<|"cycles"->"Cycles","escape"->"Escape","either"->"Either"|>;
formula["cycles"]="Flushes ∧ (∀ x, ∃ i j, i < j ∧ R(x, i) = R(x, j))";
formula["escape"]="∃ x, ∀ B, ∃ t, ∀ s ≥ t,  R(x, s) > B";
formula["either"]="Cycles  ∨  Escape";
scope["cycles"]="Every orbit has equal values at two different ticks. The ticks can depend on the start.";
scope["escape"]="One fixed start eventually stays above every bound. The cutoff time can depend on the bound.";
scope["either"]="The disjunction holds for every valid scanner without identifying which side holds.";
statusText["proved"]="The proof passed the checks for this scanner and this goal.";
statusText["miss"]="The requested search ran without finding a certificate within its limits.";
statusText["unsupported"]="This method does not cover the requested task.";
statusText["rejected"]="The submission failed a gate check. This says nothing about the truth of the requested claim.";
tabs={"Controls","Submission","Claims","Orbit"};
goalOf[c_] := c["task"]["goal"];
resultOf[c_] := c["result"]["status"];
rowsOf[c_] := c["task"]["rows"];
scannerTable[task_] := table[{"State","Bit","Next","Emit"},
  MapIndexed[Join[QuotientRemainder[First[#2]-1,2],#1]&,task["rows"]],Center];
claimView[choice_] := Column[{
  title["Why ask for a side?"],
  line["The host fixes the scanner rows and verifies that the scanner flushes. Write R(x, t) for the value after t ticks from x. All variables below are natural numbers, including zero."],
  note[Column[{Row[{Style[goals[choice],Bold,navy],mono[formula[choice]]},Spacer[18]],
    line[scope[choice]]},Spacings->.5],If[choice==="either",apricot,mint]],
  Switch[choice,
    "cycles",Column[{
      title["What would be too weak?"],
      line["A repeated value on one orbit says nothing about an untested starting value. Even a successful test on every start below a large cutoff leaves infinitely many starts unchecked."],
      line["Equality at two distinct ticks guarantees that this one orbit repeats forever. The scanner is deterministic, so equal values have equal successors."]}],
    "escape",Column[{
      title["What would be too weak?"],
      line["Crossing a bound once leaves open a later return below it. Choosing a different start for each bound would also miss the claim. One start must work for all bounds."],
      line["On the known successor 21566, start at 0. After B + 1 ticks the value is above B and keeps increasing."]}],
    "either",Column[{
      title["A proof that never classifies a scanner"],
      line["Classically, either every orbit has a repeated value or some orbit has none. In the first case Cycles holds."],
      line["In the second case, fix that start and any bound B. Each of the B + 1 values from 0 to B occurs at most once. After their last occurrence, if any, the orbit stays above B. This proves Escape."]}]],
  note["The host requires a proof of one specified side. Proving the disjunction alone would let the same argument pass for every valid table."]
},Spacings->.85];

(* The scanner starts in state zero. Two zero inputs must suffice for every
   state. Increases requires a credit at each state before the low bit drops. *)
flush[rows_,q_] := With[{a=rows[[2 q+1]]},Last[a]+2 Last[rows[[2 First[a]+1]]]];
flushQ[rows_] := And@@Table[With[{a=rows[[2 q+1]]},
  flush[rows,q]===Last[a]+2 flush[rows,First[a]]],{q,0,2}];
creditRows[rows_,w_] := Table[With[{q=Quotient[j-1,2],b=Mod[j-1,2],a=rows[[j]]},
  {q,b,First[a],Last[a],2 b+w[[1+q]],Last[a]+2 w[[1+First[a]]]}],{j,6}];
creditQ[rows_,w_] := Length[w]===3 && VectorQ[w,IntegerQ[#] && #>=0&] && First[w]>=2 &&
  And@@Table[w[[1+q]]<=flush[rows,q],{q,0,2}] && AllTrue[creditRows[rows,w],#[[5]]<=#[[6]]&];
creditsView[rows_,w_] := Column[{
  Row[{hint["State credits w"],mono[Row[w,", "]],hint["Flush limits"],mono[Row[Table[flush[rows,q],{q,0,2}],", "]]},Spacer[12]],
  table[{"State q","Bit b","Next r","Emit d","2b + w(q)","d + 2w(r)"},creditRows[rows,w],Center],
  line["The last column must cover the preceding one on each row. With the flush limits this gives raw output at least 2x + w(0). Dropping the low bit still leaves at least x + 1, since w(0) ≥ 2."]
},Spacings->.5];

(* Replay the small credit search and each price obstruction locally. *)
creditTraceQ[rows_,a_,tr_] := With[{caps=Table[flush[rows,q],{q,0,2}]},
  With[{ws=Tuples[{Range[2,caps[[1]]],Range[0,caps[[2]]],Range[0,caps[[3]]]}]},
    With[{i=FirstPosition[ws,w_List /; creditQ[rows,w],None,{1}]},
      MatchQ[tr,{_Association}] &&
      If[i===None,a===Null && First[tr]["tested"]===Length[ws] && First[tr]["outcome"]==="no_credit",
        AssociationQ[a] && a["credits"]===Extract[ws,i] &&
        First[tr]["tested"]===First[i] && First[tr]["outcome"]==="candidate"]]]];
priceTryQ[rows_,r_] := With[{f=r["reader"],g=r["gap"],w=r["witness"]},
  MemberQ[{1,2},g] &&
  If[r["outcome"]==="state_limit",f===Null && w===Null,
    ListQ[f] && EvenQ[Length[f]] && 2<=Length[f]<=16 && VectorQ[f,IntegerQ[#] && 0<=#<Length[f]/2&] &&
    Switch[r["outcome"],
      "candidate"|"unsat",w===Null,
      "witness",AssociationQ[w] && witnessQ[rows,f,g,w["x"]] && Nest[tick[rows,#]&,w["x"],g]===w["y"],
      _,False]]];
schedule[rows_,p_] := If[KeyExistsQ[p,"ordered"],
  Tuples[{Take[Values[ordered],p["ordered"]],{1,2}}],
  {{If[StringQ[p["reader"]],shape[rows,p["reader"]],p["reader"]],p["gap"]}}];
priceTraceQ[rows_,p_,a_,tr_] := 1<=Length[tr]<=32 && AllTrue[tr,priceTryQ[rows,#]&] &&
  With[{options=schedule[rows,p]},Length[tr]<=Length[options] &&
    Lookup[tr,{"reader","gap"}]===Take[options,Length[tr]] && (a=!=Null || Length[tr]===Length[options])] &&
  If[a===Null,FreeQ[Lookup[tr,"outcome"],"candidate"],
    readerQ[a] && Position[Lookup[tr,"outcome"],"candidate"]==={{Length[tr]}} &&
    Last[tr]["reader"]===a["next"] && Last[tr]["gap"]===a["gap"]];
caseQ[c_] := With[{r=c["result"],k=c["code"]},
  StringQ[c["id"]] && StringQ[c["label"]] && MemberQ[Append[familiar,21566],k] &&
  AssociationQ[c["task"]] && rowsOf[c]===decode[k] && flushQ[rowsOf[c]] &&
  MemberQ[{"cycles","escape"},goalOf[c]] && AssociationQ[c["proposal"]] &&
  AssociationQ[r] && KeyExistsQ[outcomes,r["status"]] && StringQ[r["reason"]] &&
  digest[c["proposal"]]===r["proposal_sha256"] &&
  With[{tr=r["trace"],a=r["args"]},ListQ[tr] && AllTrue[tr,AssociationQ] &&
    If[tr==={},a===Null,Switch[c["proposal"]["kind"],
      "price",priceTraceQ[rowsOf[c],c["proposal"],a,tr],
      "increase",creditTraceQ[rowsOf[c],a,tr],_,False]]]];
published="11013c5a3ed940ab4a2253d2c53b52649e0db23468fcf9f8191d3c9503e5d1fb";
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d216.gate.v1" && MatchQ[d["cases"],{__Association}] &&
  digest[d]===published && DuplicateFreeQ[Lookup[d["cases"],"id"]] && AllTrue[d["cases"],caseQ];
D216GateData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

(* Compare a short path with the exact quantifiers. A single finite prefix
   can show a repeated value but cannot establish permanent escape. *)
orbit[rows_,x_] := NestList[tick[rows,#]&,x,12];
repeat[xs_] := Module[{seen=<||>},
  Do[With[{x=xs[[i+1]]},If[KeyExistsQ[seen,x],Return[{seen[x],i},Module]];seen[x]=i],
    {i,0,Length[xs]-1}];None];
orbitNote["cycles",xs_,_] := With[{pair=repeat[xs]},
  If[pair===None,note["No repeat appears in this prefix. A later repeat is still possible."],
    note[Row[{"At ticks ",First[pair]," and ",Last[pair]," the value is ",short[xs[[1+First[pair]]]],
      ". This proves repetition for this start."}],mint]]];
orbitNote["escape",xs_,b_] := With[{j=FirstPosition[xs,x_Integer /; x>b,None,{1}]},
  If[j===None,note["The displayed orbit has yet to cross this bound."],
    With[{i=First[j]-1},note[Row[{"Tick ",i," first exceeds ",b,". ",
      If[Min[Drop[xs,i]]>b,"It stays above in this view. The claim covers all later ticks.",
        "The orbit falls back to or below the bound."]}]]]]];
orbitView[c_,x_,b_] := Module[{a=c["result"]["args"],priced,xs,goal=goalOf[c]},
  If[x===$Failed,Return[note["Enter a decimal starting value from 0 through 2^256 − 1 and press Return.",apricot]]];
  xs=orbit[rowsOf[c],x];priced=AssociationQ[a] && KeyExistsQ[a,"pay"];
  Column[{
    title[Row[{"Scanner ",c["code"],"      •      ",goals[goal],"      •      ",verdict[resultOf[c]]}]],
    line[scope[goal]],
    orbitNote[goal,xs,b],
    table[{"Tick","Value","Binary width",Which[priced,"Price",goal==="escape","Above B?",True,"Seen before?"]},
      Table[With[{y=xs[[1+i]]},{i,short[y],If[y===0,0,IntegerLength[y,2]],
        Which[priced,price[a,y],goal==="escape",If[y>b,Style["Yes",teal],"No"],
          MemberQ[Take[xs,i],y],Style["Yes",Bold,teal],True,"No"]}],{i,0,12}],Center],
    Which[priced,line[Row[{"Compare prices ",a["gap"],If[a["gap"]===1," tick"," ticks"]," apart. A tie in price alone does not imply equal values."}]],
      c["code"]===21566,line["The scanner adds one. From 0, tick B + 1 starts a tail strictly above B."],
      True,Nothing],
    OpenerView[{"Scanner rows",Column[{scannerTable[c["task"]],
      line["Start in state 0, read low bits first and flush with two zeros. Drop the first emitted bit. Zero has no input bits before the flush."]}]}],
    line[hint["The verdict above belongs to the recorded submission. Changing this illustrative start or bound leaves the verdict unchanged."]]
  },Spacings->.6]];

kindOf[c_] := Lookup[c["proposal"],"kind","—"];
method[c_] := Switch[kindOf[c],"term","Term","increase","Increase",
  "price",If[KeyExistsQ[c["proposal"],"ordered"],"Size order","Price"],"lean","Lean text",_,"Other"];
controlView[cs_,filter_,open_,explain_] := With[{shown=Select[cs,filter==="all" || resultOf[#]===filter&]},
  Column[{
    title["Which submissions proved the exact claim?"],
    line["The host fixes six scanner rows and one goal. A submission can give a proof term or ask a shared solver for a certificate. A solver candidate still needs a separate proof check."],
    Row[{hint["Showing"],Length[shown],hint["of"],Length[cs],hint["controls. A timeout or a tool error invalidates the run."]},Spacer[7]],
    Row[{Button["Why choose one goal?",explain[]],hint["Choose a verdict to inspect its input and the recorded reason."]},Spacer[15]],
    Pane[table[{"Control","Scanner","Goal","Input","Verdict"},
      Table[With[{v=resultOf[c]},{
        Pane[Style[c["label"],12],ImageSize->300],c["code"],goals[goalOf[c]],method[c],
        jump[outcomes[v],c["id"],open,colors[v]]}],{c,shown}]],ImageSize->{765,UpTo[340]},Scrollbars->Automatic],
    table[{"Verdict","Meaning"},
      Table[{verdict[k],Pane[Style[statusText[k],12],ImageSize->560]},{k,Keys[outcomes]}]],
    line[hint["These are checks on familiar inputs and a known successor. They test the interface and its safeguards."]]
  },Spacings->.64]];

(* Proposal strings, including deliberately invalid controls, remain text. *)
proposalView[c_] := OpenerView[{"Submitted JSON and host scanner rows",
  Column[{Pane[mono[ExportString[c["proposal"],"RawJSON"]],ImageSize->{740,UpTo[175]},Scrollbars->Automatic],
    scannerTable[c["task"]]}]}];
witnessView[f_,w_,try_] := With[{x=w["x"],y=w["y"]},
  With[{u=uses[f,x],v=uses[f,y]},
    Column[{
      Row[{Button[Row[{"Trace ",x}],try[x]],hint["Image"],y,hint["Same final state"],First[u]},Spacer[12]],
      table[{"Value","Bit count","Visits to each reader edge"},
        {{x,Total[Last[u]],mono[Row[Last[u],", "]]},{y,Total[Last[v]],mono[Row[Last[v],", "]]}}],
      line["The image is longer and uses every edge at least as often. Positive charges force a price rise. The identical final state keeps the end fee fixed."]
    },Spacings->.48]]];
attemptNames=<|"candidate"->"Candidate","witness"->"Price rises","unsat"->"No fit","state_limit"->"State limit"|>;
priceView[r_,sel_,pick_,try_] := With[{tr=r["trace"],t=r["trace"][[sel]],a=r["args"]},
  Column[{
    line["A plan specifies a reader and stride or asks for readers in size order. The solver fits bit charges from 1 to 8 and final fees from 0 to 8. Search stops at the first candidate."],
    Pane[table[{"Try","States","Stride","Solver","Reader destinations on 0 and 1"},
      Table[With[{u=tr[[i]]},With[{f=u["reader"]},{
        If[i===sel,Style[Row[{"▸ ",i}],Bold,navy],jump[i,i,pick]],
        If[f===Null,"—",Length[f]/2],u["gap"],attemptNames[u["outcome"]],
        If[f===Null,"—",mono[Row[f,", "]]]}]],{i,Length[tr]}]],ImageSize->{745,UpTo[170]},Scrollbars->Automatic],
    Switch[t["outcome"],
      "witness",witnessView[t["reader"],t["witness"],try],
      "unsat",note["This reader and stride had no fit in the tested range. Another plan may succeed."],
      "state_limit",note["The requested memory exceeded the eight-state limit."],
      "candidate",Column[{line["The fitted price must cover the cost of the image after the indicated stride on every input."],
        readerTable[a]},Spacings->.45]]
  },Spacings->.6]];
details[c_,sel_,pick_,try_] := With[{r=c["result"],rows=rowsOf[c]},
  Which[
    r["trace"]=!={} && kindOf[c]==="price",priceView[r,sel,pick,try],
    r["trace"]=!={} && kindOf[c]==="increase",
      Column[{Row[{hint["Credit triples tested"],First[r["trace"]]["tested"]},Spacer[10]],
        If[r["args"]===Null,note["No triple passed. This rules out only this credit argument."],
          creditsView[rows,r["args"]["credits"]]]},Spacings->.5],
    kindOf[c]==="term",OpenerView[{"How the term reaches the checker",Column[{
      line["The submission gives a closed expression as tagged data. The host owns the declaration and its type. Only permitted constants from the challenge and its imports are available."],
      line["The Lean kernel must accept the expression at the exact target. A replay and an axiom audit follow a successful check. A proof of a weaker claim cannot replace the target."]},Spacings->.55]}],
    True,line["The report contains no solver attempts for this submission."]]];
defaultSeed[c_] := If[goalOf[c]==="escape","0","4"];
(* Explanations for the published controls. The gate reports the same
   kernel mismatch for several deliberately different proof types. *)
interpretation=<|
  "half"->"The one-state reader charges one per bit. Halving drops a bit on every positive input.",
  "ordered"->"The size-ordered plan allows four readers at two strides each. Its first candidate already works.",
  "conflict"->"This reader has one state. On input 1 the image 2 adds a zero bit and leaves the end fee unchanged.",
  "memory"->"The proposal supplies the five-state transitions and a stride of two. The solver supplies all charges.",
  "strict"->"The solver tried credit triples. The accepted triple proves a strict increase on every tick, so the start 0 escapes.",
  "direct"->"The submitted term proves the local credit inequalities on 21566. It then proves escape from 0.",
  "weak"->"The term proves only that the scanner flushes. It gives no escaping start.",
  "either"->"This term wraps a valid escape proof in an OR. Its outer type says Cycles or Escape. The host requested Escape alone.",
  "swap"->"The proof concerns 21566. The requested scanner is 7998, which halves the input.",
  "opposite"->"The proof shows escape from 0. The requested claim says every starting value repeats.",
  "change"->"A price proposal adds a field asking to replace Cycles with Escape. Only the host can set the goal.",
  "free"->"The direct interface accepts explicit proof terms as data. It does not accept submitted Lean source.",
  "limit"->"Compiling the requested memory takes more than eight reachable states. No fit is attempted."
|>;
compareView[c_,cs_,open_] := Module[{same=Select[cs,#["proposal"]===c["proposal"]&]},
  If[Length[same]<2,Return[Nothing]];
  Column[{
    title["Same submission, different host task"],
    Row[{hint["Proposal SHA-256"],mono[c["result"]["proposal_sha256"]]},Spacer[9]],
    table[{"Control","Scanner","Goal","Target SHA-256","Result"},
      Table[{If[u===c,Style[u["id"],Bold,navy],jump[u["id"],u["id"],open]],
        u["code"],goals[goalOf[u]],Tooltip[mono[StringTake[u["result"]["target_sha256"],10]<>"…"],
          u["result"]["target_sha256"]],verdict[resultOf[u]]},{u,same}],Center]
  },Spacings->.4]];
submissionView[c_,cs_,sel_,pick_,try_,explain_,open_] := With[{v=resultOf[c],g=goalOf[c]},
  Column[{
    title[Row[{"Scanner ",c["code"],"     •     ",method[c],"     •     ",verdict[v]}]],
    line[Row[{mono[c["id"]],c["label"]},Spacer[14]]],
    Row[{Button[goals[g],explain[g]],mono[formula[g]],Button["See orbit",try[FromDigits[defaultSeed[c]]]]},Spacer[13]],
    note[Column[{line[statusText[v]],line[mono[c["result"]["reason"]]]},Spacings->.4],
      Switch[v,"proved",mint,"rejected",apricot,_,sky]],
    line[interpretation[c["id"]]],
    If[c["id"]==="either",Button["Why reject Either?",explain["either"]],Nothing],
    details[c,sel,pick,try],
    compareView[c,cs,open],
    proposalView[c],
    line[hint["The proposal is displayed as data. All proof verdicts come from the saved run."]]
  },Spacings->.68]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.16 report.",Bold,rust],
  line["Restore examples/d2/d216/report.json and keep D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl beside this viewer."],mono[path]}];
panel[d_,path_] := With[{cs=d["cases"],ds=AssociationThread[Lookup[d["cases"],"id"],d["cases"]]},
  DynamicModule[{tab="Controls",filter="all",id=First[cs]["id"],sel=1,choice="either",seed=defaultSeed[First[cs]],b=4},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Switch[tab,
        "Controls",Row[{hint["Show"],SetterBar[Dynamic[filter],Prepend[Normal[outcomes],"all"->"All"]]},Spacer[10]],
        "Claims",Row[{hint["Statement"],SetterBar[Dynamic[choice],Normal[goals]]},Spacer[10]],
        _,Column[{
          Row[{hint["Control"],PopupMenu[Dynamic[id,(id=#;sel=1;seed=defaultSeed[ds[#]])&],Keys[ds]]},Spacer[10]],
          If[tab==="Orbit",Row[{hint["Start x"],InputField[Dynamic[seed],String,FieldSize->14,ContinuousAction->False],
            SetterBar[Dynamic[seed],{"0","1","4","68"}],hint["Press Return after typing."],
            If[goalOf[ds[id]]==="escape",Row[{hint["Bound B"],SetterBar[Dynamic[b],{0,2,4,8,16}]},Spacer[6]],Nothing]},Spacer[9]],Nothing]
        },Spacings->.6]],TrackedSymbols:>{tab,id}],
      Dynamic[Module[{c=ds[id],open,trace,explain},
        open=(id=#;sel=1;seed=defaultSeed[ds[#]];tab="Submission")&;
        trace=(seed=ToString[#];tab="Orbit")&;
        explain=(choice=#;tab="Claims")&;
        Switch[tab,
          "Controls",controlView[cs,filter,open,(choice="either";tab="Claims")&],
          "Submission",submissionView[c,cs,sel,(sel=#)&,trace,explain,open],
          "Claims",claimView[choice],
          "Orbit",orbitView[c,seedValue[seed],b]]
      ],TrackedSymbols:>{tab,filter,id,sel,choice,seed,b}],
      Tooltip[hint["Local report    •    The driver runs the solvers and Lean separately."],path]
    },Spacings->.7]]];
D216GateView[path_String:reportFile] := panel[D216GateData[path],path];
End[];
EndPackage[];
