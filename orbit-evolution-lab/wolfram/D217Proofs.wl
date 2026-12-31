(* D2.17 · Proofs and sketch completions, with the recorded Lean verdicts.
   All submitted names, types, formulas and programs remain inert data. *)
BeginPackage["OrbitEvolutionLab`D217Proofs`"];
D217ProofsData::usage="D217ProofsData[] checks the public report, declaration references and partial reader traces.";
D217LocalData::usage="D217LocalData[] checks the separate window and low-bit lock examples.";
D217ProofsView::usage="D217ProofsView[] explores the recorded proofs, changed submissions, a clock example and the reader on 315.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D213Ingredients.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d217","report.json"}]];
localFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d217-local.json"}]];
readerQ=OrbitEvolutionLab`D213Ingredients`Private`readerQ;
price=OrbitEvolutionLab`D213Ingredients`Private`price;
witnessQ=OrbitEvolutionLab`D213Ingredients`Private`witnessQ;
uses=OrbitEvolutionLab`D213Ingredients`Private`uses;
readerTable=OrbitEvolutionLab`D213Ingredients`Private`readerTable;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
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
navy=OrbitEvolutionLab`D24Evolution`Private`navy;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;

tabs={"Overview","Proof","Compare","Clock","Reader","Bridge","Windows & locks"};
status[c_] := c["result"]["status"];
trace[c_] := c["result"]["trace"];
sketchQ[c_] := c["proposal"]["kind"]==="sketch";
code[rows_] := FromDigits[Reverse[(2 First[#]+Last[#])& /@ rows],6];
goal[c_] := With[{t=c["task"]},If[t["goal"]==="clock","Clock",
  ToString[code[t["rows"]]]<>"  ·  "<>Capitalize[t["goal"]]]];
color[k_] := Switch[k,"proved",teal,"rejected",rust,_ ,navy];
verdict[c_] := Style[Capitalize[status[c]],Bold,color[status[c]]];
jump[s_,x_,go_,col_:teal] := Button[Style[s,Bold,col],go[x],Appearance->"Frameless"];
detail[c_] := note[Column[{Row[{mono[c["id"]],goal[c],verdict[c]},Spacer[18]],
  Style[c["result"]["reason"],12,navy]},Spacings->.4],
  Switch[status[c],"proved",mint,"rejected",apricot,_,sky]];
source[s_,h_:150,w_:735] := Pane[mono[s],ImageSize->{w,UpTo[h]},Scrollbars->Automatic];
(* Align Wolfram's escaped division signs with Python's compact JSON. *)
json[d_] := StringReplace[ExportString[d,"RawJSON","Compact"->True],"\\/"->"/"];
pretty[d_] := StringReplace[ExportString[d,"RawJSON"],"\\/"->"/"];
digest[d_] := Hash[json[canonical[d]],"SHA256","HexString"];

(* Reconstruct the assignments in lexical order. Reader edges are numbered
   from zero in the archive. Only a positive final trial can supply prices. *)
fillAt[n_,k_,j_] := If[n===1,ConstantArray[0,k],IntegerDigits[j-1,n,k]];
complete[f_,a_] := ReplacePart[f,Thread[Flatten[Position[f,Null]]->a]];
trialQ[rows_,p_,t_,i_] := With[{f=p["reader"],w=t["witness"],a=t["fill"]},
  a===fillAt[Length[f]/2,Count[f,Null],i] &&
    Switch[t["outcome"],
      "candidate"|"unsat",w===Null,
      "witness",AssociationQ[w] && witnessQ[rows,complete[f,a],p["gap"],w["x"]] &&
        Nest[tick[rows,#]&,w["x"],p["gap"]]===w["y"],_,False]];
planQ[c_] := Module[{p=c["proposal"],tr=trace[c],a=c["result"]["args"],s,k,ts,r},
  If[!MatchQ[tr,{_Association}],Return[False]];
  s=First[tr];ts=s["trials"];k=s["tested"];r=p["reader"];
  ListQ[r] && EvenQ[Length[r]] && 2<=Length[r]<=16 && MemberQ[r,Null] &&
    AllTrue[r,#===Null || (IntegerQ[#] && 0<=#<Length[r]/2)&] &&
    s["holes"]===Flatten[Position[r,Null]]-1 && s["total"]===(Length[r]/2)^Count[r,Null] &&
    s["limit"]===p["limit"] && 1<=k<=Min[s["total"],s["limit"]] && Length[ts]===k &&
    And@@MapIndexed[trialQ[c["task"]["rows"],p,#1,First[#2]]&,ts] &&
    If[s["outcome"]==="candidate",
      status[c]==="proved" && Position[Lookup[ts,"outcome"],"candidate"]==={{k}} &&
      readerQ[a] && a["gap"]===p["gap"] && a["next"]===complete[r,Last[ts]["fill"]],
      status[c]==="miss" && a===Null && FreeQ[Lookup[ts,"outcome"],"candidate"] &&
      k===Min[s["limit"],s["total"]] && s["outcome"]===If[k===s["total"],"exhausted","limit"]]];
names[tr_] := #["name"]& /@ tr;
proofQ[c_] := With[{tr=trace[c]},
  ListQ[tr] && DuplicateFreeQ[names[tr]] &&
    (status[c]=!="proved" || (tr=!={} && Last[tr]["kind"]==="goal")) &&
    And@@MapIndexed[Function[{t,i},MemberQ[{"def","lemma","goal"},t["kind"]] &&
      StringQ[t["name"]] && StringQ[t["statement"]] && MatchQ[t["lines"],{___String}] &&
      MatchQ[t["uses"],{___String}] && SubsetQ[names[Take[tr,First[i]-1]],t["uses"]]],tr]];
caseQ[c_] := StringQ[c["id"]] && StringQ[c["label"]] && StringQ[c["result"]["reason"]] &&
  digest[c["proposal"]]===c["result"]["proposal_sha256"] &&
  MemberQ[{"cycles","escape","clock"},c["task"]["goal"]] && If[sketchQ[c],planQ[c],proofQ[c]];
published="41674aa06442d7fbe88bd2264bb9071dc987c83ced76f772325ecdb80bdc6537";
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d217.proofs.v1" &&
  MatchQ[d["cases"],{__Association}] && DuplicateFreeQ[Lookup[d["cases"],"id"]] && AllTrue[d["cases"],caseQ];
D217ProofsData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^20 || FileHash[path,"SHA256","HexString"]=!=published,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

overview[cs_,open_,compare_] := Column[{
  title["What can a proposal contribute?"],
  line["The lab specifies the conclusion. A proof can supply definitions, intermediate lemmas and the argument connecting them. A reader sketch instead leaves selected transitions for the solver to complete."],
  Row[{Button["Compare clock proofs",compare["broken"]],Button["Try the partial reader",open["sketch"]],
    hint["Select any control below."]},Spacer[14]],
  Pane[table[{"Control","Task","Proposal","Verdict"},Table[{
    jump[c["id"],c["id"],open],goal[c],Pane[Style[c["label"],12],ImageSize->320],verdict[c]},{c,cs}]],
    ImageSize->{765,UpTo[360]},Scrollbars->Automatic],
  note["These public controls are hand-written. They test which arguments the language can express and what the checker rejects. They do not measure independent discovery."],
  line[hint["A rejection concerns a submitted argument. A miss concerns a bounded search. Neither result refutes the mathematical claim."]]
},Spacings->.75];

(* These links follow direct references in the submitted proof. They do not
   assert that every referenced lemma is mathematically necessary. *)
itemName[t_] := If[t["kind"]==="goal","Goal",t["name"]];
explanations=<|
  "reading"->"Read the label of the value at tick j. This definition joins the trajectory s to the label function p.",
  "phase"->"Induct on the tick. The label after i steps must be the starting label plus i, reduced modulo the clock size.",
  "cancel"->"Restoring the original label means the number of steps is a multiple of the clock size.",
  "size"->"Assign the price 2x + 1. A bound on this price immediately bounds x.",
  "copies"->"Before dropping the low bit, this scanner copies the input. Strong induction removes one bit at a time.",
  "drop"->"Dropping the low bit halves the value with rounding down. Its price cannot increase.",
  "cap"->"A general induction shows that every term of a nonincreasing sequence is at most its initial term.",
  "bounded"->"Apply cap to the price along the orbit. Since the price is 2x + 1, every value is bounded by the start.",
  "credit"->"Subtract the state number from two. The resulting credit will give a lower bound on the scanner output.",
  "initial"->"Check the lower bound on the empty input in each of the three scanner states.",
  "edge"->"Check one inequality per bit and state. This relates the current credit to the next one.",
  "lower"->"Use the empty input and the six local inequalities to extend the bound to every input by strong induction.",
  "growth"->"The initial credit of two gives at least one unit of growth after the low bit is dropped.",
  "orbit"->"Induction from zero gives a lower bound at every tick. At tick t the orbit is at least t.",
  "ceiling"->"Take the larger of the current price and the next one. The two-tick price inequality implies that this ceiling cannot rise on any single tick.",
  "clock"->"Apply phase to the label readings, use the return at n and invoke cancel.",
  "cycles"->"A bounded orbit visits only finitely many values. Two distinct ticks must have equal values.",
  "escape"->"For any bound B the orbit from zero stays above B from tick B + 1 onward."|>;
meaning[c_,t_] := Which[
  c["id"]==="broken" && t["name"]==="phase","The modified formula adds one even at tick zero. Try starting at label 2 on a three-position clock. It incorrectly predicts label 0 at the start.",
  c["id"]==="swap" && t["kind"]==="goal","The growth argument concludes escape from zero. The changed task asks for repetition from every start.",
  c["id"]==="stride" && MemberQ[{"ceiling","drop"},t["name"]],"The edited definition keeps only the current price. From 4 on 315, one tick raises the price from 4 to 6. This step cannot establish a one-tick bound.",
  c["id"]==="bridge" && t["name"]==="drop","The new pair keeps the middle price. The last price cannot exceed the first, so the maximum cannot rise.",
  MemberQ[{"bridge","stride"},c["id"]] && t["name"]==="bounded","The intended argument uses cap to bound every price by the initial ceiling. A word with that price has at most that many bits.",
  True,Lookup[explanations,If[t["kind"]==="goal",c["task"]["goal"],t["name"]],"Look at the supplied argument and its dependencies."]];
failure[c_] := With[{hits=StringCases[c["result"]["reason"],
    StartOfString~~u:WordCharacter..~~", proof line "~~j:DigitCharacter..~~":" :> {u,FromDigits[j]}]},
  First[hits,{None,0}]];
initial[c_] := First[FirstPosition[names[trace[c]],First[failure[c]],{1}]];
leanLines[c_,t_] := With[{err=failure[c]},
  Pane[Grid[MapIndexed[Function[{s,i},With[{k=First[i]},
    {If[err==={t["name"],k},Style[Row[{"▸ ",k}],Bold,rust],hint[k]],mono[s]}]],t["lines"]],
    Alignment->{{Right,Left},Center},Spacings->{1,.36}],ImageSize->{735,UpTo[190]},Scrollbars->Automatic]];
declaration[c_,t_] := With[{p=c["proposal"]},
  If[t["kind"]==="goal",p["proof"],SelectFirst[Join[p["defs"],p["lemmas"]],#["name"]===t["name"]&]]];
links[{},_,_]:=hint["—"];
links[names_,tr_,pick_] := Row[Table[jump[u,First[FirstPosition[Lookup[tr,"name"],u]],pick,violet],{u,names}],Spacer[12]];
target[c_] := OpenerView[{"What must the final argument prove?",Switch[c["task"]["goal"],
  "clock",line["Suppose the label of a value starts below g and advances by one modulo g at each step through tick n. If the initial value returns at tick n, then g divides n."],
  _,Column[{line[If[c["task"]["goal"]==="cycles",
      "The scanner flushes correctly. From every start there exist two different ticks with equal values.",
      "There exists one start whose orbit eventually stays above each bound. The cutoff time may depend on the bound."]],
    table[{"State","Bit","Next","Emit"},MapIndexed[Join[QuotientRemainder[First[#2]-1,2],#1]&,c["task"]["rows"]],Center],
    line[hint["The scanner starts in state 0, reads low bits first and finishes with two zero bits. It drops the first emitted bit."]]}]]}];
proofView[c_,j_,mode_,pick_,compare_,demo_] := Module[{tr=trace[c],t,children,d},
  If[tr==={},Return[Column[{detail[c],target[c],line["This proposal has no rendered proof steps."],
    source[pretty[c["proposal"]],240]}]]];
  t=tr[[j]];d=declaration[c,t];
  children=Select[tr,MemberQ[#["uses"],t["name"]]&];
  Column[{
    detail[c],target[c],
    Row[{title["Declarations"],hint["Click a name or a dependency to inspect it."],
      If[c["task"]["goal"]==="clock",Button["Try the clock",demo["Clock"]],Nothing],
      If[KeyExistsQ[c["proposal"],"using"],Button["Try the prices",demo["Bridge"]],Nothing],
      If[MemberQ[Flatten[comparePairs],c["id"]],Button["Compare",compare[c["id"]]],Nothing]},Spacer[14]],
    Pane[table[{"Order","Kind","Name","Uses"},
      Table[With[{q=tr[[i]]},{i,Capitalize[q["kind"]],
        If[i===j,Style[Row[{"▸ ",itemName[q]}],Bold,navy],jump[itemName[q],i,pick]],
        links[q["uses"],tr,pick]}],{i,Length[tr]}]],ImageSize->{760,UpTo[190]},Scrollbars->Automatic],
    Row[{title[itemName[t]],hint["Used by"],links[names[children],tr,pick]},Spacer[12]],
    line[meaning[c,t]],
    If[mode==="Lean",Column[{source[t["statement"],73],leanLines[c,t]},Spacings->.2],
      source[pretty[d],230]],
    If[KeyExistsQ[c["proposal"],"using"],
      OpenerView[{"What did the solver supply?",Column[{
        line["The fitted reader gives a price P. Lean checks two local facts before the submitted proof uses them."],
        table[{"Fact","Statement"},{{mono["dropCost"],"P after two ticks is at most P now."},
          {mono["fitsCost"],"A value x is smaller than 2 raised to P(x)."}}],
        line["The definition of ceiling, the induction and the argument for a repeat come from the submitted program."],
        source[json[c["proposal"]["using"]]]
      }]}],Nothing],
    line[hint["Uses lists direct references in this submission. A different argument may avoid them. Lean prefixes local names with u_."]]
  },Spacings->.6]];

(* Find the first changed input, independently of the saved verdict. *)
difference[a_,b_,path_:{}] := Module[{keys},
  Which[
    SameQ[a,b],None,
    AssociationQ[a] && AssociationQ[b],
      keys=Union[Keys[a],Keys[b]];
      With[{key=SelectFirst[keys,a[#]=!=b[#]&]},difference[a[key],b[key],Append[path,key]]],
    ListQ[a] && ListQ[b],
      With[{j=SelectFirst[Range[Min[Length[a],Length[b]]],a[[#]]=!=b[[#]]&,Min[Length[a],Length[b]]+1]},
        difference[If[j<=Length[a],a[[j]],Missing[]],If[j<=Length[b],b[[j]],Missing[]],Append[path,j]]],
    True,{path,a,b}]];
input[c_] := KeyTake[c,{"task","proposal"}];
valueText[x_] := If[MissingQ[x],"Absent",If[StringQ[x],x,json[x]]];
comparePairs={{"clock","broken"},{"clock","missing"},{"escape","swap"},{"sketch","short"},{"bridge","stride"}};
comparison[a_,b_,open_] := With[{change=difference[input[a],input[b]]},
  Column[{
    title["What changed between the two checks?"],
    table[{"Control","Task","Verdict","Recorded reason"},
      Table[{jump[c["id"],c["id"],open],goal[c],verdict[c],Pane[Style[c["result"]["reason"],12],ImageSize->370]},{c,{a,b}}]],
    If[change===None,note["Both checks used the same inputs."],Column[{
      Row[{hint["First difference"],mono[StringRiffle[ToString /@ First[change],"  ›  "]]},Spacer[12]],
      Grid[{Table[Style[c["id"],Bold,navy],{c,{a,b}}],
        {source[valueText[change[[2]]],135,334],source[valueText[change[[3]]],135,334]}},
        Alignment->{Left,Top},Spacings->{1.8,.65},Background->{None,{sky,White}}],
      line[hint["The path numbers count from one. Other differences can occur later in the submissions."]]
    },Spacings->.6]],
    note[Switch[b["id"],
      "missing","The caller still needs a fact that the edited argument no longer supplies. Inspect the declarations of the complete clock proof.",
      "broken","Adding one to the phase already breaks the induction at tick zero. For a three-position clock starting at 2, this formula predicts 0 instead of 2.",
      "swap","The scanner and argument stay fixed. The conclusion shows escape, but the second task asks for repetition from every starting value.",
      "short","Five tries stop before the successful sixth completion. The allowed number of trials can change the outcome of this search.",
      "stride","The fitted price only promises a comparison two ticks apart. Bridge shows how to turn that promise into a one-tick bound.",
      _, "Choose a control above to see its submitted argument."]],
    line[hint["These are saved submissions. Selecting an example leaves the verdicts unchanged."]]
  },Spacings->.85]];

(* The value sequence 0,1,…,n−1,0 assigns one label to each value. The
   return would need to restore the starting label. When n=0 there is no step. *)
segment[g_,p_,n_] := Table[With[{x=If[i===n,0,i]},
  {i,x,Mod[p+x,g],Mod[p+i,g]}],{i,0,n}];
dial[g_,p_,n_] := Module[{u=Mod[p+n,g],point},
  point[i_] := {Sin[2 Pi i/g],Cos[2 Pi i/g]};
  Graphics[{
    {GrayLevel[.81],AbsoluteThickness[1.5],Circle[]},
    {navy,AbsoluteThickness[2],Line[{{0,0},.79 point[u]}]},
    Table[With[{x=point[i]},{Which[i===u,If[u===p,teal,rust],i===p,teal,True,sky],Disk[x,.19],
      Text[Style[i,Bold,14,If[MemberQ[{p,u},i],White,navy]],x]}],{i,0,g-1}],
    {navy,Disk[{0,0},.05]}
  },ImageSize->168,PlotRange->1.24]];
clockView[g_,p_,n_,open_] := With[{tr=segment[g,p,n],q=Quotient[n,g],r=Mod[n,g]},
  Column[{
    title["Can the value return at this tick?"],
    line["Take different values until the last tick and then ask to return to 0. The label of each value is fixed. The clock rule requires the label to advance by one on each step."],
    Row[{dial[g,p,n],Column[{
      Style[Row[{"Value 0 starts at label ",p}],Bold,teal],
      Style[Row[{"At tick ",n," the rule requires label ",Last[tr][[4]]}],Bold,If[r===0,teal,rust]],
      mono[Row[{n," = ",q," × ",g," + ",r}]],
      Button["Inspect the proof",open["clock"]]
    },Spacings->1]},Spacer[28]],
    With[{a=Transpose[tr]},table[Prepend[a[[1]],"Tick"],{
      Prepend[a[[2]],"Value"],Prepend[a[[3]],"Fixed label"],
      Prepend[MapThread[Style[#1,If[#1===#2,teal,rust],Bold]&,{a[[4]],a[[3]]}],"Required label"]},Center]],
    note[Which[n===0,"With no ticks, the value already equals itself. Every positive clock size divides zero.",
      r===0,"The last label agrees with the starting label. The return is consistent with the clock rule.",
      True,"The last label would give value 0 a second, different label. This return is impossible under the clock rule."],
      If[r===0,mint,apricot]],
    line["The theorem assumes a return and proves that g divides n. Even when the clock hand returns to its starting position, a different value may carry that same label."]
  },Spacings->.75]];

trialColor["witness"]=rust;trialColor["candidate"]=teal;trialColor["unsat"]=navy;
trialLabel["witness"]="Price rises";trialLabel["candidate"]="Fitted";trialLabel["unsat"]="No fit";
trialView[shape_,t_,c_] := Switch[t["outcome"],
  "witness",With[{x=t["witness"]["x"],y=t["witness"]["y"]},
    Column[{title[Row[{"A price rise from ",x," to ",y}]],
      table[{"Value","Binary digits","Final state","Visits to each edge"},
        Table[With[{u=uses[shape,i]},{i,Total[Last[u]],First[u],mono[Row[Last[u],", "]]}],{i,{x,y}}]],
      line["Both words have the same final fee. The image uses every edge at least as often, with at least one extra charge. Any positive price must rise."]},Spacings->.55]],
  "candidate",With[{a=c["result"]["args"],xs=NestList[tick[c["task"]["rows"],#]&,4,c["proposal"]["gap"]]},
    Column[{Row[{title["Fitted charges"],hint["Values from 4"],mono[Row[xs," → "]],
      hint["Prices"],mono[Row[price[a,#]& /@ xs," → "]]},Spacer[12]],readerTable[a],
      line["The checked argument compares prices across the full stride. The middle price may be larger than the starting price."]},Spacings->.45]],
  _,note["The solver found no charges in the allowed range on this completed reader. Other choices of transitions can give a fit."]];
readerView[c_,j_,pick_,compare_] := With[{s=First[trace[c]],f=c["proposal"]["reader"]},
  With[{ts=s["trials"],holes=s["holes"]+1,t=s["trials"][[j]]},
    With[{shape=complete[f,t["fill"]]},
      Column[{
        detail[c],
        Row[{title["Which destinations were missing?"],Button["Compare limits",compare["short"]]},Spacer[18]],
        line[Row[{Length[f]-Length[holes]," supplied transitions and ",Length[holes]," blanks give ",
          s["total"]," completions. The lab tried ",s["tested"],". Violet marks a filled destination."}]],
        table[Prepend[Range[0,Length[f]-1],"Edge"],
          {Prepend[Map[If[#===Null,Style["?",Bold,violet],#]&,f],"Given"],
           Prepend[Table[If[MemberQ[holes,i],Style[shape[[i]],Bold,violet],shape[[i]]],{i,Length[f]}],"Filled"]},Center],
        table[{"Try","Assigned states","Result"},Table[With[{z=ts[[i]]},
          {If[i===j,Style[Row[{"▸ ",i}],Bold,navy],jump[i,i,pick]],mono[Row[z["fill"],", "]],
           Style[trialLabel[z["outcome"]],trialColor[z["outcome"]]]}],{i,Length[ts]}]],
        trialView[shape,t,c]
      },Spacings->.6]]]];
(* The same lemma cap applies directly to one-tick halving and to the
   maximum of adjacent prices on 315. Compute the moving window locally. *)
bridgeRows[c_,x_] := With[{xs=NestList[tick[c["task"]["rows"],#]&,x,11]},
  With[{ps=price[c["result"]["args"],#]& /@ xs},
    Table[{i-1,xs[[i]],ps[[i]],ps[[i+1]],Max[ps[[i]],ps[[i+1]]]},{i,11}]]];
bridgeView[c_,x_,j_,inspect_,compare_] := Module[{rows=bridgeRows[c,x],a,b,u,v,w,mark},
  {a,b}=rows[[j+1;;j+2]];{u,v,w}={a[[3]],a[[4]],b[[4]]};
  mark[k_,i_] := If[j<=i<=j+1,Style[k,Bold,teal],k];
  Column[{
    title["Why combine neighboring prices?"],
    line["The reader on 315 guarantees a comparison two ticks apart. A single step can raise the price. Follow the larger of the current price and the next one to get a bound that holds at every step."],
    table[Prepend[Range[0,10],"Tick"],Table[Prepend[
      Table[mark[rows[[i+1,k]],i],{i,0,10}],{"Value","Price now","Price next","Larger price"}[[k-1]]],{k,2,5}],Center],
    Row[{Style[Row[{"At tick ",j}],Bold,navy],mono[Row[{"max(",u,", ",v,") = ",Last[a]}]],
      Style[Row[{"At tick ",j+1}],Bold,navy],mono[Row[{"max(",v,", ",w,") = ",Last[b]}]]},Spacer[14]],
    note[Row[{"The overlapping price ",v," stays in both pairs. The new price ",w,
      " is no higher than ",u,", the price it replaces. Thus ",Last[b]," ≤ ",Last[a],"."}],mint],
    line[If[v>u,"Here the price rises on a single tick. This step rules out using that price alone as a one-tick bound.",
      "Try start 4 at tick 0 to see an increase in the price on a single tick."]],
    title["The same induction works twice"],
    line["The lemma cap bounds any nonincreasing sequence by its first term. Halving uses a price directly. The argument for 315 first builds the larger price above and then applies cap."],
    Row[{Button["cap on halving",inspect["half","cap"]],Button["cap on 315",inspect["bridge","cap"]],
      Button["See ceiling",inspect["bridge","ceiling"]],Button["Wrong stride",compare["stride"]]},Spacer[10]],
    line[hint["The viewer recomputes this short example. The all-input claim depends on the separate proof check."]]
  },Spacings->.75]];

(* A scanner emits one bit per incoming digit. Start one extra layer on
   each of the first g input bits, dropping that layer's first emission.
   Close the stack set under both possible next bits. *)
width[0]=0;
width[x_Integer?Positive] := IntegerLength[x,2];
feed[rows_,stack_,bit_] := Module[{b=bit,new},
  new=Table[With[{step=rows[[1+2 q+b]]},b=Last[step];First[step]],{q,stack}];
  {new,b}];
start[rows_,bits_] := Fold[Function[{s,b},With[{out=feed[rows,s,b]},
  Append[First[out],First[rows[[1+Last[out]]]]]]],{},bits];
tail[rows_,stack_] := Module[{s=stack,b},
  FromDigits[Reverse[Table[{s,b}=feed[rows,s,0];b,{2 Length[stack]}]],2]];
stacks[rows_,g_] := Module[{qs=DeleteDuplicates[Table[
    start[rows,Reverse[IntegerDigits[x,2,g]]],{x,0,2^g-1}]],i=1,s},
  While[i<=Length[qs],Do[s=First[feed[rows,qs[[i]],b]];If[!MemberQ[qs,s],AppendTo[qs,s]],{b,0,1}];i++];
  qs];
windowQ[c_] := Module[{rows=c["task"]["rows"],g=c["proposal"]["gap"],r=First[trace[c]],qs,k,w},
  qs=stacks[rows,g];k=Max[width[tail[rows,#]]& /@ qs];w=r["witness"];
  r["cap"]===k && r["stacks"]===Length[qs] && r["gap"]===g &&
    If[k<=g,status[c]==="proved" && r["outcome"]==="candidate" && w===Null &&
      c["result"]["args"]["stacks"]===qs,
      status[c]==="miss" && r["outcome"]==="miss" && AssociationQ[w] && g<=w["width"] &&
      w["x"]<2^w["width"]<=w["y"] && Nest[tick[rows,#]&,w["x"],g]===w["y"]]];
(* After one tick the k low bits use just k+1 input bits. Check both
   choices of that extra bit at every residue, irrespective of all higher bits. *)
lockQ[c_] := Module[{s=First[trace[c]],rows=c["task"]["rows"],p=c["proposal"],k,n,xs},
  k=s["width"];n=s["period"];xs=s["path"];
  status[c]==="partial" && k===p["width"] && n===p["period"] &&
    Length[xs]===n+1 && s["prefix"]===First[xs]===Last[xs] && FreeQ[Rest[Most[xs]],s["prefix"]] &&
    AllTrue[Partition[xs,2,1],Function[edge,And@@Table[
      Mod[tick[rows,First[edge]+b 2^k],2^k]===Last[edge],{b,0,1}]]]];
localPublished="5e4e7f9b704c5fea899e37a48f9c45979d25327f777c0d265ed634df8ad47025";
D217LocalData[path_String:localFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^20 || FileHash[path,"SHA256","HexString"]=!=localPublished,$Failed,
    With[{d=Import[path,"RawJSON"]},If[d["format"]==="oel.d217.local.v1" &&
      Sort[Lookup[d["cases"],"id"]]==={"low","low2","wide","window"} &&
      AllTrue[d["cases"],digest[#["proposal"]]===#["result"]["proposal_sha256"] &&
        Switch[#["proposal"]["kind"],"window",windowQ[#],"lock",lockQ[#],_,False]&],
      AssociationThread[Lookup[d["cases"],"id"],d["cases"]],$Failed]]],$Failed]];
windowView[c_] := Module[{r=First[trace[c]],g,k,xs,w},
  {g,k}=Lookup[r,{"gap","cap"}];w=r["witness"];
  xs=NestList[tick[c["task"]["rows"],#]&,If[w===Null,153,w["x"]],g];
  Column[{
    detail[c],
    title["Can four ticks widen an input?"],
    line["Compare both scanners from 153, which fits in eight bits. The test requires the value after four ticks to fit in the original width for every input padded to at least four bits."],
    table[{"Tick","Value","Binary","Bits"},MapIndexed[{First[#2]-1,#1,mono[IntegerString[#1,2]],
      Style[width[#1],If[width[#1]>8,rust,teal]]}&,xs]],
    Row[{hint["Reachable stacks"],r["stacks"],hint["Dropped bits"],g,hint["Largest tail in bits"],k},Spacer[12]],
    line["Four scanners process the same bit stream in succession. Their current states form a stack. After all input bits pass, the remaining zeros can still produce output. Compare the maximum length of this tail with the four dropped bits."],
    If[w===Null,
      note["The tail fits. All values at each fourth tick are bounded by the padded width at the start of that sequence. The four sequences cover every tick, so a value must repeat.",mint],
      note["The output 3770 needs twelve bits. This disproves the proposed four-tick width bound. It leaves other repetition arguments open.",apricot]]
  },Spacings->.74]];
lockRows[c_,h_] := With[{s=First[trace[c]],rows=c["task"]["rows"]},
  With[{m=2^s["width"],x=s["prefix"]},
    Transpose[{Range[0,s["period"]],NestList[tick[rows,#]&,x,s["period"]],
      NestList[tick[rows,#]&,x+m h,s["period"]],s["path"]}]]];
lockView[c_,h_] := Module[{s=First[trace[c]],tr=lockRows[c,h],k,a,b},
  k=s["width"];a=First[tr][[3]];b=Last[tr][[3]];
  Column[{
    detail[c],
    title["What returns with the low bits?"],
    line[Row[{"Keep the lowest ",k," bits fixed. The left orbit starts at ",s["prefix"],
      ". The right orbit starts at ",s["prefix"]," + ",2^k," × ",h," = ",a,". Change the upper part H to compare them."}]],
    table[{"Tick","Left value","Right value","Right upper part","Shared low bits"},
      ({#[[1]],#[[2]],#[[3]],Quotient[#[[3]],2^k],
        Style[IntegerString[#[[4]],2,k],Bold,teal,FontFamily->"Menlo"]}& /@ tr),Center],
    note[Row[{"At tick ",s["period"]," the low bits return to ",IntegerString[s["prefix"],2,k],". ",
      If[a===b,"This particular right orbit returns in full too. Try H = 2.",
        Row[{"The right value changes from ",a," to ",b,". Returning low bits alone do not force a full return."}]]}],If[a===b,mint,apricot]],
    line["One tick needs only one extra input bit to compute this low block. For each step in the displayed path, both choices for that extra bit give the same low result."],
    line[hint["Partial means Lean checked the return for every input with this starting residue. The proof leaves entry from other residues and control of the upper bits open."]]
  },Spacings->.74]];
localView[$Failed,_,_] := note["Restore examples/d2/d217-local.json to explore windows and locks.",apricot];
localView[examples_,key_,h_] := With[{c=examples[key]},
  If[c["proposal"]["kind"]==="window",windowView[c],lockView[c,h]]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.17 report.",Bold,rust],
  line["Restore examples/d2/d217/report.json and keep D213Ingredients.wl, D28Clocks.wl and D24Evolution.wl beside the viewer."],mono[path]}];
panel[d_,path_] := With[{cs=d["cases"],ds=AssociationThread[Lookup[d["cases"],"id"],d["cases"]],
    proofs=Lookup[Select[d["cases"],!sketchQ[#]&],"id"],readers=Lookup[Select[d["cases"],sketchQ],"id"],
    pairs=Association[(Last[#]->First[#])& /@ comparePairs],examples=D217LocalData[]},
  DynamicModule[{tab="Overview",id="clock",sel=1,mode="Lean",pair="broken",plan="sketch",trial=1,g=3,p=2,n=5,x=4,j=0,example="low",high=2},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Switch[tab,
        "Proof",Row[{hint["Control"],PopupMenu[Dynamic[id,(id=#;sel=initial[ds[#]])&],proofs],
          hint["Show"],SetterBar[Dynamic[mode],{"Proposal","Lean"}]},Spacer[12]],
        "Compare",Row[{hint["Checks"],PopupMenu[Dynamic[pair],Table[
          u->(pairs[u]<>"  /  "<>u),{u,Keys[pairs]}]]},Spacer[12]],
        "Reader",Row[{hint["Control"],SetterBar[Dynamic[plan,(plan=#;trial=1)&],readers]},Spacer[12]],
        "Bridge",Row[{hint["Start"],SetterBar[Dynamic[x],{1,2,4,68}],hint["Tick"],SetterBar[Dynamic[j],Range[0,9]]},Spacer[9]],
        "Windows & locks",Column[{
          SetterBar[Dynamic[example],{"window"->"Window 7998","wide"->"Window 14247","low"->"Lock 13814","low2"->"Lock 40338"}],
          If[MemberQ[{"low","low2"},example],
            Row[{hint["Upper part H"],SetterBar[Dynamic[high],{0,1,2,3,7,15,31}]},Spacer[12]],Nothing]
        },Spacings->.6],
        "Clock",Column[{
          Row[{hint["Clock size g"],SetterBar[Dynamic[g,(g=#;p=Mod[p,g])&],Range[2,6]],
            hint["Start"],SetterBar[Dynamic[p],Range[0,g-1]]},Spacer[10]],
          Row[{hint["Return tick n"],SetterBar[Dynamic[n],Range[0,12]]},Spacer[10]]
        },Spacings->.5],_,""],TrackedSymbols:>{tab,g,example}],
      Dynamic[Module[{open,compare,inspect},
        open=If[MemberQ[readers,#],plan=#;trial=1;tab="Reader",id=#;sel=initial[ds[#]];tab="Proof"]&;
        inspect=(id=#1;sel=First[FirstPosition[names[trace[ds[id]]],#2,{1}]];tab="Proof")&;
        compare=Function[key,pair=Which[KeyExistsQ[pairs,key],key,MemberQ[Values[pairs],key],
            SelectFirst[Keys[pairs],pairs[#]===key&],True,"broken"];tab="Compare"];
        Switch[tab,
          "Overview",overview[cs,open,compare],
          "Proof",proofView[ds[id],sel,mode,(sel=#)&,compare,(tab=#)&],
          "Compare",comparison[ds[pairs[pair]],ds[pair],open],
          "Clock",clockView[g,p,n,open],
          "Bridge",bridgeView[ds["bridge"],x,j,inspect,compare],
          "Windows & locks",localView[examples,example,high],
          "Reader",readerView[ds[plan],trial,(trial=#)&,compare]]
      ],TrackedSymbols:>{tab,id,sel,mode,pair,plan,trial,g,p,n,x,j,example,high}],
      Tooltip[hint["Offline controls    •    The separate driver runs Lean and the solver."],path]
    },Spacings->.7]]];
D217ProofsView[path_String:reportFile] := panel[D217ProofsData[path],path];
End[];
EndPackage[];
