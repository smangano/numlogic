(* D2.18 · Separate the theorem verdict from the contribution of its proof.
   Saved programs and Lean statements are displayed as inert text. *)
BeginPackage["OrbitEvolutionLab`D218Credit`"];
D218CreditData::usage="D218CreditData[] checks the bundled public cases and the shape of their proof audits.";
D218CreditView::usage="D218CreditView[] explores the proof audits and traces the bit fold on 40338.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D28Clocks.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d218.json"}]];
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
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

tabs={"Results","Proof","Entry","40338","Bit fold","Blocks"};
entryStarts={0,3,4,16,64,112,160,256};
starts={1,9,17,33,65,129,257,525};
ticks=Range[0,10];
status[c_] := c["result"]["status"];
trace[c_] := c["result"]["trace"];
audit[c_] := Lookup[c["result"],"audit",Null];
checked[c_] := AssociationQ[audit[c]];
names[c_] := Lookup[trace[c],"name"];
plan[c_] := If[checked[c],audit[c]["plan"],"—"];
active[c_,t_] := checked[c] && MemberQ[audit[c]["dependencies"],t["name"]];
replaced[c_,t_] := If[checked[c],Lookup[audit[c]["replacements"],t["name"],"—"],"—"];
machine[c_] := If[KeyExistsQ[c["task"],"rows"],
  FromDigits[Reverse[(2 First[#]+Last[#])& /@ c["task"]["rows"]],6],"Clock"];
pretty[d_] := StringReplace[ExportString[d,"RawJSON"],"\\/"->"/"];
digest[d_] := Hash[StringReplace[ExportString[canonical[d],"RawJSON","Compact"->True],"\\/"->"/"],"SHA256","HexString"];
auditQ[c_] := Module[{a=audit[c],tr=trace[c],ids=names[c],live,rr},
  If[!checked[c],Return[!MemberQ[{"proved","partial"},status[c]]]];
  live=a["dependencies"];rr=a["replacements"];
  MemberQ[{"proved","partial"},status[c]] && Last[tr]["kind"]==="goal" &&
    MemberQ[{"none","miss","partial","proved","resource"},a["plan"]] &&
    (a["plan"]==="none")===(!KeyExistsQ[c["proposal"],"using"]) &&
    ListQ[live] && live===Select[DeleteCases[Most[ids],"pending"],MemberQ[live,#]&] &&
    AssociationQ[rr] && Sort[Keys[rr]]===Sort[Cases[tr,t_/;t["kind"]==="lemma" && MemberQ[live,t["name"]]:>t["name"]]] &&
    AllTrue[Values[rr],MemberQ[{"proved","miss","resource"},#]&]];
caseQ[c_] := With[{tr=trace[c]},
  StringQ[c["id"]] && StringQ[c["label"]] && StringQ[c["result"]["reason"]] &&
    digest[c["proposal"]]===c["result"]["proposal_sha256"] &&
    (status[c]==="partial")===KeyExistsQ[c["proposal"],"assuming"] &&
    Count[names[c],"pending"]===Boole[status[c]==="partial"] &&
    MatchQ[tr,{___Association}] && DuplicateFreeQ[names[c]] &&
    And@@MapIndexed[Function[{t,i},MemberQ[{"def","lemma","premise","goal"},t["kind"]] &&
      StringQ[t["name"]] && StringQ[t["statement"]] && MatchQ[t["lines"],{___String}] &&
      MatchQ[t["uses"],{___String}] && SubsetQ[Take[names[c],First[i]-1],t["uses"]]],tr] && auditQ[c]];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d218.credit.v1" &&
  MatchQ[d["cases"],{__Association}] && DuplicateFreeQ[Lookup[d["cases"],"id"]] &&
  SubsetQ[Lookup[d["cases"],"id"],{"bridge","unused","clock","phase"}] && AllTrue[d["cases"],caseQ];
published="8fa51ffaa2ff2dd345c2926b8d76389ae44b4465e36da75cb9d7bec054389183";
D218CreditData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^21 || FileHash[path,"SHA256","HexString"]=!=published,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

jump[s_,x_,go_] := Button[Style[s,Bold,teal],go[x],Appearance->"Frameless"];
badge[s_] := Style[Capitalize[s],Bold,Switch[s,"proved",teal,"rejected"|"resource",rust,"partial",violet,_,navy]];
codePane[s_] := Pane[mono[s],ImageSize->{735,UpTo[180]},Scrollbars->Automatic];
count[c_] := If[checked[c],With[{a=audit[c]["replacements"]},
  Row[{Length[a]," / ",Length[c["proposal"]["lemmas"]]}]],"—"];
results[cs_,inspect_,orbit_] := Column[{
  title["What did the submitted argument add?"],
  line["Compare the checked proof with the same solver plan run alone. Then inspect which lemmas occur in the Lean proof and which of those the arithmetic tactic omega can reprove."],
  Pane[table[{"Case","Machine","Proof","Plan alone","Lemmas used","Reproved"},
    Table[{jump[c["id"],c["id"],inspect],machine[c],badge[status[c]],badge[plan[c]],count[c],
      If[checked[c],Count[Values[audit[c]["replacements"]],"proved"],"—"]},{c,cs}]],
    ImageSize->{760,UpTo[290]},Scrollbars->Automatic],
  line[hint["Lemmas used gives the number Lean depends on out of the number submitted. None means the author supplied no solver plan."]],
  note["On 315 the original bridge, a copy with an unused lemma and the solver plan alone all prove repetition. The extra argument may be useful elsewhere. Here it adds no solved case.",mint],
  Row[{Button["Inspect the unused lemma",inspect["unused"]],Button["See a successful reproof",inspect["clock"]],Button["Explore 40338",orbit[]]},Spacer[14]],
  line["The 40338 submission proves an implication. A separate Lean replay uses earlier library results to supply the two missing premises. The lab keeps the original verdict of Partial. All examples are hand translations."],
  line[hint["Proof use is measured in Lean’s elaborated theorem. The text of a submission can mention facts that disappear from the final proof."]]
},Spacings->.78];

initial[c_] := Switch[c["id"],"unused","discovery","clock","weaken","phase","pending",_,Last[names[c],""]];
label[t_] := If[t["kind"]==="goal","Goal",t["name"]];
used[c_,t_] := Which[!checked[c] || MemberQ[{"goal","premise"},t["kind"]],hint["—"],
  active[c,t],Style["Yes",teal,Bold],True,Style["No",rust,Bold]];
declaration[c_,t_] := With[{p=c["proposal"]},Switch[t["kind"],"goal",p["proof"],"premise",p["assuming"],_,
  SelectFirst[Join[p["defs"],p["lemmas"]],#["name"]===t["name"]&]]];
links[{},_] := hint["None"];
links[us_,go_] := Pane[Row[jump[#, #, go]& /@ us,Spacer[11]],ImageSize->{450,UpTo[50]},Scrollbars->Automatic];
localMessage[c_,t_] := Which[
  !checked[c],c["result"]["reason"],
  t["kind"]==="premise","For 40338 the hand translation assumes that a short ending or permanent block eventually appears (wait), and that each orbit has a ceiling on its height (boundH). A separate Lean replay supplies both claims from the existing library.",
  t["kind"]==="goal","Start here and follow the direct references below. The Used column reports transitive dependencies of the final Lean theorem.",
  !active[c,t],"Lean checked this declaration. The final theorem does not depend on it, even indirectly.",
  t["name"]==="weaken" && replaced[c,t]==="proved","The clock proof uses i + 1 ≤ m to infer i ≤ m. The proposer gives two steps in a chain of inequalities. The arithmetic tactic omega can prove the same claim.",
  t["kind"]==="def","The checked proof or its premise depends on this definition. The replacement test applies only to lemmas.",
  replaced[c,t]==="proved","The arithmetic tactic omega proves this lemma from the same assumptions. Its statement may still be a useful idea.",
  replaced[c,t]==="resource","The local test reached its resource limit. Whether the tactic can prove this statement remains open.",
  True,"The checked proof uses this lemma. The arithmetic tactic omega missed it. A different proof may avoid the lemma entirely."];
(* Keep the selected row on screen even in the longer 40338 argument. *)
window[tr_,name_] := Module[{n=Length[tr],i,j},
  i=First[FirstPosition[Lookup[tr,"name"],name,{n}]];
  j=Clip[i-2,{1,Max[1,n-4]}];
  {i,Take[tr,{j,Min[j+4,n]}]}];
proof[c_,name_,mode_,pick_] := Module[{tr=trace[c],t,p=c["proposal"],i,shown},
  If[tr==={},Return[Column[{title[c["label"]],line[c["result"]["reason"]],codePane[pretty[p]]}]]];
  {i,shown}=window[tr,name];t=tr[[i]];
  Column[{
    Row[{title[c["label"]],badge[status[c]],hint["Plan alone"],badge[plan[c]]},Spacer[12]],
    line[c["result"]["reason"]],
    Row[{hint[Row[{"Declaration ",i," of ",Length[tr]}]],
      If[i===1,Nothing,jump["‹ Previous",tr[[i-1]]["name"],pick]],
      If[i===Length[tr],Nothing,jump["Next ›",tr[[i+1]]["name"],pick]],
      If[name==="accepted",Nothing,jump["Goal","accepted",pick]],
      If[status[c]==="partial" && name=!="pending",jump["Premise","pending",pick],Nothing]},Spacer[15]],
    Pane[table[{"Name","Kind","Used","Reproof"},
      Table[{If[u===t,Style[Row[{"▸ ",label[u]}],Bold,navy],jump[label[u],u["name"],pick]],
        Capitalize[u["kind"]],used[c,u],badge[replaced[c,u]]},{u,shown}]],
        ImageSize->{755,UpTo[175]},Scrollbars->Automatic],
    note[localMessage[c,t]],
    Row[{title[label[t]],hint["Direct references"],links[t["uses"],pick]},Spacer[10]],
    codePane[If[mode==="Lean",StringRiffle[Prepend[t["lines"],t["statement"]],"\n"],pretty[declaration[c,t]]]],
    If[KeyExistsQ[p,"using"],OpenerView[{"View the solver plan",codePane[pretty[p["using"]]]}],Nothing],
    line[hint["Direct references come from the submitted text. Used tracks Lean dependencies across the whole proof. Reproof checks each used lemma with omega."]]
  },Spacings->.65]];

(* The first fold ignores every bit above the lowest 1. It detects
   progress while the orbit is still outside the two alternating phases. *)
zCount[x_] := Fold[1+(1-#2)#1&,0,Reverse[bits[x]]];
entryRows[x_] := With[{xs=NestWhileList[tick[decode[40338],#]&,x,#>0 && !MemberQ[{1,2},Mod[#,4]]&,1,10]},
  MapIndexed[{First[#2]-1,#1,IntegerString[#1,2],Mod[#1,4],zCount[#1]}&,xs]];
entryView[x_,open_] := With[{tr=entryRows[x]},
  Column[{
    title["How does 40338 reach an alternating pair of low bits?"],
    line["For a positive integer, zCount is one plus the number of trailing zeros. It is zero on the empty word. Start at zero and process the digits from high to low. Each 1 resets the count to 1 and each 0 adds one."],
    note[mono["Z(0) = 0        Z(2u + b) = 1 + (1 − b) Z(u)     for 2u + b > 0"]],
    table[{"Tick","Value","Binary","Remainder mod 4","zCount"},
      {#[[1]],#[[2]],mono[#[[3]]],#[[4]],Style[#[[5]],Bold,teal]}& /@ tr],
    note[If[Last[tr][[2]]===0,
      "Zero is fixed. Starting at 3 reaches zero in a single tick.",
      "Each positive multiple of four loses one trailing zero at the next tick. At count 2 the value ends in 10. From there the endings alternate between 10 and 01."],mint],
    Row[{Button["See zCount",open["zCount"]],Button["See entryEven",open["entryEven"]],Button["See entry",open["entry"]]},Spacer[12]],
    line[hint["These are steps in the hand translation. Entry into a two-bit pattern does not by itself force a repeat of the entire number."]]
  },Spacings->.75]];

(* For x ending 10 or 01, u is its quotient by four and k the phase.
   Compile C_u into its two values for k=0,1. This is a right fold on
   low-first bits. The separate low-first charge trace is a cross-check. *)
phase[x_] := Mod[x,2];
upper[x_] := Quotient[x,4];
extend[{c0_,c1_},0] := {c1,1+c1};
extend[{c0_,c1_},1] := {c1,c0};
pairs[u_] := FoldList[extend,{0,0},Reverse[bits[u]]];
defect[x_] := Last[pairs[upper[x]]][[1+phase[x]]];
walk[k_,u_] := FoldList[Function[{state,b},With[{q=First[state]},
  {1-q b,Last[state]+q (1-b)}]],{k,0},bits[u]];
(* The barrier looks only at alternating bit positions. Beyond the top
   bit each missing digit is zero. This gives the base pair (1,0). *)
heights[u_] := Fold[Function[{a,b},{1+Last[a],b (1+First[a])}],{1,0},Reverse[bits[u]]];
height[x_] := heights[upper[x]][[1+phase[x]]];
(* Substitute y = 4u+1 or 4u+2 into V(y) and W(y). Each residue
   corresponds to one permanent block, regardless of the upper bits. *)
event[x_] := Which[x<8,"End",MemberQ[{9,22},Mod[x,32]],"V",MemberQ[{14,21},Mod[x,32]],"W",True,"—"];
values[x_] := NestList[tick[decode[40338],#]&,x,Last[ticks]];
orbit[x_,j_,set_,open_,inspect_,pick_] := Module[{xs=values[x],y,prior},
  y=xs[[j+1]];prior=FirstPosition[Take[xs,j],y,None];
  Column[{
    title["40338   ·   Which count can rise as the number grows?"],
    line["The low two bits alternate between 01 and 10 on these starts. Drop them to get the upper word u. Its defect count depends on the phase of the low bits."],
    table[{"Tick","Value","Binary","Low bits","Phase","u","Defects","Height","Event"},MapIndexed[
      Function[{z,i},With[{n=First[i]-1},
        {If[n===j,Style[Row[{"▸ ",n}],Bold,navy],jump[n,n,set]],z,mono[IntegerString[z,2]],
          Style[IntegerString[Mod[z,4],2,2],violet,Bold],phase[z],upper[z],Style[defect[z],teal,Bold],height[z],event[z]}]],xs]],
    line["Height is the first zero in u at an eligible bit position. Count from the right, starting at 0 and including high padding. In phase 1 inspect positions 0, 2, 4, … and in phase 0 inspect 1, 3, 5, …"],
    Row[{Button[Row[{"Trace defects at tick ",j}],open[]],Button["See height",pick["height"]],Button["See event",pick["event"]],
      Button["Inspect the partial proof",inspect["phase"]]},Spacer[12]],
    note[If[prior===None,
      Row[{"Tick ",j," has a new value in this trace. From 65 the count reaches zero at tick 2 but the height can still rise."}],
      Row[{"Tick ",j," repeats tick ",First[prior]-1,". The deterministic machine now repeats this whole segment."}]],mint],
    line[hint["An event is a short ending (value below 8) or a permanent block V or W. This sample cannot establish that every orbit reaches an event or has bounded height."]]
  },Spacings->.64]];
foldView[x_,j_,orbit_,pick_] := Module[{y=values[x][[j+1]],u,k,ws,a,ds},
  u=upper[y];k=phase[y];ws=walk[k,u];a=pairs[u];ds=bits[u];
  Column[{
    title[Row[{"The same number counted in two directions   ·   Tick ",j}]],
    Row[{hint["Value"],y,hint["Low bits"],mono[IntegerString[Mod[y,4],2,2]],
      hint["Initial phase k"],k,hint["Upper word u"],mono[If[u===0,"Empty",IntegerString[u,2]]],
      hint["Defects"],Style[defect[y],Bold,teal]},Spacer[9]],
    line["From the low end, start at k. A 1 flips the state. A 0 adds the old state to the count and sets the state to 1. Zero as an entire input is the empty word."],
    line["From the high end, store both possible answers for the word so far. Attach one new low bit b at a time. Each pair records the count starting at 0 and at 1."],
    note[Column[{mono["C(0, k) = 0"],mono["C(2v + b, k) = k (1 − b) + C(v, 1 − k b)     for 2v + b > 0"]}]],
    If[ds==={},line["No upper bits remain. Both initial states give zero."],
      Grid[{{Style["Read low bit first",Bold,navy],Style["Build the counting function",Bold,navy]},
        {Pane[table[{"Bit","State","Charge","Total"},Table[With[{q=ws[[i,1]],b=ds[[i]]},
          {mono[b],Row[{q," → ",ws[[i+1,1]]}],q (1-b),ws[[i+1,2]]}],{i,Length[ds]}],Center],
          ImageSize->{318,UpTo[190]},Scrollbars->Automatic],
         Pane[table[{"Word","C( · , 0)","C( · , 1)"},Table[
           {mono[IntegerString[Quotient[u,2^(Length[ds]-i)],2]],
            Sequence@@MapIndexed[If[i===Length[ds] && First[#2]===k+1,Style[#1,teal,Bold],#1]&,a[[i+1]]]},
           {i,Length[ds]}],Center],ImageSize->{401,UpTo[190]},Scrollbars->Automatic]}},
        Alignment->{Left,Top}]],
    note[Row[{"The running total ends at ",Last[Last[ws]],". The final pair is (",Row[Last[a],", "],
      "). Selecting the answer for phase ",k," gives ",defect[y],"."}],mint],
    Row[{Button["Return to the orbit",orbit[]],Button["See dRead",pick["dRead"]],hint["Wolfram computes both traces locally."]},Spacer[14]]
  },Spacings->.76]];
(* Remove a permanent 3-bit block. The two orbits are evaluated
   separately, so their agreement after stripping is visible at every row. *)
attach["V",y_] := 8 y+5 Mod[y,4]-4;
attach["W",y_] := 8 y+7-Mod[y,4];
blockRows[letter_,y_] := With[{short=values[y],full=values[attach[letter,y]]},
  MapThread[Function[{a,b},{a,b,attach[letter,a],defect[a],defect[b],height[a],height[b]}],{short,full}]];
blocks[letter_,y_,pick_] := With[{tr=Take[blockRows[letter,y],7],v=letter==="V"},
  Column[{
    title["Why does the proof need two ways to measure progress?"],
    line[Row[{"Write ",letter," for a permanent three-bit block. From ",y,", inserting this block gives ",
      attach[letter,y],". Run both values independently. At each tick compare the longer orbit with what you get by restoring the block to the shorter one."}]],
    table[{"Tick","Short","Long","Restored","Defects","Height"},MapIndexed[
      Function[{r,i},{First[i]-1,r[[1]],r[[2]],Style[r[[3]],If[r[[2]]===r[[3]],teal,rust]],
        Style[Row[{r[[5]]," → ",r[[4]]}],Bold,If[v,teal,navy]],
        Style[Row[{r[[7]]," → ",r[[6]]}],Bold,If[v,navy,teal]]}],tr],Center],
    line[hint["Arrows show the effect of removing the block at that tick, from the long word to the short word."]],
    note[If[v,
      "Removing V reduces the defect count by one. The shorter orbit can now use the induction hypothesis for fewer defects, even if it needs a new height bound.",
      "Removing W leaves the defect count unchanged. It lowers every later height by three. Given a ceiling m for the long orbit, the short one has a ceiling of m − 3. This supplies the second induction."],mint],
    Row[jump[#, #, pick]& /@ If[v,{"runV","DV","shrink","close"},{"runW","DW","HW","shorter","shrink","close"}],Spacer[14]],
    line["Both arguments depend on the two premises. The wait must end at a short value or a removable block, and an orbit must have a finite height bound before we can count it down."]
  },Spacings->.76]];
panel[$Failed,path_] := Column[{Style["Could not verify the D2.18 report.",Bold,rust],
  line["Restore examples/d2/d218.json and keep D28Clocks.wl and D24Evolution.wl beside the notebook."],mono[path]}];
panel[d_,path_] := With[{cs=d["cases"],ds=AssociationThread[Lookup[d["cases"],"id"],d["cases"]]},
  DynamicModule[{tab="Results",id="unused",sel="discovery",mode="Lean",x=65,j=2,start=64,letter="V",seed=65},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Switch[tab,
        "Proof",Row[{hint["Case"],PopupMenu[Dynamic[id,(id=#;sel=initial[ds[#]])&],Keys[ds]],
          hint["Declaration"],PopupMenu[Dynamic[sel],names[ds[id]]],
          SetterBar[Dynamic[mode],{"Lean","Proposal"}]},Spacer[11]],
        "Blocks",Row[{hint["Block"],SetterBar[Dynamic[letter],{"V","W"}],
          hint["Short start"],SetterBar[Dynamic[seed],{1,2,5,6,9,22,65}]},Spacer[11]],
        "Entry",Row[{hint["Start"],SetterBar[Dynamic[start],entryStarts]},Spacer[12]],
        "40338"|"Bit fold",Column[{
          Row[{hint["Start"],SetterBar[Dynamic[x],starts]},Spacer[12]],
          Row[{hint["Tick"],SetterBar[Dynamic[j],ticks]},Spacer[12]]},Spacings->.4],
        _,""],TrackedSymbols:>{tab,id}],
      Dynamic[Module[{inspect,orbitTab,measure},
        inspect=(id=#;sel=initial[ds[#]];tab="Proof")&;
        orbitTab=Function[{},tab="40338"];
        measure=(id="phase";sel=#;tab="Proof")&;
        Switch[tab,
          "Results",results[cs,inspect,orbitTab],
          "Proof",proof[ds[id],sel,mode,(sel=#)&],
          "Entry",entryView[start,measure],
          "Blocks",blocks[letter,seed,measure],
          "40338",orbit[x,j,(j=#)&,Function[{},tab="Bit fold"],inspect,measure],
          "Bit fold",foldView[x,j,orbitTab,measure]]
      ],TrackedSymbols:>{tab,id,sel,mode,x,j,start,letter,seed}],
      Tooltip[hint["Offline public examples    •    Lean and solver checks run separately."],path]
    },Spacings->.75]]];
D218CreditView[path_String:reportFile] := panel[D218CreditData[path],path];
End[];
EndPackage[];
