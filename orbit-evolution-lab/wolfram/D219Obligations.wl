(* D2.19 · Explore saved Lean deletion checks and open assumptions.
   Proof text is displayed as inert data. The bit comparison is local. *)
BeginPackage["OrbitEvolutionLab`D219Obligations`"];
D219ObligationsData::usage="D219ObligationsData[] loads and validates the bundled D2.19 public controls.";
D219ObligationsView::usage="D219ObligationsView[] compares lemma deletions and the claims that remain to be proved.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D24Evolution.wl"}]];
canonical=OrbitEvolutionLab`D24Evolution`Private`canonical;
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
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
apricot=OrbitEvolutionLab`D24Evolution`Private`apricot;
tabs={"Results","Deletion","Obligations","Two heights"};
jump[label_,key_,go_] := Button[Style[label,Bold,teal],go[key],Appearance->"Frameless"];
pane[text_,h_:110] := Pane[mono[text],ImageSize->{725,UpTo[h]},Scrollbars->Automatic];
pretty[d_] := StringReplace[ExportString[d,"RawJSON"],"\\/"->"/"];

(* A visible difference between two apparently similar height bounds.
   Fold from the high end, keeping both possible states. The common base
   (1,0) accounts for a zero just past the last actual digit. *)
measure[u_,phase_,stop_] := Fold[
  Function[{tail,b},{1+Last[tail],If[stop,b,1](1+First[tail])}],
  {1,0},If[u===0,{},IntegerDigits[u,2]]][[phase+1]];
family[n_,phase_] := Module[{u=2^n,x,d,h,w},
  x=4u+2-phase;d=IntegerLength[u,2];
  h=measure[u,phase,True];w=measure[u,phase,False];
  {x,u,d,h,w}];
powers=Range[2,12];
chip[v_,fg_,bg_] := Item[Pane[Style[v,12,Bold,fg],ImageSize->{26,21},Alignment->Center],Background->bg];
wires[n_,phase_] := Module[{ix=Reverse[Range[0,n]],h=measure[2^n,phase,True]},
  Grid[{
    Prepend[hint /@ ix,hint["Position"]],
    Prepend[Map[chip[Boole[#===n],navy,sky]&,ix],mono["Upper word"]],
    Prepend[Map[If[OddQ[#+phase],chip["✓",teal,mint],chip["·",navy,White]]&,ix],hint["Eligible"]],
    Prepend[Map[Which[#===h,chip["0",White,teal],#<h,chip["←",teal,mint],True,chip["·",navy,White]]&,ix],
      Style["First eligible zero",Bold,teal]],
    Prepend[Map[chip["←",rust,apricot]&,ix],Style["All digits",Bold,rust]]},
    Alignment->{{Left,{Center}},Center},Spacings->{.5,.3}]];
bar[label_,v_,c_] := {Style[label,Bold,c],Graphics[
    {{sky,Rectangle[{0,0},{14,1}]},{c,Rectangle[{0,0},{v,1}]}},
    PlotRange->{{0,14},{0,1}},AspectRatio->1/24,ImageSize->355,PlotRangePadding->None],
    Style[v,15,Bold,c]};
comparison[n_,phase_,inspect_] := Module[{x,u,d,h,w},
  {x,u,d,h,w}=family[n,phase];
  Column[{
    title["40338    ·    When does a height bound already imply repetition?"],
    line[Row[{"The low pair ",mono[IntegerString[Mod[x,4],2,2]]," gives phase ",phase,
      ". The upper word is 2^",n," = ",u,". Together they form ",Style[x,Bold,navy],
      ". Each choice of n gives a different input."}]],
    wires[n,phase],
    line[hint[Row[{"Start at the right. For phase ",phase,", a check mark means position plus phase is odd. The original rule stops at the first eligible zero. The changed rule keeps going."}]]],
    Grid[{bar["First eligible zero",h,teal],bar["Changed height",w,rust]},
      Alignment->{Left,Center},Spacings->{1.25,.55}],
    line[Row[{"The upper word has ",d," digits. The changed rule counts all of them",
      If[w>d," plus one for padding.",". Its padding contribution is zero."]}]],
    note[Row[{"Move the highest 1 left. With this low pair, the original height stays at ",h,
      " for every n ≥ 2, even as the value grows without bound."}],mint],
    line["A separate Lean check shows that a ceiling on the changed height bounds the digit count and forces repetition for these phases. The entry lemma, addition of run times and fixed point at zero cover all starts. The ceiling itself still needs a proof."],
    line[Row[{Style["Counterexample    ",Bold,rust],"The original rule gives height 0 at x = 9. The size estimate x < 4 × 2^height would require 9 < 4."}]],
    Row[{Button["Original obligation",inspect["phase"]],Button["Changed obligation",inspect["width"]]},Spacer[14]],
    line[hint["This comparison varies the input. It makes no claim that these values occur on a single orbit."]]
  },Spacings->.72]];

(* Read only the exact reviewed offline snapshot and check the links
   needed by the viewer. Claims, answers and proof steps stay inert. *)
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d219.json"}]];
published="35906ceefdd5f3b2ec052201f50112fe804805ed7575db2718b3d91630f040ec";
ids={"idle","assume","void","phase","width","half"};
names=<|"idle"->"Idle lemma","assume"->"Assume the goal","void"->"Assume False",
  "phase"->"Original height","width"->"Changed height","half"->"Halving"|>;
states={"survives","breaks","blocked","resource"};
deletions[c_] := c["result"]["deletions"];
debts[c_] := c["result"]["obligations"];
audit[c_] := c["result"]["audit"];
status[c_] := c["result"]["status"];
solved[c_] := c["result"]["coverage"];
shortcut[c_] := c["result"]["shortcut"];
answers[c_] := Lookup[c,"answers",{}];
machine[c_] := FromDigits[Reverse[(2 First[#]+Last[#])& /@ c["task"]["rows"]],6];
stored[c_,key_] := SelectFirst[c["result"]["trace"],#["name"]===key&,None];
digest[d_] := Hash[StringReplace[ExportString[canonical[d],"RawJSON","Compact"->True],"\\/"->"/"],"SHA256","HexString"];
hashQ[s_] := StringQ[s] && StringMatchQ[s,RegularExpression["[0-9a-f]{64}"]];
caseQ[c_] := Module[{r=c["result"],d=deletions[c],os=debts[c],ans=answers[c],keys,claimKeys,closedKeys},
  If[!MemberQ[ids,c["id"]] || !AssociationQ[r] || !AssociationQ[audit[c]] ||
    !MatchQ[d,{___Association}] || !MatchQ[os,{___Association}] || !MatchQ[ans,{___Association}],Return[False]];
  keys=Lookup[d,"name",{}];claimKeys=Lookup[os,"id",{}];
  closedKeys=Cases[os,o_/;o["status"]==="closed":>o["id"]];
  MemberQ[{"proved","partial"},status[c]] && BooleanQ[solved[c]] &&
    digest[c["proposal"]]===r["proposal_sha256"] &&
    DuplicateFreeQ[keys] && Lookup[c["proposal"]["lemmas"],"name",{}]===keys &&
    AllTrue[d,MemberQ[states,#["status"]] && IntegerQ[#["removed"]] && #["removed"]>=0&] &&
    MemberQ[{"none","direct","contradiction","miss","resource"},shortcut[c]] &&
    DuplicateFreeQ[claimKeys] && AllTrue[claimKeys,hashQ] &&
    AllTrue[os,MemberQ[{"open","closed"},#["status"]] && StringQ[#["claim"]]&] &&
    Sort[closedKeys]===Sort[Lookup[ans,"id",{}]] && AllTrue[ans,Function[answer,
      With[{goal=SelectFirst[os,#["id"]===answer["id"]&]},AssociationQ[answer["proposal"]] &&
        goal["attempt"]==="proved" && digest[answer["proposal"]]===goal["answer_sha256"]]]] &&
    (status[c]==="partial")===(os=!={}) && solved[c]===(Length[closedKeys]===Length[os])];
reportQ[d_] := AssociationQ[d] && d["format"]==="oel.d219.obligations.v1" &&
  MatchQ[d["cases"],{__Association}] && Sort[Lookup[d["cases"],"id"]]===Sort[ids] &&
  AllTrue[d["cases"],caseQ] && d["width_control"]["counterexample"]===9 &&
  d["width_control"]["phased"]==="proved" && d["width_control"]["with_entry"]==="proved";
D219ObligationsData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2^22 || FileHash[path,"SHA256","HexString"]=!=published,$Failed,
    With[{data=Import[path,"RawJSON"]},If[TrueQ[reportQ[data]],data,$Failed]]],$Failed]];

badge[x_] := Style[Capitalize[x],Bold,Switch[x,
  "proved"|"survives"|"closed"|"yes",teal,"breaks"|"open"|"resource"|"no",rust,_,violet]];
label[x_] := badge[If[TrueQ[x],"yes","no"]];
count[c_,state_] := Count[Lookup[deletions[c],"status",{}],state];
openCount[c_] := Count[Lookup[debts[c],"status",{}],"open"];
results[ds_,inspect_,desk_,compare_] := Column[{
  title["Which claims still need a proof?"],
  line["Follow a case to see what happened when the checker deleted one lemma. For a conditional argument, inspect each obligation and any subsequent answer."],
  table[{"Example","Machine","Original","Survived","Still open","Solved"},Table[With[{c=ds[k]},
    {jump[names[k],k,inspect],machine[c],badge[status[c]],
     If[deletions[c]==={},hint["—"],Row[{count[c,"survives"]," / ",Length[deletions[c]]}]],
     If[debts[c]==={},hint["—"],jump[Row[{openCount[c]," / ",Length[debts[c]]}],k,desk]],label[solved[c]]}],{k,ids}]],
  line[hint["Survived counts successful deletions. Still open counts unresolved assumptions. Solved asks whether this submission and its answers prove the goal. A dash means no test or claim applies."]],
  note["315    ·    A lemma can occur in the proof and still be removable. Inspect the line that names discovery. On this example even the solver plan alone proves repetition.",mint],
  note["7998    ·    The halving argument starts with two assumptions. See how the separate answers change the final result."],
  note["40338    ·    Two submissions use the same words for a height bound. One change to the counting rule alters what that bound tells us.",apricot],
  Row[{Button["Remove discovery",inspect["idle"]],Button["Follow the answers",desk["half"]],
    Button["Compare both heights",compare[]]},Spacer[14]]
},Spacings->.8];

initial[c_] := With[{ks=Lookup[deletions[c],"name",{}]},Which[
  MemberQ[ks,"discovery"],"discovery",MemberQ[ks,"shrink"],"shrink",True,First[ks,""]]];
window[xs_,key_] := Module[{i=First[FirstPosition[Lookup[xs,"name"],key]],first},
  first=Clip[i-2,{1,Max[1,Length[xs]-4]}];
  {i,Take[xs,{first,Min[first+4,Length[xs]]}]}];
affected[c_,k_] := Select[c["result"]["trace"],MemberQ[#["uses"],k]&];
lean[d_] := StringRiffle[Prepend[d["lines"],d["statement"]],"\n"];
afterNote[s_] := Switch[s,
  "survives","The remaining proof checked after this deletion. Another deletion could change the result. Test each from the original argument.",
  "breaks","The remaining argument failed this check. A different proof might omit the same lemma.",
  "blocked","This deletion could not preserve the statements required for comparison.",
  "resource","The test exhausted its budget. Whether the edited proof works remains unknown."];
deletion[c_,key_,mode_,select_,desk_] := Module[{ds=deletions[c],t,affectedSteps,i,part,rec,uses,adj},
  If[ds==={},Return[Column[{title[names[c["id"]]],line["This submission has no lemma deletion records."],
    Button["Inspect the obligations",desk[c["id"]]]}]]];
  {i,part}=window[ds,key];rec=ds[[i]];t=stored[c,key];uses=affected[c,key];
  affectedSteps=Flatten[Table[With[{body=Select[z["lines"],
      StringContainsQ[#,RegularExpression["\\bu_"<>key<>"\\b"]]&]},
    If[body==={},z["statement"],Prepend[body,"["<>z["name"]<>"]"]]],{z,uses}]];
  adj=Lookup[ds,"name"];
  Column[{
    Row[{title[Row[{machine[c],"    ·    ",names[c["id"]]}]],hint["Original"],badge[status[c]],
      hint["Solved"],label[solved[c]]},Spacer[12]],
    Row[{hint[Row[{"Lemma ",i," of ",Length[ds]}]],If[i>1,jump["‹ Previous",adj[[i-1]],select],Nothing],
      If[i<Length[ds],jump["Next ›",adj[[i+1]],select],Nothing],
      If[debts[c]==={},Nothing,Button["Inspect the obligations",desk[c["id"]]]]},Spacer[14]],
    table[{"Lemma","In proof","Arithmetic","Steps cut","After deletion"},Map[Function[r,With[{k=r["name"]},
      {If[k===key,Style[Row[{"▸ ",k}],Bold,navy],jump[k,k,select]],
       label[MemberQ[audit[c]["dependencies"],k]],badge[Lookup[audit[c]["replacements"],k,"—"]],
       r["removed"],badge[r["status"]]}]],part]],
    line[hint["In proof tracks Lean dependencies. Arithmetic tests the lemma with omega. Steps cut counts whole steps removed elsewhere. Editing one rewrite list can leave this count at zero."]],
    note[If[key==="discovery" && rec["status"]==="survives",
      "The proof saves the result of running zero ticks and never consults it. Removing discovery and the idle step leaves the argument intact.",
      afterNote[rec["status"]]],If[rec["status"]==="survives",mint,sky]],
    title[Switch[mode,"Mentions","Direct mentions in the submitted proof","Lemma","The selected lemma",_,"Submitted steps"]],
    pane[Switch[mode,"Mentions",If[uses==={},"No later declaration names this lemma.",StringRiffle[affectedSteps,"\n"]],
       "Lemma",lean[t],_,pretty[SelectFirst[c["proposal"]["lemmas"],#["name"]===key&]]],155],
    line[hint["Mentions shows direct references in the original text. A deletion can also remove later steps that depend on them."]]
  },Spacings->.72]];

shortcutNote[s_] := Switch[s,
 "none","The submission carries no assumptions.",
 "direct","The assumptions already give the target directly. That target still needs its own proof.",
 "contradiction","An impossible assumption implies any claim. Its truth remains unproved.",
 "miss","The direct check found no immediate shortcut. More involved shortcuts may exist.",
 "resource","The shortcut check ran out of resources. Its result is unknown."];
explain[c_,i_,stage_] := Switch[c["id"],
  "assume","This submission assumes the very repetition theorem it seeks. The host records that theorem as a new obligation, so this submission solves nothing.",
  "void","The proof invokes False.elim. To turn that implication into a proof of the goal, one would have to prove False.",
  "half",If[i===1,"One tick cannot raise the score 2x + 1. ","If the score for z is at most the score for y, then z ≤ y. "]<>
    If[stage==="Before answers","To establish the goal, the proof needs both claims.",
      "Both answers passed Lean for their exact obligations. The original argument and the two answers together prove the goal."],
  "phase"|"width",If[i===1,
     "Starting in either phase, a short ending or a removable block must eventually appear.",
     If[c["id"]==="phase",
       "The original height measures where the first eligible zero occurs. A separate D2.18 replay supplies this bound from earlier results. That library proof is outside this submission.",
       "The changed rule scans the full upper word, so a bound on height implies a bound on the size of the value. The two rules give different obligations, even though both call the claim boundH."]],
  _,"The goal already has a complete proof."];
shortClaim[s_] := If[StringLength[s]>34,StringTake[s,31]<>"…",s];
expand[c_,o_] := With[{decl=stored[c,o["claim"]]},
 If[AssociationQ[decl],lean[decl],o["claim"]]];
obligations[c_,i_,stage_,change_,inspect_,other_,compare_] := Module[
  {os=debts[c],n,now,o,show,answer,key=c["id"],isHeight},
  n=Length[os];
  If[n===0,Return[Column[{title[names[key]],line["This proof has no open assumptions."],
    Button["Inspect deletions",inspect[key]]}]]];
  o=os[[i]];show=stage==="With answers";now=If[show,Count[Lookup[os,"status"],"closed"],0];
  answer=If[show,SelectFirst[answers[c],#["id"]===o["id"]&,None],None];
  isHeight=MemberQ[{"phase","width"},key];
  Column[{
    Row[{title[Row[{machine[c],"    ·    ",names[key]}]],hint["Original"],badge[status[c]],
      hint["Solved at this stage"],label[n===now]},Spacer[12]],
    Row[{hint["Closed"],ProgressIndicator[now/n,ImageSize->{180,9}],Row[{now," of ",n}],
      hint["Direct shortcut"],badge[shortcut[c]]},Spacer[12]],
    line[shortcutNote[shortcut[c]]],
    table[{"Claim","Status","Obligation ID"},Table[With[{item=os[[j]]},
      {If[i===j,Style["▸ "<>shortClaim[item["claim"]],Bold,navy],
         jump[shortClaim[item["claim"]],j,change]],badge[If[show,item["status"],"open"]],
       Tooltip[mono[StringTake[item["id"],12]<>"…"],mono[item["id"]]]}],{j,n}]],
    note[explain[c,i,stage],If[now===n,mint,sky]],
    title["What exactly needs a proof?"],
    pane[expand[c,o],76],
    Which[isHeight && i===2,
      Column[{line[hint["The bound uses this step in the height calculation."]],pane[lean[stored[c,"heightRead"]],78]}],
      AssociationQ[answer],Column[{title["Checked answer"],pane[pretty[answer["proposal"]],125]}],
      True,Nothing],
    Row[{If[deletions[c]==={},Nothing,Button["Inspect deletions",inspect[key]]],
      If[isHeight,With[{next=If[key==="phase","width","phase"]},
        Button["Compare "<>ToLowerCase[names[next]],other[next]]],Nothing],
      If[isHeight,Button["Two heights",compare[]],Nothing]},Spacer[14]],
    line[hint[If[isHeight,
      "The host ties each obligation to its program. Compare the ID for boundH under the two definitions of height. Hover over any ID for the full value.",
      "Each answer must match the exact obligation the checker issued. Hover over any ID for the full value."]]]
  },Spacings->.71]];

panel[$Failed,path_] := Column[{Style["Could not verify the D2.19 report.",Bold,rust],
  line["Restore examples/d2/d219.json and keep D24Evolution.wl beside the notebook."],mono[path]}];
panel[d_,path_] := With[{ds=AssociationThread[Lookup[d["cases"],"id"],d["cases"]]},
  DynamicModule[{tab="Results",key="idle",sel="discovery",mode="Mentions",caseID="half",idx=1,stage="With answers",n=4,k=1},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[Switch[tab,
        "Deletion",Row[{PopupMenu[Dynamic[key,(key=#;sel=initial[ds[#]])&],Normal[names]],
          If[deletions[ds[key]]==={},Nothing,PopupMenu[Dynamic[sel],Lookup[deletions[ds[key]],"name"]]],
          SetterBar[Dynamic[mode],{"Mentions","Lemma","Proposal"}]},Spacer[13]],
        "Obligations",Row[{PopupMenu[Dynamic[caseID,(caseID=#;idx=1;stage="With answers")&],Normal[names]],
          If[caseID==="half",SetterBar[Dynamic[stage],{"Before answers","With answers"}],Nothing]},Spacer[13]],
        "Two heights",Row[{hint["Low pair"],SetterBar[Dynamic[k],{1->"01",0->"10"}],
          hint["Highest 1 at n"],SetterBar[Dynamic[n],powers]},Spacer[12]],
        _,""],TrackedSymbols:>{tab,key,caseID}],
      Dynamic[Module[{inspect,desk,compare,goHeight},
        inspect=Function[id0,If[deletions[ds[id0]]==={},caseID=id0;idx=1;stage="With answers";tab="Obligations",
          key=id0;sel=initial[ds[id0]];mode="Mentions";tab="Deletion"]];
        desk=(caseID=#;idx=1;stage=If[#==="half","Before answers","With answers"];tab="Obligations")&;
        compare=Function[{},tab="Two heights"];
        goHeight=(caseID=#;idx=2;stage="With answers";tab="Obligations")&;
        Switch[tab,
         "Results",results[ds,inspect,desk,compare],
         "Deletion",deletion[ds[key],sel,mode,(sel=#)&,desk],
         "Obligations",obligations[ds[caseID],idx,stage,(idx=#)&,inspect,(caseID=#)&,compare],
         "Two heights",comparison[n,k,goHeight]]
       ],TrackedSymbols:>{tab,key,sel,mode,caseID,idx,stage,n,k}],
      Tooltip[hint["Public examples     •     The notebook reads recorded Lean checks and computes local examples."],path]
    },Spacings->.82]]];
D219ObligationsView[path_String:reportFile] := panel[D219ObligationsData[path],path];
End[];
EndPackage[];
