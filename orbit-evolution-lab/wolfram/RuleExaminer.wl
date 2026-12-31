(* Offline presentation of stored examiner outcomes. The JSON is inert data.
   Neither submission text nor commands from the report are evaluated. *)
BeginPackage["OrbitEvolutionLab`RuleExaminer`"];
RuleExaminerData::usage="RuleExaminerData[] checks the local examiner report and its table outcomes.";
RuleExaminerView::usage="RuleExaminerView[] explores the general rule, search, certificate check, public controls and hypothetical costs.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
report=ExpandFileName[FileNameJoin[{here,"..","examples","d2","examiner","report.json"}]];
reportDigest="a3ab2b2e21d4f5a2777518a269386a25eb1ecbac41a4b60fb5da5d3e2bbb8650";
rules={"price","block","combined"};
names=<|"price"->"Price","block"->"Width block","combined"->"Price window"|>;
tabs={"Examiner","Search","Coverage","Orbit examples","Rejections","Cost plan"};
meaning=<|
  "price"->"Read the digits from right to left, charging at least one unit per bit. If the price never rises after a fixed number of ticks, the first few prices bound every later width.",
  "block"->"Choose a capacity large enough for the initial block of widths and at least as large as the block length. If one shift always preserves that capacity, every later value fits too.",
  "combined"->"Compare a price with the largest price in a preceding window. When each shift preserves the ceiling, a positive cost per bit bounds every later width."|>;
verdicts=<|"proved"->"Proved","open"->"Open","excluded"->"Excluded","untested"->"Untested"|>;
navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];violet=RGBColor["#58529A"];
muted=RGBColor["#506675"];rust=RGBColor["#A34318"];mint=RGBColor["#DAF0EA"];
sky=RGBColor["#EAF1F6"];apricot=RGBColor["#FCEBD9"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
mono[s_] := Style[s,FontFamily->"Menlo",12,navy];
line[s_,w_:726] := Pane[s,ImageSize->w];
note[s_,color_:sky] := Framed[line[s],FrameStyle->None,Background->color,FrameMargins->9];
table[head_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ head],Alignment->{Left,Center},
  Spacings->{1.5,.55},Background->{None,{sky,{White,GrayLevel[.97]}}}];
badge[s_] := Style[verdicts[s],Bold,Switch[s,"proved",teal,"open",violet,"excluded",rust,_,muted]];
statusCount[d_,m_,s_] := Count[Lookup[d["public"],m],s];

machineQ[n_] := IntegerQ[n] && 0<=n<6^6;
positiveQ[x_] := IntegerQ[x] && x>0;
caseQ[z_] := AssociationQ[z] && machineQ[z["code"]] && BooleanQ[z["synthetic"]] &&
  IntegerQ[z["rows"]] && z["rows"]>=0 && z["status"]==="proved";
ruleQ[r_] := AssociationQ[r] && MemberQ[rules,r["id"]] && r["status"]==="accepted" &&
  StringQ[r["check"]] && StringQ[r["proof"]] && ListQ[r["cases"]] && AllTrue[r["cases"],caseQ];
controlQ[c_] := AssociationQ[c] && StringQ[c["id"]] && StringQ[c["reason"]] &&
  MemberQ[{"rule","search","evidence"},c["stage"]] && MemberQ[{"rejected","debt","resource"},c["status"]];
budgetQ[b_] := AssociationQ[b] && StringQ[b["model"]] && b["spent"]==0 && b["arms"]===2 &&
  AllTrue[Lookup[b,{"inputTokens","outputTokens","ruleInput","searchInput","ruleOutput","searchOutput",
    "pilot","intermediate","full"}],positiveQ] &&
  AllTrue[Lookup[b,{"inputRate","outputRate"}],NumberQ[#] && #>0&] &&
  b["pilot"]<b["intermediate"]<b["full"] && b["calls"]===2 &&
  b["outputTokens"]===b["ruleOutput"]+b["searchOutput"] && b["inputTokens"]===b["ruleInput"]+b["searchInput"];
searchQ[s_] := AssociationQ[s] && StringQ[s["ruleDigest"]] && StringQ[s["programDigest"]] &&
  s["negative"]==="rejected" && MatchQ[s["cases"],{__Association}] &&
  DuplicateFreeQ[Lookup[s["cases"],"code"]] &&
  AllTrue[s["cases"],Function[z,machineQ[z["code"]] && z["status"]==="proved" &&
    MatchQ[z["data"],{{___Integer},{___Integer},{___Integer},{___Integer}}] &&
    Length /@ z["data"]==={6,6,3,27}]];
validQ[d_] := AssociationQ[d] && d["version"]===2 && budgetQ[d["budget"]] && searchQ[d["search"]] &&
  MatchQ[d["rules"],{__Association}] && AllTrue[d["rules"],ruleQ] &&
  Sort[Lookup[d["rules"],"id"]]===Sort[rules] && MatchQ[d["controls"],{__Association}] &&
  AllTrue[d["controls"],controlQ] && DuplicateFreeQ[Lookup[d["controls"],"id"]] &&
  MatchQ[d["public"],{__Association}] && DuplicateFreeQ[Lookup[d["public"],"code"]] &&
  AllTrue[d["public"],machineQ[#["code"]] && AllTrue[Lookup[#,rules],KeyExistsQ[verdicts,#]&]&] &&
  ContainsAll[Lookup[Select[d["public"],#["price"]==="proved"&],"code"],Lookup[d["search"]["cases"],"code"]] &&
  AllTrue[d["rules"],Function[r,
    Union[Lookup[Select[r["cases"],!#["synthetic"]&],"code"]]===
      Union[Lookup[Select[d["public"],#[r["id"]]==="proved"&],"code"]]]];
read[path_,digest_] := If[FileType[path]===File && FileByteCount[path]<=2^22 &&
  FileHash[path,"SHA256","HexString"]===digest,Import[path,"RawJSON"],$Failed];
(* Read only three numeric lists from each of two pinned declarations.
   No Lean code or expression text is evaluated. *)
extraReaders[] := Module[{lab=DirectoryName[here],file,raw,rows,z},
  file=FileNameJoin[{DirectoryName[lab],"claude","review","checks","oel-d222b","Exact.lean"}];
  If[FileType[file]=!=File || FileHash[file,"SHA256","HexString"]=!=
    "c2265d0d4a0c486f10d1fab1075ad7f9e91800ac14ba384c4a73de4c6078ed88",Return[$Failed]];
  raw=StringCases[Import[file,"Text",CharacterEncoding->"UTF-8"],
    "def reader : Reader := ⟨"~~v:Shortest[__]~~"⟩":>("["<>v<>"]")];
  rows=ImportString[#,"RawJSON"]& /@ raw;
  z=read[FileNameJoin[{lab,"experiments","priced-readers","results","c13815-241.json"}],
    "ed4d3b86c70e2e6b94ecf9fde329dd65e9b28ed1a321642a433545a47eaca035"];
  If[Length[rows]=!=2 || !AssociationQ[z],Return[$Failed]];
  Join[AssociationThread[{17169,40374},
    (<|"gap"->2,"next"->#[[1]],"pay"->#[[2]],"end"->#[[3]]|>& /@ rows)],
    <|13815-><|"gap"->z["g"],"next"->z["dfa"],"pay"->Take[z["sol"],2 z["n"]],
      "end"->Drop[z["sol"],2 z["n"]]|>|>]];
priceReaders[] := Module[{dir=DirectoryName[report,2],base,review,splits,extra=extraReaders[]},
  base=read[FileNameJoin[{dir,"d222","report.json"}],"256bad6e55f55b92194bd2286ddbce045bdc000fdf986c1c9dc471f1cd0ed729"];
  review=read[FileNameJoin[{dir,"d222","review.json"}],"3a6f1895983cfcc2bef7265df48c6e51891ccf4b59e2548136d592c107d164b7"];
  splits=read[FileNameJoin[{dir,"d222b","report.json"}],"3bf679a7f50f0b4b50351671c8d059d77c89a8729be3993f53b375e4a50ba62d"];
  If[MemberQ[{base,review,splits,extra},$Failed],Return[$Failed]];
  Join[extra,Association[Join[
    Cases[base["results"],r_/;AssociationQ[r["direct"]]:>(r["code"]->r["direct"])],
    (#["code"]->#["memory"])& /@ review,
    Flatten[Table[Cases[c["runs"],r_/;r["method"]==="guided" && AssociationQ[r["price"]]:>(c["code"]->r["price"])],
      {c,splits["cases"]}]]]]]];
RuleExaminerData[path_String:report] := Quiet[Check[Module[{d=read[path,reportDigest],rs},
  If[!TrueQ[validQ[d]],Return[$Failed]];
  rs=priceReaders[];
  If[AssociationQ[rs] && Sort[Keys[rs]]===Sort[Lookup[Select[d["public"],#["price"]==="proved"&],"code"]],
    Append[Append[d,"readers"->rs],"examples"->Association[
      (#["code"]->#["data"]& /@ d["search"]["cases"])]],$Failed]],$Failed]];

(* The rule is proved before a particular table and its finite data arrive. *)
sourceLine[caption_,s_] := Column[{hint[caption],Pane[mono[s],ImageSize->{724,UpTo[62]},Scrollbars->Automatic]},Spacings->.2];
examiner[d_,method_,i_,choose_,visit_] := Module[{r,cs,z,evidence},
  r=SelectFirst[d["rules"],#["id"]===method&];cs=r["cases"];
  evidence=If[cs==={},
    note["No successful application was submitted for this control. Its implication is still valid.",apricot],
    z=cs[[i]];
    Column[{
      Row[{hint["Certificate"],PopupMenu[Dynamic[i,choose],MapIndexed[Function[{c,j},
        First[j]->Row[{c["code"],If[c["synthetic"],"   synthetic","   public"],"   ·   ",c["rows"]," data rows",
          "   ·   #",First[j]}]],cs]],
        Style["Proved",Bold,teal]},Spacer[12]],
      note[Row[{If[z["synthetic"],"Synthetic calibration","Public replay"],"   ·   Machine ",z["code"],
        "   ·   Lean checked the finite data. Every start on this machine has a bound."}],mint]
    },Spacings->.55]];
  Column[{
    title["1     Prove the implication once for every table"],
    line[meaning[method]],
    mono["∀ c data, check c data = true → ∀ x, ∃ b, ∀ t, run c x t ≤ b"],
    sourceLine["Finite test",r["check"]],sourceLine["Soundness proof",r["proof"]],
    note[Row[{Style["Accepted",Bold,teal],"     Whenever this test returns true, each input has an all-time bound."}],mint],
    title["2     Check a certificate for one table"],evidence,
    line["A certificate supplies finite data for the test. A failed test only disqualifies the proposed certificate. The price, width and combined rules were supplied to the examiner, so their successful replays earn zero discovery credit."],
    Row[{Button["Follow an orbit",visit["Orbit examples",method]],Button["Explore search",visit["Search",method]],
      Button["Inspect rejections",visit["Rejections",method]],
      Button["Compare public results",visit["Coverage",method]]},Spacer[10]]
  },Spacings->.75]];

(* Follow an integer certificate from the bare, one-tick rule. This mirrors
   the finite comparisons in claude/review/checks/oel-examiner/rule.json.
   q is the scanner state. a and t index the input and output readers.
   The table stores a missing credit as zero and a present credit as k+1. *)
scanRows[c_] := {Quotient[#,2],Mod[#,2]}& /@ Reverse[IntegerDigits[c,6,6]];
slot[q_,a_,t_] := q+3 a+9 t;
triple[i_] := Reverse[IntegerDigits[i,3,3]];
firstSlot[d_,c_] := slot[scanRows[c][[1,1]],Mod[Max[0,d["examples"][c][[1,1]]],3],0];
checkCredits[d_,c_,pos_,edit_] := Module[
  {dest,pay,fee,k,rows=scanRows[c],index,charge,step,close,edge,root,compare,
   before,after,emit,tests,bad,local,q,a,t,i},
  {dest,pay,fee,k}=Map[Max[0,#]&,d["examples"][c],{2}];
  before=k[[pos+1]];
  after=Switch[edit,"lower",Max[0,before-1],"erase",0,_,before];
  k[[pos+1]]=after;
  index[r_,bit_] := Mod[dest[[1+2 r+bit]],3];
  charge[r_,bit_] := 1+pay[[1+2 r+bit]];
  step[q0_,bit_] := rows[[1+2 q0+bit,1]];
  emit[q0_,bit_] := rows[[1+2 q0+bit,2]];
  (* At the end there can still be up to two significant output bits. *)
  close[q0_,r_] := cost[emit[q0,0]+2 emit[step[q0,0],0],Mod[dest,3],pay+1,fee,r];
  compare[label_,j_,u_,v_] := <|"label"->label,"slot"->j,"lhs"->u,"rhs"->v,"ok"->(u<=v)|>;
  root[bit_] := Module[{j=slot[step[0,bit],index[0,bit],0]},
    {compare["Start on "<>ToString[bit]<>" · present",j,1,k[[1+j]]],
     compare["Start on "<>ToString[bit]<>" · cost",j,k[[1+j]],1+charge[0,bit]]}];
  edge[bit_] := Module[{o=emit[q,bit],j,tag="Digit "<>ToString[bit]},
    j=slot[step[q,bit],index[a,bit],index[t,o]];
    {compare[tag<>" · next present",i,1,k[[1+j]]],
     compare[tag<>" · cost",i,k[[1+j]]+charge[t,o],k[[1+i]]+charge[a,bit]]}];
  tests=Flatten[{
    Table[compare["End fee at state "<>ToString[t],-1,fee[[t+1]],charge[t,0]+fee[[1+index[t,0]]]],{t,0,2}],
    root[0],root[1],
    Table[If[k[[1+i]]==0,{}, {q,a,t}=triple[i];
      {compare["End of input",i,1+close[q,t],k[[i+1]]+fee[[a+1]]],edge[0],edge[1]}],{i,0,26}]}];
  bad=Select[tests,!#["ok"]&];
  local=Select[tests,#["slot"]==pos&];
  <|"saved"->before,"now"->after,"entries"->k,"all"->tests,"failed"->bad,
    "local"->local,"pass"->(bad==={})|>];

creditMap[check_,pos_,choose_] := With[{values=check["entries"],bad=Lookup[check["failed"],"slot",{}]},
  Row[Table[Column[{hint["Output reader t="<>ToString[t]],
    Grid[Prepend[Table[Prepend[Table[With[{j=slot[q,a,t]},With[{v=values[[1+j]]},
      Button[Framed[Pane[Style[If[v==0,"·",ToString[v]],Bold,Which[
        j==pos,White,MemberQ[bad,j],rust,v==0,muted,True,teal]],ImageSize->30,Alignment->Center],
        Background->Which[j==pos,violet,MemberQ[bad,j],apricot,v==0,sky,True,mint],
        FrameStyle->None,FrameMargins->{{6,6},{3,3}}],choose[j],Appearance->"Frameless"]]],
      {q,0,2}],hint["a="<>ToString[a]]],{a,0,2}],
      hint /@ {"","q=0","q=1","q=2"}],Spacings->{.3,.2}]},Alignment->Center],{t,0,2}],Spacer[26]]];

search[d_,c_,pos_,edit_,choose_] := Module[{v=checkCredits[d,c,pos,edit],bad,y},
  bad=v["failed"];
  Column[{
    title[Row[{"Search for a certificate     ·     Machine ",c}]],
    Row[{Style["1   Lean accepts a rule",Bold,teal],hint["→"],Style["2   A program finds integers",Bold,violet],
         hint["→"],Style["3   Lean checks those integers",Bold,teal]},Spacer[9]],
    line[Row[{"The intermediate benchmark has ",Length[d["examples"]],
      " public machines with known short proofs. These recorded applications use Claude’s one-tick rule. The same machines already have pricing proofs, so they add no new coverage."}]],
    line["Click a cell. Its credit limits how much more the remaining output can cost than the remaining input. A number stores the credit plus one. A dot means the combination is absent."],
    hint["Rows a = input reader state     ·     Columns q = machine state     ·     Grids t = output reader state"],
    creditMap[v,pos,choose],
    Row[{mono[Row[{"{q, a, t} = ",ToString[triple[pos]]}]],hint["Stored entry"],Style[v["saved"],Bold,navy],
      hint["→"],Style[v["now"],Bold,violet],hint["Comparisons passed"],Style[Length[v["all"]]-Length[bad],Bold,teal],
      hint["of "<>ToString[Length[v["all"]]]]},Spacer[10]],
    If[bad==={},
      note[If[v["saved"]===v["now"],"The recorded certificate passed Lean. The local comparisons agree.",
        "This edit still passes the local comparisons. It has not been submitted to Lean."],mint],
      y=First[bad];
      note[Row[{"First failed check     ",Style[y["label"],Bold,rust],
        If[y["slot"]<0,"","     at "<>ToString[triple[y["slot"]]]],
        "     requires ",y["lhs"]," ≤ ",y["rhs"],".  This certificate fails."}],apricot]],
    If[v["local"]==={},hint["No local comparison applies here. A neighboring entry may still require this one."],
      Pane[table[{"Selected entry","Required comparison","Result"},
        ({#["label"],mono[Row[{#["lhs"]," ≤ ",#["rhs"]}]],
          If[#["ok"],Style["Pass",teal],Style["Fail",Bold,rust]]}& /@ v["local"])],
        ImageSize->{Automatic,UpTo[145]},Scrollbars->Automatic]],
    line[hint["Lean also rejected the saved control with the first entry for input bit 0 removed on 11502. Interactive edits run only local arithmetic."]]
  },Spacings->.66]];

caseIndex[d_,method_,code_] := First@FirstPosition[Lookup[SelectFirst[d["rules"],#["id"]===method&]["cases"],"code"],code];
coverage[d_,go_] := With[{rows=d["public"]},Column[{
  title[Row[{"Public calibration     ·     ",Length[rows]," tables     ·     ",
    Count[rows,r_/;MemberQ[Lookup[r,rules],"proved"]]," covered"}]],
  table[Prepend[Values[verdicts],"Rule"],Table[Prepend[
    Table[statusCount[d,m,s],{s,Keys[verdicts]}],names[m]],{m,rules}]],
  line["Select a proved cell to view its certificate. The revised price baseline includes 13815, 17169 and 40374. The six remaining targets form three families."],
  mono["5022 and 28935       13814 and 40338       13820 and 40554"],
  Pane[table[Prepend[Values[names],"Machine"],
    Table[Prepend[Table[With[{status=row[m],method=m,c=row["code"]},
        If[status==="proved",Button[badge[status],go[method,c],Appearance->"Frameless"],badge[status]]],
      {m,rules}],mono[ToString[row["code"]]]],{row,rows}]],ImageSize->{Automatic,253},Scrollbars->Automatic],
  note["Proved marks a fresh Lean check. The five exclusions come from D2.22d, with at most three reader states and one to eight ticks. On 13820 Claude later ruled out 142, leaving only 106 and 115 open at eight ticks."],
  line[hint["Open means the method remains unresolved. Untested means no attempt was recorded. Synthetic controls are omitted. Every public table already has a proof."]]
},Spacings->.8]];

(* The combined control on 27736 and the separate D2.22d finite fit
   on 13820 are useful to compare. A sample trace is never a proof. *)
combinedReaders=<|
  27736-><|"gap"->2,"next"->{0,1,2,2,2,2},"pay"->{5,1,1,1,1,1},"end"->{4,2,0}|>,
  13820-><|"gap"->8,"next"->{1,1,0,2,1,0},"pay"->{38,2,22,2,28,2},"end"->{9,0,10}|>|>;
defaults=<|"price"->315,"block"->14247,"combined"->27736|>;
initial[code_] := Switch[code,14247,"48260",27736|13820,"3",_,"7"];
machines[d_,m_] := Switch[m,"price",Sort[Keys[d["readers"]]],"block",{14247},
  "combined",{27736->"27736   synthetic",13820->"13820   open"}];
bits[0]={};
bits[x_Integer?Positive] := Reverse[IntegerDigits[x,2]];
tick[rows_,x_] := Module[{q=0,out},
  out=Table[With[{i=1+2 q+b},q=rows[[i,1]];rows[[i,2]]],{b,Join[bits[x],{0,0}]}];
  FromDigits[Reverse[Rest[out]],2]];
cost[x_,dest_,pay_,fees_,start_:0] := Module[{q=start,total=0},
  Do[With[{i=1+2 q+b},q=dest[[i]];total+=pay[[i]]],{b,bits[x]}];total+fees[[1+q]]];
measure[None,x_] := Length[bits[x]];
measure[r_Association,x_] := cost[x,r["next"],r["pay"],r["end"]];
number[s_String] := If[StringMatchQ[s,RegularExpression["[0-9]{1,9}"]],FromDigits[s],$Failed];
number[_] := $Failed;
trace[d_,method_,code_,x_,offset_] := Module[{r,gap,rows,vs,ps,top},
  r=Switch[method,"price",d["readers"][code],"block",None,"combined",combinedReaders[code]];
  gap=If[method==="block",14,r["gap"]];
  rows=scanRows[code];
  vs=Drop[NestList[tick[rows,#]&,x,gap+offset],offset];
  ps=measure[r,#]& /@ vs;
  top=Switch[method,"price",First[ps],"block",Max[gap,Most[ps]],"combined",Max[Most[ps]]];
  <|"reader"->r,"gap"->gap,"ticks"->Range[offset,gap+offset],"values"->vs,"widths"->(Length[bits[#]]& /@ vs),
    "measure"->ps,"limit"->top,"pass"->(Last[ps]<=top)|>];
plot[t_] := With[{xs=Range[0,Length[t["values"]]-1],ys=t["measure"],top=t["limit"]},
  Graphics[{{violet,Dashed,AbsoluteThickness[1.6],Line[{{-.25,top},{Last[xs]+.25,top}}]},
    {teal,AbsoluteThickness[2],Line[Transpose[{xs,ys}]],AbsolutePointSize[6],Point[Transpose[{xs,ys}]]},
    {If[t["pass"],teal,rust],AbsolutePointSize[11],Point[{Last[xs],Last[ys]}]}},
    Axes->{True,False},Ticks->{Transpose[{xs,t["ticks"]}],None},AxesStyle->muted,
    PlotRange->{{-.33,Last[xs]+.33},{0,1.18 Max[1,ys,top]}},AspectRatio->Full,ImageSize->{604,88}]];
example[d_,method_,code_,s_,offset_] := Module[{x=number[s],t,attr,k},
  If[x===$Failed,Return[Column[{note["Use a nonnegative integer with at most nine decimal digits.",apricot]}]]];
  t=trace[d,method,code,x,offset];attr=If[method==="block","Width","Price"];
  k=Switch[method,"price","Starting price","block","Largest earlier width or 14, whichever is larger",
    "combined","Largest price before the final tick"];
  Column[{
    title[Row[{names[method],"     ·     Machine ",code,"     ·     ",t["gap"],If[t["gap"]===1," tick"," ticks"]}]],
    line[Switch[method,
      "price",Row[{"This ",Length[t["reader"]["end"]],"-state reader charges for each bit and adds a final fee. ",If[t["gap"]===1,"One tick cannot raise the price.","The price after two ticks cannot exceed its starting price."]}],
      "block","The D2.22c block proof allows each new value to use up to the common bit capacity of the preceding fourteen values, with a minimum capacity of fourteen.",
      "combined",If[code===27736,"The synthetic rule sends even numbers to 1 and odd numbers to 0. Try 3 and then 0 to see why the maximum needs both earlier prices.",
        "Reader 106 on 13820 passed a finite sample. Claude ruled out reader 142 after D2.22d. Readers 106 and 115 remain open at eight ticks."]]],
    Row[{Style[k<>"    "<>ToString[t["limit"]],Bold,violet],
      Style[attr<>" at last tick    "<>ToString[Last[t["measure"]]],Bold,teal]},Spacer[24]],
    plot[t],
    Pane[table[If[method==="block",{"Tick","Value","Width"},{"Tick","Value","Width","Price"}],
      MapThread[Function[{i,v,w,p},If[method==="block",{i,mono[ToString[v]],w},{i,mono[ToString[v]],w,p}]],
        Lookup[t,{"ticks","values","widths","measure"}]]],ImageSize->{Automatic,Min[184,44+32 Length[t["values"]]]},Scrollbars->Automatic],
    note[If[t["pass"],"This comparison passes. Only a checked certificate extends a comparison to every input.",
      "This comparison fails. One example defeats these particular parameters."],If[t["pass"],mint,apricot]]
  },Spacings->.72]];

why=<|
  "always-true"->"A check that accepts everything would have to prove boundedness even for a growing machine.",
  "always-false"->"If no data can pass, the implication can be true without establishing any bound on a table.",
  "extra-axiom"->"A new assumption can make a statement easy to prove while leaving the mathematical question unresolved.",
  "changed-conclusion"->"The requested bound must hold for every time and each starting input. A nearby statement may prove much less.",
  "restated-goal"->"Writing the desired conclusion again would require the examiner to solve the original problem.",
  "debt"->"An unresolved premise is still owed. It cannot supply evidence for a complete proof.",
  "corrupt-data"->"A valid rule can be paired with data that fail its finite check. This says nothing against the rule itself.",
  "native"->"The proof must survive kernel checking under the agreed assumptions."|>;
reject[d_,j_] := With[{r=d["controls"][[j]]},Column[{
  title[Row[{"Control ",j," of ",Length[d["controls"]],"     ·     ",r["id"]}]],
  table[{"Stage","Outcome"},{
    {"1     General rule",If[r["stage"]==="rule",Style[r["status"],Bold,rust],Style["Accepted",Bold,teal]]},
    {"2     Table evidence",If[r["stage"]==="rule",hint["Skipped"],Style[r["status"],Bold,rust]]}}],
  hint["Recorded reason"],Pane[note[r["reason"],apricot],ImageSize->{Automatic,UpTo[142]},Scrollbars->Automatic],
  line[Lookup[why,r["id"],"A negative control checks that the examiner withholds credit when the submission is incomplete."]],
  title["Why ask for two checks?"],
  line["The proof establishes an implication about every table. It might have no successful applications. Only data that make the finite test pass on the intended table activate its conclusion."],
  note["These are the recorded control outcomes. Selecting a control displays its reason without executing any submission."]
},Spacings->.95]];

(* Rates are USD per million tokens. Each attempt can use a rule call
   followed by a search call. Earlier stages count toward the total. *)
usd[v_] := With[{m=Round[1000 v]},"$"<>ToString[Quotient[m,1000]]<>"."<>
  If[Mod[m,10]===0,IntegerString[Quotient[Mod[m,1000],10],10,2],IntegerString[Mod[m,1000],10,3]]];
estimate[b_,pairs_,in_,out_] := With[{cost=(in b["inputRate"]+out b["outputRate"])/10^6},
  <|"attempts"->(pairs b["arms"]),"calls"->(pairs b["arms"] b["calls"]),
    "perAttempt"->cost,"oneArm"->(cost pairs),"total"->(cost pairs b["arms"])|>];
budget[b_,pairs_,ruleOut_,searchOut_] := With[{e=estimate[b,pairs,b["inputTokens"],ruleOut+searchOut],
    ref=estimate[b,b["full"],b["inputTokens"],b["outputTokens"]],
    mid=estimate[b,b["intermediate"],b["inputTokens"],b["outputTokens"]],
    pilot=estimate[b,b["pilot"],b["inputTokens"],b["outputTokens"]]},
  Column[{
    title[Row[{"Hypothetical cost     ·     ",b["model"],"     ·     Recorded spend ",usd[b["spent"]]}]],
    line["Each pair gives the same model one attempt with examiner feedback and one without it. A second call can propose a program to search for evidence only after a rule passes."],
    hint[Row[{"Per million tokens     Input ",usd[b["inputRate"]],"     Output ",usd[b["outputRate"]],
      "     Generated tokens include reasoning."}]],
    table[{"One attempt","Input tokens","Output limit","Maximum"},
      {{"Propose and prove a rule",b["ruleInput"],ruleOut,usd[estimate[b,1,b["ruleInput"],ruleOut]["perAttempt"]]},
       {"Propose a search program",b["searchInput"],searchOut,usd[estimate[b,1,b["searchInput"],searchOut]["perAttempt"]]}}],
    line[Row[{"One attempt   ",Style[usd[e["perAttempt"]],Bold,navy],
      "      ·      One arm   ",usd[e["oneArm"]],"      ·      Both arms   ",Style[usd[e["total"]],Bold,violet]}]],
    table[{"Cumulative plan","Pairs","Attempts","Call limit","Both arms"},
      {{"Pilot · all-zero output",b["pilot"],pilot["attempts"],pilot["calls"],usd[pilot["total"]]},
       {"Intermediate · known answers",b["intermediate"],mid["attempts"],mid["calls"],usd[mid["total"]]},
       {"Full plan · three families",b["full"],ref["attempts"],ref["calls"],usd[ref["total"]]},
       {Style["Your scenario",violet,Bold],pairs,e["attempts"],e["calls"],Style[usd[e["total"]],Bold,violet]}}],
    note[Row[{"Stop after the pilot. The intermediate test adds ",usd[mid["total"]-pilot["total"]],
      ". It asks whether either approach can prove a bound on at least one of thirteen known cases. The final comparison adds ",usd[ref["total"]-mid["total"]],"."}]],
    line["The calculator uses the reported token rates. Actual usage may be lower. Changing the controls only changes this example. No model access, spending or reserve access is enabled."]
  },Spacings->.78]];

panel[$Failed,path_] := Column[{Style["Could not verify the local examiner report.",Bold,rust],
  line["Use the notebook from a complete checkout with the matching public reports, priced-reader archive and Claude’s Exact.lean file."],mono[path]}];
panel[data_,path_] := With[{b=data["budget"]},
  DynamicModule[{d=data,tab="Examiner",method="price",idx=1,control=1,code=315,text="7",offset=0,
    probe=11502,pos=firstSlot[data,11502],edit="saved",
    pairs=b["pilot"],ruleOut=b["ruleOutput"],searchOut=b["searchOutput"]},
  Column[{
    SetterBar[Dynamic[tab],tabs],
    Dynamic[Switch[tab,
      "Examiner"|"Orbit examples",Row[{hint["Rule"],SetterBar[Dynamic[method,
        (method=#;idx=1;code=defaults[method];text=initial[code];offset=0)&],Normal[names]],
        If[tab==="Orbit examples",Row[{PopupMenu[Dynamic[code,(code=#;text=initial[code];offset=0)&],machines[d,method]],
          Button["Reset input",text=initial[code];offset=0]},Spacer[8]],""]},Spacer[12]],
      "Search",Row[{hint["Machine"],
          PopupMenu[Dynamic[probe,(probe=#;pos=firstSlot[d,probe];edit="saved")&],Sort[Keys[d["examples"]]]],
          Button["First input 0",pos=firstSlot[d,probe];edit="saved"],
          SetterBar[Dynamic[edit],{"saved"->"Saved","lower"->"Lower by one","erase"->"Remove entry"}]},Spacer[10]],
      "Rejections",Row[{hint["Control"],PopupMenu[Dynamic[control],
        MapIndexed[First[#2]->#1["id"]&,d["controls"]]]},Spacer[10]],
      "Cost plan",Column[{
        Row[{hint["Pairs"],Slider[Dynamic[pairs],{1,b["full"],1},ImageSize->188,ContinuousAction->False],Dynamic[pairs],
          Button["Pilot",pairs=b["pilot"];ruleOut=b["ruleOutput"];searchOut=b["searchOutput"]],
          Button["Intermediate",pairs=b["intermediate"];ruleOut=b["ruleOutput"];searchOut=b["searchOutput"]],
          Button["Full plan",pairs=b["full"];ruleOut=b["ruleOutput"];searchOut=b["searchOutput"]]},Spacer[10]],
        Row[{hint["Rule output limit"],PopupMenu[Dynamic[ruleOut],Range[1000,b["ruleOutput"],1000]],
          hint["Search output limit"],PopupMenu[Dynamic[searchOut],Range[1000,b["searchOutput"],1000]]},Spacer[10]]
      },Spacings->.48],
      _,""],TrackedSymbols:>{tab,method}],
    Dynamic[If[tab==="Orbit examples",
      Row[{hint["Initial value"],InputField[Dynamic[text,(text=#;offset=0)&],String,FieldSize->13,ContinuousAction->False],
        hint["Begin at tick"],Button["‹",offset=Max[0,offset-1]],Slider[Dynamic[offset],{0,32,1},ImageSize->160,ContinuousAction->False],
        Button["›",offset=Min[32,offset+1]],Dynamic[offset]} ,Spacer[10]],""],TrackedSymbols:>{tab}],
    Dynamic[Switch[tab,
      "Examiner",examiner[d,method,idx,(idx=#)&,(tab=#1;code=SelectFirst[d["rules"],Function[r,r["id"]===method]]["cases"][[idx]]["code"];text=initial[code];offset=0)&],
      "Search",search[d,probe,pos,edit,(pos=#;edit="saved")&],
      "Coverage",coverage[d,(method=#1;idx=caseIndex[d,#1,#2];
          tab="Examiner")&],
      "Orbit examples",example[d,method,code,text,offset],
      "Rejections",reject[d,control],
      "Cost plan",budget[b,pairs,ruleOut,searchOut]],
      TrackedSymbols:>{tab,method,idx,code,text,offset,control,pairs,ruleOut,searchOut,probe,pos,edit}],
    Tooltip[hint["Offline replay    •    Local arithmetic only    •    No discovery credit for known rules"],path]
  },Spacings->.7],UnsavedVariables:>{d}]];
RuleExaminerView[path_String:report] := panel[RuleExaminerData[path],path];
End[];
EndPackage[];
