(* All saved programs are inert UTF-8. The only executable dynamics are the host scanner below. *)
BeginPackage["OrbitEvolutionLab`ProofFeedback`"];
ProofFeedbackData::usage="ProofFeedbackData[] checks the local feedback archive and reads its results.";
ProofFeedbackView::usage="ProofFeedbackView[] compares the two groups and their examples.";
Begin["`Private`"];
folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner","feedback"}]];
hashes=<|"rule.txt"->"37063132c37907b9295683275fb3e8428f894391fad288b71c5e332800538eb4",
"finder.txt"->"9aca06ebf808fda231f24f1c7471b874ae1b51bae8d57a283357a7ca3f2a9e43",
"feedback.txt"->"fb26c9a5625661257535adb05672387682df9deadf18408fa1c6ff1c62943150",
"results.json"->"4664114e97cfa314b12571ac383389947d2dcbf52aa3e6dc69997af64e038fe9",
"frozen.json"->"b24a6182229b41584cc592054a6ef0cd9da0cb098215b8aad37e0f45a3e66f0e",
"interpretation.json"->"116acf7a088681577a67107ab29cd6e35fddf8348ab17a146698241cfd261321"|>;
ids={"A1","B1","B2","A2","B3","A3","A4","B4"};
primary={5022,28935,13814,40338,13820,40554};
others={315,321,2469,9450,10134,10257,11502,13173,13377,13815,14235,14247,
  14252,17169,17262,19278,23649,25803,25902,28350,28706,28922,28940,40374};
read[file_,digest_] := With[{p=FileNameJoin[{folder,file}]},
  If[FileType[p]=!=File || !(0<FileByteCount[p]<=2^25) || FileHash[p,"SHA256","HexString"]=!=digest,
    $Failed,If[StringEndsQ[file,".json"],Import[p,"RawJSON"],FromCharacterCode[BinaryReadList[p,"Byte"],"UTF8"]]]];
step[c_,x_] := Module[{rows=Reverse@IntegerDigits[c,6,6],q=0,out},
  out=Table[With[{e=rows[[2 q+b+1]]},q=Quotient[e,2];Mod[e,2]],
    {b,Join[Reverse@IntegerDigits[x,2],{0,0}]}];
  FromDigits[Reverse@Rest[out],2]];
bits[0]=0;
bits[n_]:=IntegerLength[n,2];
wideQ[ex_] := AssociationQ[ex] && With[{x=ex["x"],y=ex["y"]},
  IntegerQ[x] && x>0 && step[ex["code"],x]===y && bits[y]>bits[x]];
cycleQ[z_] := With[{xs=z["values"]},ListQ[xs] && Length[xs]>1 &&
  (step[z["code"],#]& /@ xs)===RotateLeft[xs] && bits[Max[xs]]-bits[Min[xs]]>=2];
verified[r_] := AssociationQ[r] && r["stage"]==="evidence" && r["status"]==="proved";
slotQ[s_] := Lookup[s["panel"],"code"]===Join[primary,others] &&
  AllTrue[s["cycles"],cycleQ] &&
  If[s["example"]===Null,s["cycles"]==={} && AllTrue[s["panel"],#["status"]==="untested"&],
    wideQ[s["example"]]];
validQ[d_] := AssociationQ[d] &&
  Lookup[d,{"version","targets","controls","spent","credit","evidenceMiB","evidenceSeconds"}]===
    {1,primary,others,0,False,13000,400} && Lookup[d["slots"],"id"]===ids && AllTrue[d["slots"],slotQ];
ProofFeedbackData[] := Quiet@Check[Module[{d,m,h,docs},
  {d,m,h}=read[#,hashes[#]]& /@ {"results.json","frozen.json","interpretation.json"};
  If[!TrueQ[validQ[d]] || !ListQ[m] || Lookup[m,"id"]=!=ids || !ListQ[h] || Lookup[h,"id"]=!=ids, Return[$Failed]];
  docs=Join[<|"file"->#,"sha256"->hashes[#]|>& /@ {"rule.txt","feedback.txt","finder.txt"},Join@@Lookup[m,"drafts"]];
  docs=Map[Function[t,Append[t,"text"->read[t["file"],t["sha256"]]]],docs];
  If[!AllTrue[Lookup[docs,"text"],StringQ],Return[$Failed]];
  Join[d,<|"docs"->docs,"slots"->SortBy[MapThread[Join,{d["slots"],h}],#["id"]&]|>]],$Failed];
navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];rust=RGBColor["#A34318"];
sky=RGBColor["#EAF1F6"];muted=RGBColor["#506675"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
line[s_] := Pane[s,ImageSize->756];
table[h_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ h],Alignment->{Left,Center},
  Spacings->{1.3,.43},Background->{None,{sky,{White,GrayLevel[.97]}}}];
outcome[Null] := hint["—"];
outcome[r_] := Switch[r["status"],
  "proved",If[TrueQ[r["seen"]],Style["Seen",rust],Style["Proof",Bold,teal]],
  "miss",hint["Miss"],"untested",hint["—"],"resource",Style["Limit",rust],"rejected",Style["Rejected",rust]];
state[s_] := Which[s["example"]===Null,"Unqualified",s["cycles"]=!={},"Shown",
  TrueQ[s["excluded"]],"Excluded",True,"Unknown"];
won[s_,k_] := DeleteDuplicates[Lookup[Select[s["panel"],verified[#] && !TrueQ[#["seen"]] &&
  MemberQ[k,#["code"]]&],"code",{}]];
compare[g_] := {StringTake[g[[1]]["id"],1],Count[Lookup[g,"example"],_Association],
  Count[state /@ g,"Shown"],Count[state /@ g,"Excluded"],Count[state /@ g,"Unknown"],
  Length[Union@@(won[#,primary]& /@ g)],Length[Union@@(won[#,others]& /@ g)]};
overview[d_] := Column[{title["Can prior failures guide a new proof?"],
  table[{"Group","Qualified","Shown","Excluded","Unknown","Targets / 6","Controls / 24"},
    compare /@ Partition[d["slots"],4]],
  line["A saw the method descriptions. B also received the following explanation."],
  Framed[Pane[Style[d["docs"][[2]]["text"],navy,12],ImageSize->730],Background->sky,FrameStyle->None,FrameMargins->10],
  title["What did each agent produce?"],
  table[{"Agent","Proposed method","Cycle test","Example","Price","Finder"},
    ({#["id"],#["name"],state[#],If[AssociationQ[#["example"]],#["example"]["code"],"—"],
      outcome[#["baseline"]],outcome[#["selfTest"]]}& /@ d["slots"])],
  line[hint["Shown requires a verified example with a cycle spanning at least two bits. Unknown means we have neither a demonstration nor an exclusion. Price and Finder refer only to the author's example."]]},Spacings->.9];
examples[s_,choice_] := If[s["example"]===Null,Column[{title[s["name"]],line[s["reason"]],hint["No verified example. See Drafts for the last diagnostic."]}],
  Module[{c=s["example"]["code"],x=s["example"]["x"],values,ws},
    values=NestList[step[c,#]&,If[choice<0,x,choice],12];ws=bits /@ values;
    Column[{title[s["id"]<>"   ·   "<>s["name"]<>"   ·   "<>ToString[c]],
      line[s["reason"]],line[Row[{"Verified step   ",x,"   →   ",s["example"]["y"],
        "     |     ",bits[x]," bits to ",bits[s["example"]["y"]]," bits"}]],
      Row[{Style["Starting value   ",Bold,navy],If[choice<0,"Author's example",choice]}],
      Graphics[{Table[{If[i>1 && ws[[i]]>ws[[i-1]],rust,teal],
        Rectangle[{i-.33,0},{i+.33,ws[[i]]}],
        Text[Style[ws[[i]],Bold,navy,12],{i,ws[[i]]+.14 Max[1,Max[ws]]}],
        Text[Style[i-1,muted,11],{i,-.12 Max[1,Max[ws]]}]},{i,Length[values]}]},
        ImageSize->{730,146},PlotRange->{{.3,13.7},{-.22,1.35} Max[1,Max[ws]]},AspectRatio->.18],
      line[hint["Bit width by tick. Orange marks a gain over the previous value. Width zero denotes the integer zero."]],
      Pane[table[{"Tick","Value","Binary"},MapIndexed[{First[#2]-1,#1,Style[IntegerString[#1,2],FontFamily->"Menlo"]}&,
        values]],{735,185},Scrollbars->Automatic],
      line[hint["The simulation is illustrative. The general proof and instance were checked separately by Lean."]]},Spacings->.7]]];

matrix[d_,indices_] := With[{ss=d["slots"]},
  table[Prepend[Lookup[ss,"id"],"Machine"],Table[Prepend[outcome /@ Lookup[ss,"panel"][[All,k]],
    Style[Join[primary,others][[k]],Bold,navy]],{k,indices}]]];
panel[d_,q_] := Column[{title[If[q===1,"Six targets outside the existing portfolio","24 previously covered controls"]],
  matrix[d,If[q===1,Range[6],Range[7,30]]],
  line[hint["Miss means no certificate returned. A limit leaves the outcome unresolved. A dash means no qualifying finder. A family seen in qualification earns no transfer credit."]]},Spacings->1];
codePane[s_] := Framed[Pane[Style[s,FontFamily->"Menlo",FontColor->navy,FontSize->12,LineBreakWithin->False],
  {746,335},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,Background->sky,FrameMargins->8];
source[t_] := Module[{raw=t["text"],obj},
  If[StringContainsQ[t["file"],"-rule-"],
    obj=Quiet@Check[ImportByteArray[ByteArray[ToCharacterCode[raw,"UTF8"]],"RawJSON"],$Failed];
    If[AssociationQ[obj] && AllTrue[Lookup[obj,{"check","proof"}],StringQ],
      Return[TabView[{"Check"->codePane[obj["check"]],"Proof"->codePane[obj["proof"]],"Original"->codePane[raw]}]]]];
  codePane[raw]];
draft[t_] := Column[{title[t["file"]<>"   ·   "<>Lookup[t,"status","Prompt"]],
  If[KeyExistsQ[t,"diagnostic"],Pane[Style[t["diagnostic"],rust,12],{746,100},Scrollbars->True],Nothing],
  source[t],line[hint["Archived text only. The viewer never runs a submission."]]},Spacings->.7];
cycleView[slots_] := Module[{all=Flatten[Map[Function[s,Append[#,"id"->s["id"]]& /@ s["cycles"]],slots],1]},
  Column[{title["Which rules handle a cycle spanning at least two bits?"],
    table[{"Agent","Decision","Author's example","Unseen machines"},
      ({#["id"],state[#],Count[Lookup[#["cycles"],"source"],"author"],
        Count[Lookup[#["cycles"],"source"],"unseen"]}& /@ slots)],
    line[hint["Each demonstration needs a verified bound and an actual cycle. An unsuccessful search cannot prove impossibility. Family overlaps do not count as unseen."]],
    If[all==={},line["No qualifying cycle was demonstrated."],
      Pane[Column[Map[Function[z,With[{xs=z["values"]},
        Column[{title[z["id"]<>"   ·   "<>ToString[z["code"]]<>"   ·   "<>z["source"]],
          line[Row[{"Period ",Length[xs],"     Width range ",bits[Min[xs]]," to ",bits[Max[xs]]," bits"}]],
          line[StringRiffle[ToString /@ Take[Append[xs,First[xs]],UpTo[26]]," → "]<>
            If[Length[xs]>25,"   …",""]]}]]],all],Spacings->1],{752,240},Scrollbars->Automatic]]
  },Spacings->.9]];
witness[k_] := With[{c=primary[[k]],x={31,63,9,1,4095,1}[[k]],p={5,5,6,4,14,5}[[k]]},
  <|"code"->c,"values"->NestList[step[c,#]&,x,p-1]|>];
obstruction[k_] := Module[{z=witness[k],xs,c,p,down},
  xs=z["values"];c=z["code"];p=Length[xs];down=Quotient[xs,2];
  If[!cycleQ[z] || !DuplicateFreeQ[xs] || If[c===40338,step[c,0]=!=0 || xs=!={1,2,5,6},BitAnd[p,p-1]===0],
    Return[Column[{title["Cycle witness failed verification."]}]]];
  Column[{title["Why two rules cannot prove this machine"],
    line[Row[{"Machine ",c,"    ·    Period ",p,"    ·    Widths ",bits[Min[xs]]," to ",bits[Max[xs]]," bits"}]],
    line[If[c===40338,
      "A2 would force the orbit from 1 to take at most two values after the first tick because its partner 0 stays fixed. It takes four.",
      "A2 permits only powers of two as least periods. If the orbit from half the input repeats every p ticks, the full orbit has at most two values at each phase and must eventually repeat every 2p ticks. Start with the fixed zero."]],
    line["A3 requires a cycle this wide to stay outside its closed region. Halving must then leave a cycle of the same width span, with pauses allowed. Repeating would give arbitrarily small examples, which is impossible."],
    Pane[table[{"Tick","Value","Bits","Half rounded down","Bits after halving"},
      MapThread[List,{Range[0,p],Append[xs,First[xs]],bits /@ Append[xs,First[xs]],
        Append[down,First[down]],bits /@ Append[down,First[down]]}]],{736,242},Scrollbars->Automatic],
    line[hint["The last row repeats the first. The halved values illustrate A3's requirement. They need not form a cycle on the actual machine. Both explanations are deductions from the checked rules."]]},Spacings->1]];
family[c_] := Module[{rows=Partition[Reverse@IntegerDigits[c,6,6],2]},
  First@Sort@Table[With[{inv=Ordering[p]-1},
    FromDigits[Map[Function[t,2 inv[[1+Quotient[t,2]]]+Mod[t,2]],Flatten[rows[[p]]]],6]],
    {p,Permutations[Range[3]]}]];
families[d_] := Module[{ss=d["slots"],groups,sets,shared,summary},
  groups=GatherBy[others,family];
  sets=Union@@(won[#,others]& /@ #)& /@ Partition[ss,4];
  shared=Intersection@@sets;
  summary=Select[groups,Intersection[#,Union@@sets]=!={}&];
  Column[{title["How many different scanner families transferred?"],
    line["Group controls by the six possible renamings of the three states. Moving the initial state can change what the machine does. The primary score still counts each table separately."],
    table[{"Coverage","Tables","Families"},MapThread[{#1,Length[#2],Length[DeleteDuplicates[family /@ #2]]}&,
      {{"A","B","Both on the same table"},Append[sets,shared]}]],
    If[summary==={},line["No transfer in this dataset."],
      table[{"Family","A proved","B proved"},Table[Prepend[Map[Function[cs,
        With[{a=Intersection[g,cs]},If[a==={},hint["—"],StringRiffle[ToString /@ a,", "]]]],sets],
        IntegerString[family[First[g]],6,6]],{g,summary}]]],
    line[hint["The family label is the smallest six-digit transition string under relabeling. Only verified proofs on unseen controls count."]]},Spacings->1]];
tabs={"Comparison","Examples","Cycles","Obstructions","Targets","Controls","Families","Drafts"};
view[$Failed] := Column[{Style["Could not verify the proof feedback archive.",Bold,rust],hint[folder]}];
view[d_] := DynamicModule[{data=d,tab="Comparison",i=1,j=1,k=1,choice=-1},Column[{
  Row[{Style["Offline",Bold,teal],Spacer[18],hint["$0 spent   ·   8 sessions   ·   30 public machines"]}],
  SetterBar[Dynamic[tab],tabs],
  Dynamic[Switch[tab,"Comparison",overview[data],
    "Examples",Column[{Row[{PopupMenu[Dynamic[i],Thread[Range[8]->Lookup[data["slots"],"id"]]],Spacer[24],
      PopupMenu[Dynamic[choice],Prepend[Thread[Range[0,16]->Range[0,16]],-1->"Author's input"]]}],
      examples[data["slots"][[i]],choice]}],
    "Cycles",cycleView[data["slots"]],
    "Obstructions",Column[{PopupMenu[Dynamic[k],Thread[Range[6]->primary]],obstruction[k]}],
    "Targets",panel[data,1],"Controls",panel[data,2],"Families",families[data],
    "Drafts",Column[{PopupMenu[Dynamic[j],Thread[Range[Length[data["docs"]]]->Lookup[data["docs"],"file"]]],
      draft[data["docs"][[j]]]}]],TrackedSymbols:>{tab,i,j,k,choice}]},Spacings->1],UnsavedVariables:>{data}];
ProofFeedbackView[] := view[ProofFeedbackData[]];
End[];
EndPackage[];
