(* Local records only. All Lean terms, program text and messages stay inert. *)
BeginPackage["OrbitEvolutionLab`AlternativeRules`"];
AlternativeRulesData::usage="AlternativeRulesData[] verifies the local results, prompts and drafts.";
AlternativeRulesView::usage="AlternativeRulesView[] shows the two panels, individual attempts and draft history.";
Begin["`Private`"];
folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner","new-rules"}]];
manifestSHA="d71c82af8775850096d49d76b47f326b6e7fc982ed89068ddf676641f5446851";
resultSHA="4fdbe2e86a3bd7e3ed22f6453e3f49c6ad23dfdb51e83c49fcaa7caea0d36201";
cycleSHA="bd78fb0a1bb7b3c342d0d4c6a05cbdc765d8ae0e68957365a54f4a3520693625";
ids={"R1","R2","R3","R4"};
primary={5022,28935,13814,40338,13820,40554};
others={315,321,2469,9450,10134,10257,11502,13173,13377,13815,14235,14247,
  14252,17169,17262,19278,23649,25803,25902,28350,28706,28922,28940,40374};
read[file_,digest_] := With[{p=FileNameJoin[{folder,file}]},
  If[FileType[p]=!=File || !(0<FileByteCount[p]<=2^24) || FileHash[p,"SHA256","HexString"]=!=digest,
    $Failed,If[StringEndsQ[file,".json"],Import[p,"RawJSON"],FromCharacterCode[BinaryReadList[p,"Byte"],"UTF8"]]]];
caseQ[a_,c_] := AssociationQ[c] && Switch[c["stage"],
  "search",c["data"]===Null && MemberQ[{"miss","resource","rejected"},c["status"]],
  "evidence",a["status"]==="accepted" && MatchQ[c["data"],{{___Integer}...}] &&
    MemberQ[{"proved","resource","rejected"},c["status"]],
  "diagnostic",a["status"]==="diagnostic" && MatchQ[c["data"],{{___Integer}...}] &&
    MemberQ[{"check-true","check-false","resource","rejected"},c["status"]],
  "unavailable",StringStartsQ[a["status"],"unavailable-"] && c["data"]===Null && c["status"]==="untested",
  _,False];
agentQ[a_] := AssociationQ[a] && Lookup[a["main"],"code"]===primary && Lookup[a["controls"],"code"]===others &&
  AllTrue[Join[a["main"],a["controls"]],caseQ[a,#]&];
validQ[d_] := AssociationQ[d] &&
  Lookup[d,{"version","main","controls","spent","credit","evidenceMiB","evidenceSeconds"}]===
    {1,primary,others,0,False,13000,400} && Lookup[d["agents"],"id"]===ids && AllTrue[d["agents"],agentQ];
AlternativeRulesData[] := Quiet@Check[Module[{d=read["results.json",resultSHA],m=read["frozen.json",manifestSHA],cycles=read["cycles.json",cycleSHA],docs},
  If[!TrueQ[validQ[d]] || !ListQ[m] || Lookup[m,"id"]=!=ids || !ListQ[cycles] ||
    Lookup[cycles,"code"]=!=primary,Return[$Failed]];
  docs=Join[{<|"file"->"rule.txt","sha256"->"a33681f9ae36bb32ab8e86113411737da86e0ad1b42558ee5d68972b23173a00"|>,<|"file"->"finder.txt","sha256"->"b0c8e5113f5769892a19024c9f9118c825248b35b2e27f5891a4990e9b1d76e8"|>},
    Join@@Lookup[m,"drafts"]];
  docs=Map[Function[t,Append[t,"text"->read[t["file"],t["sha256"]]]],docs];
  If[!AllTrue[Lookup[docs,"text"],StringQ],Return[$Failed]];
  Join[d,<|"docs"->docs,"cycles"->Lookup[cycles,"cycle"]|>]],$Failed];
navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];rust=RGBColor["#A34318"];
sky=RGBColor["#EAF1F6"];muted=RGBColor["#506675"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
line[s_] := Pane[s,ImageSize->756];
table[h_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ h],Alignment->{Left,Center},
  Spacings->{1.45,.42},Background->{None,{sky,{White,GrayLevel[.97]}}}];
outcome[r_] := Switch[r["status"],
  "proved",Style["Verified",Bold,teal],"miss",hint["Miss"],"untested",hint["Untested"],
  "check-true",Style["Test only",rust],"check-false",hint["False"],
  "resource",Style["Limit",rust],"rejected",Style["Rejected",rust]];
count[a_,key_] := Count[Lookup[a[key],"status"],"proved"];
label[a_] := Switch[a["status"],"accepted","Verified rule","diagnostic","Test only",
  "unavailable-finder","No finder",_,"No test"];
totals[d_] := With[{agents=d["agents"]},table[{"Session","General proof","Six targets","24 controls","Search misses","Limits"},
  Function[a,With[{rows=Join[a["main"],a["controls"]]},
    {Style[a["id"],Bold,navy],label[a],Style[count[a,"main"],Bold,teal],count[a,"controls"],
     Count[Lookup[rows,"status"],"miss"],Count[Lookup[rows,"status"],"resource"]}]] /@ agents]];
matrix[d_,key_] := With[{cols=Lookup[d["agents"],key]},
  table[Prepend[ids,"Machine"],MapThread[Prepend[outcome /@ #2,Style[#1,Bold,navy]]&,{d[key],Transpose[cols]}]]];
overview[d_] := Column[{title["Did any method extend the portfolio?"],totals[d],
  line[hint["The two coverage columns count verified applications. Misses and limits cover all 30 machines."]],
  title["Six targets outside the existing portfolio"],matrix[d,"main"],
  line["A miss means the finder returned no data. A limit leaves the result unresolved. A Boolean test alone earns no credit. Select a machine for details."]},Spacings->1];
cyclePanel[cycle_] := Module[{xs=Append[cycle,First[cycle]],widths},
  widths=IntegerLength[#,2]& /@ xs;
  Column[{title["Why R1 and R4 cannot work here"],
    table[Prepend[Range[0,Length[cycle]],"Tick"],{Prepend[xs,"Value"],Prepend[widths,"Bits"]}],
    line["R1 would spend a point on every rise with no way to earn it back. This cycle returns to its starting value."],
    line[Row[{"R4 allows a cycle to vary by at most one bit. The width here goes from ",Min[widths]," to ",Max[widths]," bits."}]],
    line[hint["These cycle examples explain the results. The agents never saw them."]]},Spacings->.55]];
detail[d_,i_] := With[{a=d["agents"],rows=Join@@@({#["main"],#["controls"]}& /@ d["agents"])},
  Column[{title["Machine "<>ToString[Join[primary,others][[i]]]<>"   ·   "<>If[i<=6,"Target","Control"]],
    table[{"Session","Rule","Last stage","Data rows","Integers","Result"},
      MapThread[Function[{p,c},With[{m=c["data"]},
        {p["id"],label[p],c["stage"],If[ListQ[m],Length[m],"—"],
         If[ListQ[m],Total[Length /@ m],"—"],outcome[c]}]],{a,rows[[All,i]]}]],
    line[hint["A dash means no data returned. Zero rows is a valid response when the test can compute the answer itself."]],
    If[i<=6,cyclePanel[d["cycles"][[i]]],Nothing],
    Pane[Column[MapThread[Function[{p,c},If[!StringQ[c["diagnostic"]] || c["diagnostic"]==="",Nothing,
      line[Column[{hint[p["id"]],Style[c["diagnostic"],rust,12]}]]]],{a,rows[[All,i]]}]],{760,145},Scrollbars->Automatic]
  },Spacings->1]];
codePane[s_] := Framed[Pane[Style[s,FontFamily->"Menlo",FontColor->navy,FontSize->12,LineBreakWithin->False],
  {746,335},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,Background->sky,FrameMargins->8];
source[t_] := Module[{raw=t["text"],obj},
  If[StringContainsQ[t["file"],"-rule-"],
    obj=Quiet@Check[ImportByteArray[ByteArray[ToCharacterCode[raw,"UTF8"]],"RawJSON"],$Failed];
    If[AssociationQ[obj] && AllTrue[Lookup[obj,{"check","proof"}],StringQ],
      Return[TabView[{"Check"->codePane[obj["check"]],"Proof"->codePane[obj["proof"]],"Original"->codePane[raw]}]]]];
  codePane[raw]];
draft[t_] := Column[{title[t["file"]<>"   ·   "<>Lookup[t,"status","Prompt"]],
  If[KeyExistsQ[t,"diagnostic"],Pane[Style[t["diagnostic"],rust,12],{746,105},Scrollbars->True],Nothing],
  source[t],line[hint["Archived text only. The viewer never executes a submission."]]},Spacings->.7];
ideas= {
  {"R1   ·   Spend a point on every numerical rise",
   "An integer score can never increase. Whenever the machine produces a larger number it must lower that score. This excludes every cycle with two different values."},
  {"R2   ·   Follow a smaller starting value",
   "Start a second orbit from a smaller number. The two must stay related, even when the second pauses. If a bound on the second always gives a bound on the first, induction carries the proof from zero to every start."},
  {"R3   ·   Use two scores and a threshold",
   "Outside a finite region, compare two digit scores in order. The first may drop. When it holds steady, the second cannot increase and bounds the number of digits."},
  {"R4   ·   Compare all remaining digit costs",
   "At every cut, count how much cost remains in the unread bits. Compare these lists at the first difference. A profile can drop even as it grows longer. The first zero in this profile is at the bit width or one position later. It must stay fixed around a cycle."}};
methods[] := Column[Join[{title["What did each session propose?"]},
  Flatten[({line[Style[First[#],Bold,teal,13]],line[Last[#]]}& /@ ideas),1],
  {line[hint["Each idea still needs a general proof and a certificate on the chosen machine. Check Results for the score."]]}],Spacings->.8];
tabs={"Results","Methods","Controls","Machine","Drafts"};
view[$Failed] := Column[{Style["Could not verify the offline rule archive.",Bold,rust],hint[folder]}];
view[d_] := DynamicModule[{data=d,tab="Results",i=1,j=1},Column[{
  Row[{Style["Offline",Bold,teal],Spacer[18],hint["$0 spent   ·   4 sessions   ·   30 public machines"]}],
  SetterBar[Dynamic[tab],tabs],
  Dynamic[Switch[tab,"Results",overview[data],"Methods",methods[],
    "Controls",Column[{title["24 machines covered by earlier methods"],matrix[data,"controls"]}],
    "Machine",Column[{PopupMenu[Dynamic[i],Thread[Range[30]->Join[primary,others]]],detail[data,i]}],
    "Drafts",Column[{PopupMenu[Dynamic[j],Thread[Range[Length[data["docs"]]]->Lookup[data["docs"],"file"]]],
      draft[data["docs"][[j]]]}]],TrackedSymbols:>{tab,i,j}]},Spacings->1],UnsavedVariables:>{data}];
AlternativeRulesView[] := view[AlternativeRulesData[]];
End[];
EndPackage[];
