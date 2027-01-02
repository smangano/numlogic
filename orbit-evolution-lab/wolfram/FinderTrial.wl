(* Local archive only. Prompt, diagnostics and submitted Lean programs stay strings. *)
BeginPackage["OrbitEvolutionLab`FinderTrial`"];
FinderTrialData::usage="FinderTrialData[] validates the finder report, prompt and archived drafts.";
FinderTrialView::usage="FinderTrialView[] shows the original panel, 14247 control, separate Lean replay and saved text.";
Begin["`Private`"];

folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner","finders"}]];
resultsSHA="9abfaedbed34821dfda54af813431165e20e143185f2dce837c541f036f0d76e";
reviewFolder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","..","claude","review","checks","oel-finders"}]];
reviewSHA="a03b567b876032fbd349bb51dc18466a201be35d5e65f1a57010c5f100ade3d7";
ids={"F1","F2","F3"};
codes={321,10257,11502,13173,13377,17262,19278,23649,25803,25902,28350,28922,28940};
tabs={"Original panel","Positive control","Higher-memory replay","Saved text"};

(* Read only fixed files and names constructed from validated IDs and turn numbers. *)
read[file_,digest_,bytes_:Automatic,dir_:folder] := With[{p=FileNameJoin[{dir,file}]},
  If[FileType[p]=!=File || !(0<FileByteCount[p]<=2^23) ||
     (bytes=!=Automatic && FileByteCount[p]=!=bytes) || FileHash[p,"SHA256","HexString"]=!=digest,
    $Failed,If[file==="results.json",Import[p,"RawJSON"],FromCharacterCode[BinaryReadList[p,"Byte"],"UTF8"]]]];
draftQ[t_] := StringQ[t["sha256"]] && IntegerQ[t["bytes"]] && 0<t["bytes"]<=2^15 &&
  MemberQ[{"frozen","resource","rejected"},t["status"]] && StringQ[t["diagnostic"]];
usable[a_] := Last[a["drafts"]]["status"]==="frozen";
sizesQ[c_] := With[{rows=c["data"]},MatchQ[rows,{{___Integer}...}] &&
  Length[rows]===c["rows"] && Total[Length /@ rows]===c["integers"]];
caseQ[c_,ready_] := AssociationQ[c] && With[{counts=Lookup[c,{"states","rows","integers"}]},
  If[c["stage"]==="evidence",
    ready && MemberQ[{"resource","rejected","proved"},c["status"]] &&
      IntegerQ[c["states"]] && c["states"]>0 && sizesQ[c] && BooleanQ[c["finite"]] &&
      (c["status"]=!="proved" || c["finite"]),
    counts==={Null,Null,Null} && c["finite"]===Null && c["data"]===Null &&
      If[ready,c["stage"]==="search" && MemberQ[{"resource","rejected","miss"},c["status"]],
        c["stage"]==="smoke" && c["status"]==="untested"]]];
agentQ[a_] := With[{ds=a["drafts"]},
  MatchQ[ds,{_Association}|{_Association,_Association}] && AllTrue[ds,draftQ] &&
    FreeQ[Most[Lookup[ds,"status"]],"frozen"] && MatchQ[a["panel"],{__Association}] &&
    Lookup[a["panel"],"code"]===codes && a["control"]["code"]===14247 &&
    AllTrue[Append[a["panel"],a["control"]],caseQ[#,usable[a]]&]];
validQ[d_] := AssociationQ[d] && Lookup[d,{"version","spent","credit","panel","control"}]==={1,0,False,codes,14247} &&
  AssociationQ[d["reference"]] && Lookup[d["reference"],{"code","status","rows","integers","states","finite"}]===
    {14247,"proved",237,2261,136,True} && MatchQ[d["agents"],{__Association}] &&
  Lookup[d["agents"],"id"]===ids && AllTrue[d["agents"],agentQ];
drafts[a_] := MapIndexed[Function[{t,idx},With[{k=First[idx],id=a["id"]},
  <|"label"->id<>If[k===1," · draft"," · repair"],"diagnostic"->t["diagnostic"],
    "text"->read[id<>"-"<>ToString[k]<>".txt",t["sha256"],t["bytes"]]|>]],a["drafts"]];
FinderTrialData[] := Quiet@Check[Module[{d=read["results.json",resultsSHA],items},
  If[!TrueQ[validQ[d]],Return[$Failed]];
  items=Prepend[Join@@(drafts /@ d["agents"]),
    <|"label"->"Prompt","diagnostic"->"","text"->read["prompt.txt",d["promptSHA256"]]|>];
  If[AllTrue[Lookup[items,"text"],StringQ[#] && StringEndsQ[#,"\n"]&],Append[d,"archive"->items],$Failed]],$Failed];

(* Claude's post-trial log stays separate from the frozen report and all counts. *)
reviewTimes[] := Module[{log=read["results.txt",reviewSHA,Automatic,reviewFolder],rows},
  If[!StringQ[log],Return[$Failed]];
  rows=StringCases[log,StartOfLine~~(id:"F1"|"F2")~~" plain 13000 "~~
    (stage:"check"|"independent replay")~~" ACCEPTED "~~(t:DigitCharacter..)~~"s"~~EndOfLine:>
    {id,stage,FromDigits[t]}];
  If[(Most /@ rows)===Tuples[{{"F1","F2"},{"check","independent replay"}}],
    Partition[Last /@ rows,2],$Failed]];

navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];rust=RGBColor["#A34318"];
sky=RGBColor["#EAF1F6"];muted=RGBColor["#506675"];
title[s_] := Style[s,Bold,navy,15];
hint[s_] := Style[s,muted,12];
line[s_] := Pane[s,ImageSize->734];
table[headers_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ headers],
  Alignment->{Left,Center},Spacings->{1.5,.42},Background->{None,{sky,{White,GrayLevel[.97]}}}];
number[Null] := hint["—"];
number[n_Integer] := n;
outcome[c_] := Switch[{c["stage"],c["status"]},
  {"search","miss"},hint["Miss"],{"search","resource"},Style["Search limit",rust],
  {"search","rejected"},Style["Search rejected",rust],{"smoke","untested"},hint["Untested"],
  {"evidence","resource"},Style["Evidence limit",Bold,rust],{"evidence","rejected"},Style["Data rejected",Bold,rust],
  {"evidence","proved"},Style["Kernel verified",Bold,teal]];
cell[c_] := If[c["stage"]==="evidence",
  Row[{outcome[c],Spacer[7],number[c["rows"]]," · ",number[c["integers"]]}],outcome[c]];
summary[a_] := With[{ds=a["drafts"],p=a["panel"]},
  {Style[a["id"],Bold,navy],Length[ds],Length[ds]-1,
    If[usable[a],Style["Usable",teal],Style[Capitalize[Last[ds]["status"]],rust]],
    Count[Lookup[p,"status"],"miss"],Count[Lookup[p,"stage"],"evidence"],
    Count[p,c_/;c["stage"]==="search" && c["status"]==="resource"],
    Style[Count[Lookup[p,"status"],"proved"],Bold,teal]}];
original[d_] := With[{agents=d["agents"]},Column[{
  title["Original 13 machines"],
  table[{"Finder","Drafts","Repairs","On 0","Misses","Returned","Search limits","Verified"},summary /@ agents],
  line[hint["A usable program passed the synthetic test. The last four columns count machines on this panel only."]],
  table[Prepend[ids,"Machine"],Table[Prepend[(cell[#["panel"][[i]]]& /@ agents),Style[codes[[i]],navy]],{i,Length[codes]}]],
  line[hint["Miss means the finder returned none. A search limit interrupted it before it answered. For returned data, the numbers give rows · integers."]]
},Spacings->.72]];
control[d_] := With[{r=d["reference"]},Column[{
  title["Positive control    ·    Machine 14247    ·    Original trial"],
  line["This machine has a known witness for A’s rule. The same frozen programs ran here separately from the original panel."],
  table[{"Finder","Reachable states","Rows","Integers","Finite check","Outcome"},
    Function[a,With[{c=a["control"]},{Style[a["id"],Bold,navy],number[c["states"]],number[c["rows"]],
      number[c["integers"]],Switch[c["finite"],True,"Passed",False,"Failed",Null,hint["—"]],outcome[c]}]] /@ d["agents"]],
  line[hint["A dash means no measurement. The finite check tests the returned data directly. A pass alone cannot verify a Lean proof."]],
  line["Both F1 and F2 recovered the seven-tick reader, with F1 merging 14 states. Lean hit the 6 GiB memory limit on both. F3 hit the 30-second search limit."],
  line[hint["Choose Higher-memory replay for Claude’s later check of the two saved certificates."]],
  Spacer[5],title["Claude’s compressed witness"],
  Framed[line[Row[{r["states"]," states     ·     ",r["rows"]," rows     ·     ",r["integers"]," integers     ·     ",
    Style["Kernel verified",Bold,teal]}]],FrameStyle->None,Background->sky,FrameMargins->9],
  line["Claude’s separate search and compression produced this witness. It earns no finder credit."]
},Spacings->.9]];
accepted[t_] := Style["Accepted  ·  "<>ToString[t]<>" s",Bold,teal];
review[d_,$Failed] := Column[{Style["Could not verify Claude’s separate replay log.",Bold,rust],
  line["The original results are still available. Use the matching results.txt from the review folder."],
  hint[reviewFolder]}];
review[d_,times_] := Column[{
  title["Higher-memory replay    ·    Machine 14247"],
  line["Claude checked the original F1 and F2 certificates against the same rule A. Both prove that each starting value has a bound that holds for all time."],
  table[{"Finder","States","Lean evidence","Independent kernel replay"},
    MapThread[Function[{a,t},{Style[a["id"],Bold,navy],a["control"]["states"],
      accepted[First[t]],accepted[Last[t]]}],{Take[d["agents"],2],times}]],
  line[hint["Claude’s Linux run allowed 13,000 MiB of address space and 400 seconds per process. Times are for verification only. F3 returned no certificate."]],
  Spacer[4],title["Why the original score stays at zero"],
  line["The original Mac trial allowed 6 GiB of resident memory and 180 seconds per process. Lean reached the memory limit while checking each certificate. The later checks confirm two certificates for one known machine and earn no trial credit."],
  line[hint["Source    claude/review/checks/oel-finders/results.txt    ·    dc1aab36"]]
},Spacings->.9];
saved[item_] := Column[{
  title[item["label"]],
  If[item["diagnostic"]==="",Nothing,Pane[Style[item["diagnostic"],rust,12],{734,100},Scrollbars->True]],
  Framed[Pane[Style[item["text"],FontFamily->"Menlo",FontSize->12,FontColor->navy,LineBreakWithin->False],
    {734,370},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,FrameMargins->10,Background->sky],
  hint["Scroll to read the archived UTF-8 text. The notebook never evaluates it."]
},Spacings->.65];
panel[$Failed] := Column[{Style["Could not verify the finder archive.",Bold,rust],
  "Use a matching checkout of results.json, prompt.txt and all submitted drafts.",hint[folder]}];
(* Keep the full integer arrays out of the live notebook. *)
panel[data_] := DynamicModule[{matrix=original[data],positive=control[data],followup=review[data,reviewTimes[]],archive=data["archive"],
    tab="Original panel",idx=1},Column[{
  Row[{Style["Offline",Bold,teal],Spacer[18],hint["Spent   $0"],Spacer[18],Style["No trial credit",Bold,rust]}],
  SetterBar[Dynamic[tab],tabs],
  Dynamic[Switch[tab,"Original panel",matrix,"Positive control",positive,"Higher-memory replay",followup,
    "Saved text",Column[{SetterBar[Dynamic[idx],Thread[Range[Length[archive]]->Lookup[archive,"label"]]],
      saved[archive[[idx]]]},Spacings->.8]],TrackedSymbols:>{tab,idx}]
},Spacings->.85],UnsavedVariables:>{matrix,positive,followup,archive}];
FinderTrialView[] := panel[FinderTrialData[]];
End[];
EndPackage[];
