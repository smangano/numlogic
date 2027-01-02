(* The saved Lean terms stay strings. Only the report and its three pinned answers are read. *)
BeginPackage["OrbitEvolutionLab`CompletionCheck`"];
CompletionCheckData::usage="CompletionCheckData[] loads the verified Step 1 archive.";
CompletionCheckView::usage="CompletionCheckView[] compares three first drafts and their saved Lean verdicts.";
Begin["`Private`"];

folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner","completion"}]];
resultsSHA="99dfb113d3abbf8473dbf98d3f902f53ca0b6111c3ecb4eea86bdde9e4ea17e1";
ids={"A","B","C"};
read[file_,digest_] := With[{p=FileNameJoin[{folder,file}]},
  If[FileType[p]===File && 0<FileByteCount[p]<=2^16 && FileHash[p,"SHA256","HexString"]===digest,
    Import[p,"RawJSON"],$Failed]];
loadAnswer[r_] := With[{a=read[r["id"]<>".txt",r["sha256"]]},
  If[AssociationQ[a] && AllTrue[Lookup[a,{"check","proof"}],StringQ] && a["obligations"]==={} &&
    If[r["rule"]==="accepted",r["witness"]==="verified" && MatchQ[r["data"],{{___Integer}..}],
      r["rule"]==="rejected" && r["witness"]==="untested" && r["data"]===Null && StringQ[r["diagnostic"]]],
    Append[r,"answer"->a],$Failed]];
CompletionCheckData[] := Quiet@Check[Module[{d=read["results.json",resultsSHA],rows},
  If[!AssociationQ[d] || Lookup[d,{"version","spent","credit","witnessCode","witnessSource"}]=!=
      {1,0,False,0,"manual after submission"} || Lookup[d["agents"],"id"]=!=ids,Return[$Failed]];
  rows=loadAnswer /@ d["agents"];
  If[AllTrue[rows,AssociationQ],Append[d,"agents"->rows],$Failed]],$Failed];

navy=RGBColor["#19364B"];teal=RGBColor["#006F6D"];rust=RGBColor["#A34318"];sky=RGBColor["#EAF1F6"];
hint[s_] := Style[s,RGBColor["#506675"],12];
summary[rows_] := Grid[Prepend[
  ({Style[#["id"],Bold,navy],#["characters"],#["bytes"],
    Style[Capitalize[#["rule"]],Bold,If[#["rule"]==="accepted",teal,rust]],Capitalize[#["witness"]]}& /@ rows),
  Style[#,Bold,navy,12]& /@ {"Agent","Characters","UTF-8 bytes","Lean rule","Manual witness on code 0"}],
  Alignment->{Left,Center},Spacings->{2.1,.55},Background->{None,{sky,{White,GrayLevel[.97]}}}];
detail[r_,field_] := Column[{
  If[r["witness"]==="verified",
    Row[{Style["Verified on synthetic code 0",Bold,teal],Spacer[15],"Manual certificate   ",
      Style[ExportString[r["data"],"RawJSON","Compact"->True],FontFamily->"Menlo",navy]}],
    Column[{Style["Lean rejected the rule. The witness went untested.",Bold,rust],
      Pane[Style[r["diagnostic"],FontFamily->"Menlo",12,rust],ImageSize->734]}]],
  Framed[Pane[Style[r["answer"][field],FontFamily->"Menlo",FontSize->12,FontColor->navy,LineBreakWithin->False],
    {734,292},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,FrameMargins->10,Background->sky],
  hint["Scroll in either direction to read the saved Lean text. The viewer never evaluates it."]
},Spacings->.65];
panel[$Failed] := Column[{Style["Could not verify the Step 1 archive.",Bold,rust],
  "Use a matching checkout of results.json and all three answers.",hint[folder]}];
panel[data_] := DynamicModule[{rows=data["agents"],i=1,field="check"},
  Column[{
    Row[{Style["One reply per agent",Bold,teal],Spacer[18],Style["No trial credit",Bold,rust],
      Spacer[18],hint["No token or cost estimate"]}],
    summary[data["agents"]],
    hint["Sizes count the full JSON reply, excluding the final newline added for storage."],
    Row[{hint["Answer"],SetterBar[Dynamic[i],Thread[Range[3]->ids]],Spacer[12],
      SetterBar[Dynamic[field],{"check"->"Check","proof"->"Proof"}]},Spacer[9]],
    Dynamic[detail[rows[[i]],field],TrackedSymbols:>{i,field}]
  },Spacings->.85],UnsavedVariables:>{rows}];
CompletionCheckView[] := panel[CompletionCheckData[]];
End[];
EndPackage[];
