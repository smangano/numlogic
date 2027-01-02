(* Only local archives and the scanner below. No compiler or external calls. *)
BeginPackage["OrbitEvolutionLab`A4Finders`"];
A4FinderData::usage="A4FinderData[] verifies the archive and reads the fixed-rule experiment.";
A4FinderView::usage="A4FinderView[] compares the programs, rule, traces and paired orbits.";
Begin["`Private`"];
folder=ExpandFileName[FileNameJoin[{DirectoryName[$InputFileName],"..","examples","d2","examiner","a4"}]];
hashes=<|"traces.json"->"3b84ff5115f2167bed0753c817f79c4a0811724320143df88e84cae39a894c53",
"results.json"->"fe81eed466493fc85d2f110f7f759c0a4cdde8094d7f5d0c4504428513158e85",
"sources.json"->"ca849f184b3c17477113d3f9527591026ca08d31cc2a76e8bb8b9d8f2188400c",
"../feedback/A4-rule-3.txt"->"995fbd3a987831cafe5ebc97c3f0a98123cb74fbbfebd364c3f5c34ac92fe06c"|>;
methods={"iris","cedar","mica","predicates"};
names={"Iris","Cedar","Mica","Predicates"};
codes={13820,40554,37550,321};
read[n_,h_] := With[{f=FileNameJoin[{folder,n}]},
  If[FileType[f]=!=File || !(0<FileByteCount[f]<=2^25) || FileHash[f,"SHA256","HexString"]=!=h,
    $Failed,If[StringEndsQ[n,".json"],Import[f,"RawJSON"],FromCharacterCode[BinaryReadList[f,"Byte"],"UTF8"]]]];
A4FinderData[] := Quiet@Check[Module[{d,p,r,t,s},
  {d,p,t,r}=read[#,hashes[#]]& /@ {"results.json","sources.json","traces.json","../feedback/A4-rule-3.txt"};
  If[!AssociationQ[d] || !AssociationQ[p] || !StringQ[r] || !ListQ[t],Return[$Failed]];
  If[Lookup[d,{"version","rule","spent","credit","targets","controls","seconds","mib","sources"}]=!=
    {1,hashes["../feedback/A4-rule-3.txt"],0,False,Take[codes,2],Drop[codes,2],30,2048,hashes["sources.json"]} ||
    !AllTrue[Keys[p],!StringContainsQ[#,{"/",".."}] && read[#,p[#]]=!=$Failed&] ||
    Lookup[d["methods"],"name"]=!=methods || !AllTrue[d["methods"],Lookup[#["cases"],"code"]===codes&] ||
    !AllTrue[Join@@Lookup[d["methods"],"cases"],#["status"]=!="proved" || (#["stage"]==="evidence" && ListQ[#["data"]])&] ||
    Lookup[t,"code"]=!=Join[ConstantArray[13820,8],ConstantArray[40554,8]],Return[$Failed]];
  s=ImportByteArray[ByteArray[ToCharacterCode[r,"UTF8"]],"RawJSON"];
  Join[d,<|"traces"->t,"ruleText"->s|>]],$Failed];

step[c_,x_] := Module[{rows=Reverse@IntegerDigits[c,6,6],q=0,out},
  out=Table[With[{e=rows[[2 q+b+1]]},q=Quotient[e,2];Mod[e,2]],
    {b,Join[If[x===0,{},Reverse@IntegerDigits[x,2]],{0,0}]}];
  FromDigits[Reverse@Rest[out],2]];
bits[0]=0;
bits[n_]:=IntegerLength[n,2];
navy=RGBColor["#16364E"];teal=RGBColor["#007669"];rust=RGBColor["#AD4B16"];
sky=RGBColor["#E6F0F5"];muted=RGBColor["#536978"];
title[s_] := Style[s,Bold,navy,16];
line[s_] := Pane[s,ImageSize->744];
hint[s_] := line[Style[s,muted,12]];
table[h_,rows_] := Grid[Prepend[rows,Style[#,Bold,navy,12]& /@ h],
  Alignment->{Left,Center},Spacings->{1.5,.5},Background->{None,{sky,{White,GrayLevel[.97]}}}];
out[z_] := Switch[z["status"],"proved",Style["Proof",Bold,teal],"miss",Style["Miss",muted],
  "resource",Style["Limit",rust],"rejected",Style["Rejected",rust],_,Style["Unknown",rust]];
caseAt[d_,j_,c_] := d["methods"][[j]]["cases"][[First@FirstPosition[codes,c]]];
grid[d_] := table[Prepend[codes,"Finder"],
  Table[Prepend[Table[out[caseAt[d,j,c]],{c,codes}],names[[j]]],{j,4}]];
score[d_,k_] := Count[Table[AnyTrue[Range[4],caseAt[d,#,c]["status"]==="proved"&],{c,k}],True];
overview[d_] := Column[{title["Can a new search make the same proof work?"],
  line["The first two columns are the targets. The last two check that a finder still works on A4's own example and an earlier transfer."],
  grid[d],
  hint["Proof means the original Lean checker accepted a certificate. Miss means no graph was returned. Rejected and Limit apply at the stage shown under Evidence."],
  table[{"Distinct machines with proofs","Targets","Controls"},
    {{"Across all four programs",score[d,Take[codes,2]],score[d,Drop[codes,2]]}}],
  title["Why all four searches missed the targets"],
  line["Exclusion shows exact width differences of 67 and 64 bits. Both exceed the 63-bit maximum that A4 can certify with these coefficients."],
  title["One rule and four searches"],
  line["Start the partner at half the input, rounded down. Advance both numbers at every tick. A4 asks for a finite graph of paired digits that contains these starts and stays closed under a joint tick."],
  line["A certificate bounds the first orbit's current value by B + M times its partner's current value. Proving boundedness for the smaller start then gives boundedness for the larger start by induction."],
  hint["Both targets were public during development. The fourth program is a control using predicate abstraction and refinement. No exercise here can change the saved scores."]},Spacings->1.1];
codePane[s_,height_:286] := Framed[Pane[Style[s,FontFamily->"Menlo",FontSize->12,FontColor->navy,
   LineBreakWithin->False],{725,height},Scrollbars->True,ImageSizeAction->"Scrollable"],FrameStyle->None,Background->sky];
evidence[d_,j_,c_] := Module[{z=caseAt[d,j,c],a,edges,w},
  Column[{title[names[[j]]<>"    ·    "<>ToString[c]],
    table[{"Outcome","Last stage","Search (s)","Conversion (s)"},
      {{out[z],z["stage"],Lookup[z,"searchSeconds","—"],Lookup[z,"conversionSeconds","—"]}}],
    If[KeyExistsQ[z,"diagnostic"],line[Style[z["diagnostic"],rust]],Nothing],
    If[KeyExistsQ[z,"data"],a=z["data"]; edges=Select[Drop[a,4],Length[#]===4&];
      w=Select[Drop[a,4],Length[#]===5&];
      Column[{table[{"States","Edges","Simulation rows","B at start","M","Integers"},
        {{Length[a[[2]]]-1,Length[edges],Length[w],a[[2,2]],a[[2,1]],Length[Flatten[a]]}}],
        hint["An edge reads a bit of x and a bit of its partner. A simulation row says how a paired tick at that edge is matched by the graph."],
        TabView[{"Edges"->Pane[table[{"From","x bit","y bit","To"},edges],{730,175},Scrollbars->Automatic],
          "Simulation"->Pane[table[{"From","x state","y state","Match"},Take[#,4]& /@ w],{730,175},Scrollbars->Automatic]}]}],
      hint["There is no certificate here. The Exclusion tab gives a separate argument for the two targets."]],
    title["Search log"],codePane[StringRiffle[Take[Lookup[z,"log",{}],-Min[60,Length[Lookup[z,"log",{}]]]],"\n"],135],
    hint["Last 60 lines at most. Timings are observations from this run. They can vary across computers."]},Spacings->.7]];
traces[d_,c_,i_] := Module[{all=Select[d["traces"],#["code"]===c&],p,lines},
  p=all[[i]]["path"];
  lines=Table[With[{path=z["path"]},{z["depth"],z["sensitive"],Length[path],Last[path][[1]],Last[path][[2]],z["reason"]}],{z,all}];
  Column[{title["Where the original search stopped"],
    line["Each row is a setting of the original A4 finder. Its depth and sensitivity determine which states the search merges. Counts refer to the graph at the start of each round."],
    table[{"Depth","Sensitive","Rounds","States","Edges","Stop"},MapIndexed[If[First[#2]===i,Style[#,Bold,teal]& /@ #1,#1]&,lines]],
    title["Selected run"],
    table[{"Round","States","Edges"},MapIndexed[Prepend[#1,First[#2]]&,p]],
    hint["Expansion stopped means the graph was unchanged or a new state would have exceeded 54 states. The original finder returns the same signal for both."]},Spacings->.8]];
seed[t_,k_] := 2^t (1+2 Quotient[4^k-1,3])-1;
widths[c_,t_,k_] := With[{y=seed[t,k]},
  Transpose[(bits /@ NestList[step[c,#]&,#,12])& /@ {2 y+1,y}]];
orbits[c_,t_,k_] := Module[{a=widths[c,t,k],diff,b,pts},
  diff=Subtract@@@a;b=Max[1,Max[Abs[diff]]];
  pts=Transpose[{Range[0,12],diff}];
  Column[{title["How far ahead can the first orbit get?"],
    line[Row[{"Read y from the lowest bit. Start with ",t," ones and append ",k," pairs of 0 then 1. Set x = 2y + 1."}]],
    line[Row[{"Width of x minus width of y    ·    largest observed gap   ",Style[Max[diff],Bold,teal]," bits"}]],
    Graphics[{GrayLevel[.65],Line[{{0,0},{12,0}}],teal,Thick,Line[pts],PointSize[.012],Point[pts],
       Table[{navy,Text[Style[diff[[i+1]],12,Bold],{i,diff[[i+1]]+.13 b}],
         Text[Style[i,muted,11],{i,Min[0,Min[diff]]-.17 b}]},{i,0,12}]},
       PlotRange->{{-.45,12.45},{Min[0,Min[diff]]-.28 b,Max[diff]+.28 b}},ImageSize->720,AspectRatio->.2],
    Pane[table[{"Tick","Width of x","Width of y","Difference"},
      Table[{i-1,a[[i,1]],a[[i,2]],diff[[i]]},{i,Length[a]}]],{726,158},Scrollbars->Automatic],
    hint["Direct scanner simulation only. A4 coefficients below 2^63 would require a gap of at most 63. A finite sample below that threshold cannot establish a uniform bound."]},Spacings->.8]];
(* Two fixed review examples. In the common table 11 is inert. A row
   receiving z copies of 01 emits Floor[(z+2-q)/2] if z is positive. *)
pairs[13820]=24595658764946068821;
pairs[40554]=30744573456182586026;
longWidths[c_,t_,n_,extra_] := Module[
  {rows={0,3,4,1,1,5},start=If[c===13820,1,0],q,z=n,block,tail={},scan,delta},
  scan[word_] := Table[With[{e=rows[[2 q+b+1]]},q=Quotient[e,2];Mod[e,2]],{b,word}];
  block=ConstantArray[1,t+extra];
  Prepend[Table[
    q=start; block=Rest[scan[block]];
    If[z>0,delta=z+2-q; q=2-Mod[delta,2]; z=Quotient[delta,2]];
    tail=scan[Join[tail,{0,0}]];
    While[tail=!={} && Last[tail]===0,tail=Most[tail]];
    Length[block]+2 n+Length[tail], {t}],t+extra+2 n]];
longPair[c_,t_,n_] := Transpose[longWidths[c,t,n,#]& /@ {1,0}];
obstruction[c_,h_] := Module[{n=pairs[c],a,d,w},
  a=longPair[c,64,n]; d=Subtract@@@a; w=a[[h+1]];
  Column[{title["An exact counterexample to the A4 width limit"],
    line[Row[{"Take y with 64 low ones, followed by ",Style[n,Bold]," copies of 01, low bit first. Set x = 2y + 1."}]],
    hint["The pair 11 copies itself and leaves the scanner unchanged. We can count how many pairs still read 01, keeping only the low and high ends explicit."],
    Graphics[{Directive[Dashed,rust],Line[{{0,63},{64,63}}],
      Text[Style["A4 maximum   63",rust,12],{11,67}],Directive[Thick,teal,Dashing[{}]],
      Line[Transpose[{Range[0,64],d}]],navy,PointSize[.013],Point[{h,d[[h+1]]}]},
      Axes->True,AxesOrigin->{0,0},PlotRange->{{-1,65},{-3,71}},ImageSize->704,AspectRatio->.27,
      AxesLabel->{"Tick","Width difference"}],
    table[{"Tick","Width of x","Width of y","Difference"},
      {{h,w[[1]],w[[2]],Style[d[[h+1]],Bold,If[d[[h+1]]>63,rust,teal]]}}],
    line[Row[{"At tick 64 the difference is ",Style[Last[d],Bold,rust]," bits. A4 requires x ≤ B + M y with B and M both below 2^63, so the difference can never exceed 63 bits."}]],
    hint["This excludes every A4 certificate in the current format. The calculation uses exact integers. The exclusion has a written proof and is separate from Lean’s verification of the controls."]},Spacings->.75]];
tabs={"Comparison","Exclusion","Paired orbits","Original finder","Evidence","Fixed rule"};
view[$Failed] := Column[{Style["Could not verify the A4 experiment archive.",Bold,rust],hint[folder]}];
view[d_] := DynamicModule[{data=d,tab="Comparison",j=1,c=13820,i=1,t=6,k=85,h=64,example=13820},
  Column[{Row[{Style["Offline    ·    A4 held fixed",Bold,teal],Spacer[18],Style["Four programs    ·    No API spend",muted]}],
    SetterBar[Dynamic[tab],tabs],
    Dynamic[Switch[tab,"Comparison",overview[data],
      "Exclusion",Column[{Row[{PopupMenu[Dynamic[example],Take[codes,2]],Spacer[20],"Tick   ",
        Slider[Dynamic[h],{0,64,1},ContinuousAction->False],Spacer[10],h,Spacer[20],Button["Show last tick",h=64]}],
        obstruction[example,h]}],
      "Paired orbits",Column[{Row[{PopupMenu[Dynamic[example],Take[codes,2]],Spacer[22],"Low ones   ",SetterBar[Dynamic[t],{2,4,6,8}]}],
        Row[{"Pairs   ",Slider[Dynamic[k],{0,450,1},ContinuousAction->False],Spacer[12],k,Spacer[18],
          Button["Load small example", k=If[example===13820,{5,21,85,341},{6,26,106,426}][[t/2]]]}],
        orbits[example,t,k]}],
      "Original finder",Column[{Row[{PopupMenu[Dynamic[example],Take[codes,2]],Spacer[22],"Setting   ",SetterBar[Dynamic[i],Range[8]]}],
        traces[data,example,i]}],
      "Evidence",Column[{Row[{PopupMenu[Dynamic[j],Thread[Range[4]->names]],Spacer[22],PopupMenu[Dynamic[c],codes]}],
        evidence[data,j,c]}],
      "Fixed rule",Column[{title["Original A4 submission"],hint["Inert Lean text. The notebook cannot change the rule or launch a new search."],
        TabView[{"Check"->codePane[data["ruleText"]["check"],365],"Proof"->codePane[data["ruleText"]["proof"],365]}]}]],
     TrackedSymbols:>{tab,j,c,i,t,k,h,example}]},Spacings->1],UnsavedVariables:>{data}];
A4FinderView[] := view[A4FinderData[]];
End[];
EndPackage[];
