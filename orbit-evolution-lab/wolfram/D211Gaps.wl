(* D2.11. Select a positive common ending for any two runs of low zeros.
   The checked CSV supplies one base pair for each task and gap. *)
BeginPackage["OrbitEvolutionLab`D211Gaps`"];
D211GapsData::usage="D211GapsData[] validates the archived 400 gap rows on scanner 14031.";
D211GapsView::usage="D211GapsView[] opens the route and clock comparisons, inverse construction and first-zero paths.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D28Clocks.wl"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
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
mint=OrbitEvolutionLab`D24Evolution`Private`mint;
sky=OrbitEvolutionLab`D24Evolution`Private`sky;
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d211-gaps.csv"}]];
published="23ece7b21071c092db304c030e86b464594e65d0343868e38e98ae9a13077beb";
tasks=<|"route"->"Route","clock"->"Clock"|>;
names=<|"route"->"Last value before zero","clock"->"Phase modulo three"|>;
colors=<|"route"->teal,"clock"->violet|>;
tabs={"Compare","Lift","Paths","Evidence"};
witness[row_,"route"] := row[[2;;6]];
witness[row_,"clock"] := row[[7;;11]];
label["route",e_,_] := e;
label["clock",_,t_] := Mod[-t,3];
valid[task_,{h_,a_,s_,b_,t_}] := 0<h<128 && OddQ[h] && MemberQ[{1,2},a] && MemberQ[{1,2},b] &&
  Min[s,t]>0 && label[task,a,s]=!=label[task,b,t];
dataQ[rows_] := Dimensions[rows]==={400,11} && MatrixQ[rows,IntegerQ] &&
  rows[[All,1]]===Range[400] && AllTrue[rows,Function[r,AllTrue[Keys[tasks],valid[#,witness[r,#]]&]]];
D211GapsData[path_String:reportFile] := Quiet[Check[Module[{s,rows},
  If[FileType[path]=!=File || FileByteCount[path]>2^17,Return[$Failed]];
  s=StringReplace[ReadString[path],"\r\n"->"\n"];
  If[Hash[s,"SHA256","HexString"]=!=published,Return[$Failed]];
  rows=Map[FromDigits, StringSplit[#,","]& /@ Rest[StringSplit[s,"\n"]],{2}];
  If[dataQ[rows],rows,$Failed]],$Failed]];

(* Scan eight bits at a time, least significant first. Machine integers
   stay inside the byte loop. FromDigits reconstructs an exact integer.
   A final zero byte flushes the scan. Only F drops the first emission. *)
byte[rows_,q0_,x_] := Module[{q=q0,y=0,place=1,r},
  Do[r=rows[[1+2 q+b]];q=First[r];y+=place Last[r];place*=2,{b,Reverse[IntegerDigits[x,2,8]]}];
  {q,y}];
makeTable[rows_] := Table[byte[rows,q,x],{q,0,2},{x,0,255}];
inverseRows=Flatten[Table[With[{r=decode[1494][[1+2 q;;2+2 q]]},
  Table[With[{b=First[FirstPosition[r[[All,2]],bit]]},{r[[b,1]],b-1}],{bit,0,1}]],{q,0,2}],1];
forward=makeTable[decode[14031]];
backward=makeTable[inverseRows];
readBytes=Compile[{{digits,_Integer,1},{lookup,_Integer,3}},
  Module[{result=digits,q=1,x=0,i=0},
    For[i=Length[digits],i>0,i--,
      x=digits[[i]]+1;result[[i]]=lookup[[q,x,2]];q=lookup[[q,x,1]]+1];
    result]];
scan[x_,lookup_] := FromDigits[readBytes[Prepend[IntegerDigits[x,256],0],lookup],256];
tick[x_] := BitShiftRight[scan[x,forward],1];
inverse[x_] := scan[x,backward];

(* Replay exactly up to the advertised first hit plus the common delay.
   Reject a misplaced hit, a wrong entrance or an incorrect landing. *)
hitQ[path_,m_,base_,exit_] := path[[m+1]]===base && Last[path]===0 &&
  path[[-2]]===exit && FreeQ[Most[path],0];
build[row_,k_,task_] := Module[{d=First[row],h,a,s,b,t,m,chain,ending,xs,bases,paths},
  {h,a,s,b,t}=witness[row,task];m=k+Mod[k,2];
  chain=NestList[inverse,h,m];ending=BitShiftLeft[Last[chain],m-k];
  xs=ending 2^{k,k+d};bases=h 2^{0,d};
  paths=MapThread[NestList[tick,#1,#2]&,{xs,m+{s,t}}];
  If[!And@@MapThread[hitQ[#1,m,#2,#3]&,{paths,bases,{a,b}}],Return[$Failed]];
  <|"k"->k,"gap"->d,"task"->task,"h"->h,"m"->m,"chain"->chain,"ending"->ending,
    "starts"->xs,"bases"->bases,"paths"->paths,"times"->m+{s,t},"route"->{a,b},"clock"->Mod[-m-{s,t},3]|>];

(* Retain one calculation when the reader switches tabs or moves the
   timeline cursor. Avoid accumulating thousands of full trajectories. *)
lastKey=None;lastResult=None;
selected[row_,k_,task_] := If[lastKey==={row,k,task},lastResult,
  With[{result=build[row,k,task]},lastKey={row,k,task};lastResult=result]];

(* The entry fields are decimal strings. Keep the same two lengths when
   switching input conventions, including when they exceed the 401 set. *)
readNumber[s_String] := If[StringMatchQ[s,RegularExpression["[0-9]{1,3}"]],FromDigits[s],$Failed];
choice[pair_,left_,right_] := Module[{k=readNumber[left],j=readNumber[right],d},
  If[!IntegerQ[k] || !IntegerQ[j],Return[$Failed]];
  d=If[pair,j-k,j];
  If[0<=k<=400 && 1<=d<=400 && (!pair || j<=400),{k,d},$Failed]];
switch[pair_,left_,right_] := With[{k=readNumber[left],j=readNumber[right]},
  If[IntegerQ[k] && IntegerQ[j] && (!pair || j>k),ToString[If[pair,j-k,j+k]],right]];
short[x_] := With[{s=IntegerString[x]},If[StringLength[s]<=14,mono[s],
  Tooltip[mono[StringTake[s,6]<>"…"<>StringTake[s,-5]],s]]];
decimal[x_] := With[{s=IntegerString[x]},mono[StringRiffle[StringPartition[s,UpTo[88]],"\n"]]];
lowBits[x_] := With[{s=StringReverse[IntegerString[x,2]]},
  If[StringLength[s]<=19,s,Tooltip[StringTake[s,9]<>"…"<>StringTake[s,-8],s]]];
zeros[0]="ε";
zeros[n_] := If[n<=9,StringRepeat["0",n],Row[{"0 × ",n}]];
word[n_,x_] := Row[{Style[zeros[n],navy]," │ ",Style[lowBits[x],Bold,teal]},BaseStyle->{FontFamily->"Menlo",FontSize->12}];
value[a_,task_,i_] := With[{v=a[task][[i]]},If[task===a["task"],Style[v,Bold,colors[task]],v]];
comparison[a_,go_] := With[{task=a["task"],k=a["k"],d=a["gap"],m=a["m"],ending=a["ending"]},
  Column[{
    title[Row[{tasks[task],"   •   ",names[task]}]],
    line["A reader sees the lowest bits first. After two different runs of zeros, give it the same remaining bits H. If those prefixes left it in the same state, both inputs would have to give the same answer."],
    Row[{hint["Gap"],d,hint["Base h"],a["h"],hint["Common ending H"],short[ending],hint["Width of H"],IntegerLength[ending,2]},Spacer[10]],
    table[{"Zeros","Prefix │ ending","Input","Ticks to 0","Via","Phase"},
      Table[With[{n=k+(i-1) d},{n,word[n,ending],short[a["starts"][[i]]],a["times"][[i]],
        value[a,"route",i],value[a,"clock",i]}],{i,2}],Center],
    note[Row[{If[task==="route","The last positive values are ","The forced starting phases are "],
      value[a,task,1]," and ",value[a,task,2],". The reader must have different states after ",
      k," and ",k+d," zeros."}],mint],
    line[If[task==="route","Stop at the first zero. The entrance is the last positive value on the path. A later step from zero would send both paths to 1.",
      "A Positive clock advances by one modulo three on steps from positive inputs. Choose phase 0 at zero. A first hit after t ticks forces phase −t modulo three at the start."]],
    Row[{Button["Construct H",go["Lift",m]],Button[Row[{"Compare at tick ",m}],go["Paths",m]],
      Button["Inspect witnesses",go["Evidence",0]]},Spacer[10]],
    title["Why each reader needs at least 401 states"],
    line["Any two lengths from 0 through 400 have a gap from 1 through 400. For each gap the archive supplies a route witness and a clock witness. The lift moves each distinction to the required position. All 401 prefixes must therefore leave different states for either task."],
    line[hint["The two tasks may use different endings. This finite lower bound leaves open whether a finite reader exists."]]
  },Spacings->.8]];

liftPanel[a_,u_,go_] := With[{k=a["k"],d=a["gap"],m=a["m"],chain=a["chain"]},
  Column[{
    title["How the same ending reaches both prefixes"],
    line["Let A be the unshifted scanner of 1494. Round the shorter length k up to an even m. Starting at h, undo the scan m times. If k is odd, double the result to give the ending H one extra low zero."],
    Row[{hint["k"],k,hint["m"],m,hint["h"],a["h"],hint["Inverse step"],u,hint["of"],m},Spacer[10]],
    decimal[chain[[u+1]]],
    title["Shared ending H"],decimal[a["ending"]],
    line[hint[If[OddQ[k],"The extra low zero in H makes both starts equal to the starts for the next even position.",
      "The last inverse step gives H directly. With no inverse steps H equals h."]]],
    Column[Table[Column[{hint[Row[{n," zeros   •   ",IntegerLength[a["ending"],2]+n," bits in the input"}]],
        decimal[BitShiftLeft[a["ending"],n]]},Spacings->.2],{n,{k,k+d}}],Spacings->.55],
    table[{"Zeros","Base input","After m ticks","Ticks left to 0","Via"},
      Table[{k+(i-1) d,short[a["bases"][[i]]],short[a["paths"][[i,m+1]]],a["times"][[i]]-m,a["route"][[i]]},{i,2}],Center],
    line["For even m, applying m ticks to 2ᵐ x gives Aᵐ(x). Neither path hits zero during that delay. Both reach the two base inputs together, so the entrances and the difference in arrival times survive."],
    Button[Row[{"See both paths at tick ",m}],go["Paths",m]]
  },Spacings->.62]];

width[0]=0;
width[x_] := IntegerLength[x,2];
widthChart[paths_,landing_,cursor_] := Module[{ys=Map[width,paths,{2}],n,top,pts},
  n=Max[Length /@ ys]-1;top=Max[ys];
  pts[y_] := Transpose[{Range[0,Length[y]-1],y}];
  Graphics[{
    {sky,Rectangle[{0,0},{landing,top}]},
    {GrayLevel[.89],Table[Line[{{0,z},{n,z}}],{z,0,top,Ceiling[top/4]}]},
    {violet,AbsoluteThickness[1.9],Line[pts[Last[ys]]]},
    {teal,AbsoluteThickness[2],Line[pts[First[ys]]]},
    {rust,Dashed,Line[{{cursor,0},{cursor,top}}]},
    Table[If[cursor<Length[ys[[i]]],{{teal,violet}[[i]],AbsolutePointSize[8],Point[{cursor,ys[[i,cursor+1]]}]},Nothing],{i,2}]},
    Frame->True,FrameLabel->{"Tick","Width in bits"},FrameStyle->navy,
    PlotRange->{{0,n},{0,top}},PlotRangePadding->Scaled[.035],Background->White,ImageSize->715,AspectRatio->.23]];
atTick[a_,i_,u_] := With[{p=a["paths"][[i]],t=a["times"][[i]],n=a["k"]+(i-1) a["gap"]},
  Column[{Style[Row[{n," zeros     •     ",Which[u>t,"Stopped at tick "<>ToString[t],u===t,"First zero",
      True,Row[{t-u," ticks left     •     phase ",Mod[u-t,3],"     •     ",width[p[[u+1]]]," bits"}]]}],
      Bold,{teal,violet}[[i]]],If[u>t,Nothing,decimal[p[[u+1]]]]},Spacings->.35]];
pathsPanel[a_,u_,jump_] := With[{m=a["m"],ts=a["times"]},
  Column[{
    Row[{title[Row[{"Tick ",u}]],Button["Start",jump[0]],Button["Base pair",jump[m]],
      Button["Shorter hits",jump[First[ts]]],Button["Longer hits",jump[Last[ts]]]},Spacer[10]],
    Row[{Style["Shorter prefix",Bold,teal],Style["Longer prefix",Bold,violet],
      hint[Row[{"Shaded delay ends at tick ",m}]]},Spacer[23]],
    widthChart[a["paths"],m,u],
    atTick[a,1,u],atTick[a,2,u],
    line[hint["The dashed line marks the selected tick. Each path ends on its first zero. Step back one tick from a hit to see its entrance. The phases count back from 0 modulo three."]]
  },Spacings->.8]];

(* Each row gives two base witnesses. Moving along this list preserves k. *)
evidence[rows_,d_,k_,task_,pick_] := Module[{lo=16 Quotient[d-1,16]+1},
  Column[{
    title["One base witness per gap for each task"],
    line["The base inputs are h and 2ᵈ h. The columns below give the two entrances and first hitting times before adding the common delay. Phase uses −t modulo three. Click either h to lift that witness to the current shorter prefix."],
    Row[{hint["Gaps"],lo,"–",lo+15,hint["of"],400,hint["Shorter prefix"],k,
      Button["Previous 16",pick[Max[1,lo-16],task,"Evidence"],Enabled->(lo>1)],
      Button["Next 16",pick[Min[400,lo+16],task,"Evidence"],Enabled->(lo<385)]},Spacer[9]],
    table[{"Gap","Route h","Via","Ticks","Clock h","Via","Ticks","Phases"},
      Table[With[{n=v,r=witness[rows[[v]],"route"],c=witness[rows[[v]],"clock"]},
        {If[n===d,Style[n,Bold,rust],n],Button[Style[First[r],Bold,teal],pick[n,"route","Compare"],Appearance->"Frameless"],
         Row[r[[{2,4}]]," / "],Row[r[[{3,5}]]," / "],
         Button[Style[First[c],Bold,violet],pick[n,"clock","Compare"],Appearance->"Frameless"],
         Row[c[[{2,4}]]," / "],Row[c[[{3,5}]]," / "],Row[Mod[-c[[{3,5}]],3]," / "]}],{v,lo,lo+15}],Center],
    line[hint["The h values are witnesses. They need not be the only endings that distinguish these prefixes."]]
  },Spacings->.72]];

missing[file_] := Column[{Style["Could not verify the 400 published rows.",Bold,rust],
  line["Restore examples/d2/d211-gaps.csv and keep D28Clocks.wl and D24Evolution.wl next to this viewer."],mono[file]}];
panel[rows_,file_] := DynamicModule[{tab="Compare",task="route",pair=True,left="6",right="12",cursor=-1},
  Column[{
    Row[{SetterBar[Dynamic[tab,(tab=#;cursor=-1)&],tabs],SetterBar[Dynamic[task,(task=#;cursor=-1)&],Normal[tasks]]},Spacer[24]],
    Row[{SetterBar[Dynamic[pair,(If[pair=!=#,right=switch[pair,left,right];pair=#;cursor=-1])&],
          {True->"Lengths",False->"Gap"}],
      hint["Shorter k"],InputField[Dynamic[left,(left=#;cursor=-1)&],String,FieldSize->5,ContinuousAction->False],
      Dynamic[hint[If[pair,"Longer j","Gap d"]]],
      InputField[Dynamic[right,(right=#;cursor=-1)&],String,FieldSize->5,ContinuousAction->False],
      hint["Press Return to apply."]},Spacer[9]],
    Row[Join[{hint["Examples"]},
      Table[With[{x=First[p],y=Last[p]},Button[Row[{x," and ",y}],
        pair=True;left=ToString[x];right=ToString[y];cursor=-1;tab="Compare"]],{p,{{0,1},{5,11},{6,12},{0,400},{399,400}}}],
      {Button["Gap 400 at 400",pair=False;left="400";right="400";cursor=-1;tab="Compare"]}],Spacer[6]],
    Dynamic[Module[{p=choice[pair,left,right],k,d,a,go,pick,t,top},
      If[p===$Failed,Return[note[If[pair,
        "Enter two lengths with 0 ≤ k < j ≤ 400. Switch to Gap to try longer combined lengths.",
        "Enter a shorter length k from 0 to 400 and a gap d from 1 to 400."]]]];
      {k,d}=p;
      pick=(pair=False;right=ToString[#1];task=#2;cursor=-1;tab=#3)&;
      If[tab==="Evidence",Return[evidence[rows,d,k,task,pick]]];
      a=selected[rows[[d]],k,task];
      If[a===$Failed,Return[Style["The local paths did not reproduce the archived hits.",Bold,rust]]];
      go=(tab=#1;cursor=#2)&;
      If[tab==="Compare",Return[comparison[a,go]]];
      top=If[tab==="Lift",a["m"],Max[a["times"]]];
      t=If[cursor<0,a["m"],Min[cursor,top]];
      Column[{
        If[top===0,hint["No inverse steps needed."],With[{u=t,n=top},Row[{
          hint[If[tab==="Lift","Inverse step","Tick"]],Button["‹",cursor=Max[0,u-1]],
          Slider[Dynamic[If[cursor<0,u,cursor],(cursor=#)&],{0,n,1},ImageSize->295,ContinuousAction->False],
          Button["›",cursor=Min[n,u+1]],u,hint["of"],n,Button["First",cursor=0],Button["Last",cursor=n]
        },Spacer[8]]]],
        If[tab==="Lift",liftPanel[a,t,go],pathsPanel[a,t,(cursor=#)&]]
      },Spacings->.9]
    ],TrackedSymbols:>{tab,task,pair,left,right,cursor},SynchronousUpdating->False],
    Tooltip[hint["Offline    •    400 archived gaps    •    The selected starts run locally to their first zeros."],file]
  },Spacings->.84]];
D211GapsView[path_String:reportFile] := With[{data=D211GapsData[path]},If[data===$Failed,missing[path],panel[data,path]]];
End[];
EndPackage[];
