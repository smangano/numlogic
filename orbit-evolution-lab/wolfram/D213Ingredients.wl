(* D2.13. Read saved results as data and recompute individual comparisons. *)
BeginPackage["OrbitEvolutionLab`D213Ingredients`"];
D213IngredientsData::usage="D213IngredientsData[] checks the local scanner tables, search records and price readers. Supply a path for another local report.";
D213IngredientsView::usage="D213IngredientsView[] compares the search and transfer runs and follows the scanner and price reader on a chosen integer.";
Begin["`Private`"];
here=DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{here,"D28Clocks.wl"}]];
reportFile=ExpandFileName[FileNameJoin[{here,"..","examples","d2","d213-ingredients.json"}]];
decode=OrbitEvolutionLab`D28Clocks`Private`decode;
bits=OrbitEvolutionLab`D28Clocks`Private`bits;
scan=OrbitEvolutionLab`D28Clocks`Private`scan;
tick=OrbitEvolutionLab`D28Clocks`Private`tick;
seedValue=OrbitEvolutionLab`D28Clocks`Private`seedValue;
short=OrbitEvolutionLab`D28Clocks`Private`short;
table=OrbitEvolutionLab`D28Clocks`Private`table;
title=OrbitEvolutionLab`D28Clocks`Private`title;
line=OrbitEvolutionLab`D28Clocks`Private`line;
mono=OrbitEvolutionLab`D28Clocks`Private`mono;
hint=OrbitEvolutionLab`D28Clocks`Private`hint;
note=OrbitEvolutionLab`D28Clocks`Private`note;
navy=OrbitEvolutionLab`D28Clocks`Private`navy;
teal=OrbitEvolutionLab`D28Clocks`Private`teal;
rust=OrbitEvolutionLab`D28Clocks`Private`rust;
mint=OrbitEvolutionLab`D28Clocks`Private`mint;
apricot=OrbitEvolutionLab`D28Clocks`Private`apricot;

tabs={"Tables","Search","Transfer","Attempts","Read bits"};
methods=<|"base"->"Base","generate"->"Generate","remove"->"Remove","restore"->"Restore",
  "without"->"Without","direct"->"Direct","ordered"->"Ordered","syntax"->"Syntax"|>;
runName[r_] := If[r["method"]==="transfer","From "<>ToString[r["source"]],methods[r["method"]]];
wins[c_] := Association[(runName[#]->#["winner"])& /@ Select[c["runs"],AssociationQ[#["winner"]]&]];
preferred[c_] := With[{ws=wins[c]},If[KeyExistsQ[ws,"Generate"],"Generate",First[Keys[ws],runName[First[c["runs"]]]]]];

(* A reader never sees the two zeros that flush the scanner. Its last row
   settles the fee even when x=0 and no transitions took place. *)
ledger[a_,x_] := Module[{s=0,total=0,steps},
  steps=Table[With[{u=s,j=1+2 s+b},s=a["next"][[j]];total+=a["pay"][[j]];
    {u,b,s,a["pay"][[j]],total}],{b,bits[x]}];
  With[{fee=a["end"][[s+1]]},Append[steps,{s,"End",s,fee,total+fee}]]];
price[a_,x_] := Last[Last[ledger[a,x]]];
comparison[rows_,a_,x_] := With[{xs=NestList[tick[rows,#]&,x,a["gap"]]},
  Table[With[{fee=Last[ledger[a,y]]},{y,Length[bits[y]],Last[fee]-fee[[4]],fee[[4]],Last[fee]}],{y,xs}]];

fieldsQ[d_,ks_] := AssociationQ[d] && Sort[Keys[d]]===Sort[ks];
readerQ[a_] := fieldsQ[a,{"next","end","pay","gap"}] && MemberQ[{1,2},a["gap"]] &&
  With[{n=Length[a["end"]]},
    1<=n<=8 && VectorQ[a["end"],IntegerQ[#] && 0<=#<=8&] &&
    Length[a["next"]]===2 n && VectorQ[a["next"],IntegerQ[#] && 0<=#<n&] &&
    Length[a["pay"]]===2 n && VectorQ[a["pay"],IntegerQ[#] && 1<=#<=8&]];
(* Resolve only the finite grammar. The string names in the report never
   become Wolfram expressions. Keep each primitive's memory in wire order. *)
primitives=<|"lag"->"Send the previous bit, initially 0.",
  "parity"->"Send the parity of the ones seen so far.",
  "seen"->"Send 1 once any 1 has arrived.",
  "invert"->"Flip each bit.",
  "skip"->"Discard the first bit. Later operations wait for the next bit.",
  "scan"->"Use one row of the target scanner and pass on its raw emission."|>;
termName[ops_] := Fold[#2<>"("<>#1<>")"&,"bit",ops];
terms=Association[(termName[#]->#)& /@ Flatten[Table[Tuples[Keys[primitives],n],{n,0,3}],1]];
ordered=Association[Take[Flatten[Table[MapIndexed[("reader("<>ToString[n]<>","<>ToString[First[#2]-1]<>")"->#1)&,
  OrbitEvolutionLab`D28Clocks`Private`shapes[n]],{n,3}]],16]];
advance[rows_,ops_,memory_,b_] := Module[{m=memory,v=b,q},
  Do[q=m[[i]];Switch[ops[[i]],
    "lag",{m[[i]],v}={v,q},
    "parity",m[[i]]=v=BitXor[q,v],
    "seen",m[[i]]=v=BitOr[q,v],
    "invert",v=1-v,
    "skip",If[q===0,m[[i]]=1;Break[]],
    "scan",{m[[i]],v}=rows[[1+2 q+v]]],{i,Length[ops]}];m];
shape[rows_,name_] := Which[KeyExistsQ[ordered,name],ordered[name],!KeyExistsQ[terms,name],$Failed,
  True,Catch[Module[{ops=terms[name],states,links={},i=1,dest},
    states={ConstantArray[0,Length[ops]]};
    While[i<=Length[states],
      Do[dest=advance[rows,ops,states[[i]],b];
        If[!MemberQ[states,dest],If[Length[states]===8,Throw[Null]];AppendTo[states,dest]];
        AppendTo[links,First[FirstPosition[states,dest]]-1],{b,0,1}];i++];
    links]]];

(* Count uses of each edge and record the final state. A longer image
   with no fewer visits to any edge and the same fee forces a price rise. *)
uses[f_,x_] := Module[{q=0,edges},
  edges=Table[With[{i=1+2 q+b},q=f[[i]];i],{b,bits[x]}];
  {q,Lookup[Counts[edges],Range[Length[f]],0]}];
witnessQ[rows_,f_,g_,x_] := IntegerQ[x] && 0<=x<64 &&
  With[{u=uses[f,x],v=uses[f,Nest[tick[rows,#]&,x,g]]},
    First[u]===First[v] && Min[Last[v]-Last[u]]>=0 && Total[Last[v]]>Total[Last[u]]];
digestQ[s_] := StringQ[s] && StringMatchQ[s,RegularExpression["[a-f0-9]{64}"]];
winnerQ[w_,rows_] := fieldsQ[w,{"definition","reader","certificate"}] && digestQ[w["certificate"]] &&
  readerQ[w["reader"]] && shape[rows,w["definition"]]===w["reader"]["next"];
(* D2.7 price comparison. Every prefix reaching a given pair of states
   must have the same charge difference, since appending 1 can end either
   word. Check each canonical ending plus the empty word. *)
samePricesQ[t_,a_,b_] := If[t["equal"]===False,
  fieldsQ[t,{"equal","seed","left","right"}] && With[{x=t["seed"]},
    IntegerQ[x] && 0<=x<2^66 && t["left"]=!=t["right"] &&
    t["left"]===price[a,x] && t["right"]===price[b,x]],
  fieldsQ[t,{"equal","pairs"}] && t["equal"]===True && price[a,0]===price[b,0] &&
    Catch[Module[{todo={pair[0,0]},dif=<|pair[0,0]->0|>,i=1,s,u,v,p,d},
      While[i<=Length[todo],s=todo[[i++]];
        Do[u=1+2 First[s]+bit;v=1+2 Last[s]+bit;
          p=pair[a["next"][[u]],b["next"][[v]]];d=dif[s]+a["pay"][[u]]-b["pay"][[v]];
          If[bit===1 && d+a["end"][[1+First[p]]]=!=b["end"][[1+Last[p]]],Throw[False]];
          If[KeyExistsQ[dif,p],If[dif[p]=!=d,Throw[False]],dif[p]=d;AppendTo[todo,p]],{bit,0,1}]];
      t["pairs"]===Length[todo]]]];
scaled[a_,m_,c_] := Join[a,<|"pay"->m a["pay"],"end"->m a["end"]+c|>];
comparisonQ[t_,a_,b_] := fieldsQ[t,{"equal","affine"}] && samePricesQ[t["equal"],a,b] &&
  With[{m=price[a,256]-price[a,0],n=price[b,256]-price[b,0]},
    samePricesQ[t["affine"],scaled[a,n,m price[b,0]],scaled[b,m,n price[a,0]]]];
attemptQ[t_,rows_,method_] := fieldsQ[t,{"definition","gap","states","outcome","witness"}] &&
  MemberQ[{1,2},t["gap"]] && KeyExistsQ[If[method==="ordered",ordered,terms],t["definition"]] &&
  With[{f=shape[rows,t["definition"]]},ListQ[f] && t["states"]===Length[f]/2 &&
    Switch[t["outcome"],"accepted"|"unsat",t["witness"]===Null,
      "witness",witnessQ[rows,f,t["gap"],t["witness"]],_,False]];
scheduleQ[r_,rows_] := With[{names=Lookup[r["trace"][[1;;-1;;2]],"definition"]},
  With[{fs=shape[rows,#]& /@ names},DuplicateFreeQ[fs] &&
    Switch[r["method"],
      "base"|"remove",names==={"bit"},
      "direct",MemberQ[{{"bit"},{"bit","scan(bit)"}},names],
      "transfer"|"restore",MemberQ[{{"bit"},{"bit",r["ingredient"]}},names],
      "without",!MemberQ[fs,r["instantiated"]],
      "ordered",names===Take[Keys[ordered],Length[names]],
      _,True]]];
runQ[r_,rows_,given_,ref_] := Module[{m=r["method"],w=r["winner"],ts=r["trace"],n=r["attempts"],key,want,compare},
  key=If[m==="transfer",r["source"],"here"];
  compare=m=!="generate" && w=!=Null && AssociationQ[ref];
  If[!fieldsQ[r,Join[{"method","source","attempts","winner","trace"},
       If[compare,{"comparison"},{}],
       If[MemberQ[{"restore","without","transfer"},m],{"ingredient","instantiated"},{}]]] ||
     !If[m==="transfer",IntegerQ[key],KeyExistsQ[methods,m] && r["source"]===Null] ||
     !MatchQ[ts,{__Association}] || n=!=Length[ts] || n>32 ||
     !AllTrue[ts,attemptQ[#,rows,m]&],Return[False]];
  If[KeyExistsQ[r,"ingredient"],
    want=Lookup[given,key,None];
    If[want===None || want==="bit" || r["ingredient"]=!=want ||
      r["instantiated"]=!=shape[rows,want],Return[False]]];
  scheduleQ[r,rows] &&
  And@@Table[ts[[j]]["gap"]===1+Mod[j-1,2] && (OddQ[j] || ts[[j]]["definition"]===ts[[j-1]]["definition"]),{j,n}] &&
    If[w===Null,EvenQ[n] && FreeQ[Lookup[ts,"outcome"],"accepted"],
      winnerQ[w,rows] && Position[Lookup[ts,"outcome"],"accepted"]==={{n}} &&
      w["definition"]===Last[ts]["definition"] && w["reader"]["gap"]===Last[ts]["gap"] &&
      (!compare || comparisonQ[r["comparison"],ref["reader"],w["reader"]])]];
counterGrid=Tuples[{{{1,0},{0,1}},{0,1},{0,1,2},{1,2}}];
counterQ[r_] := With[{a=r["winner"],i=r["attempts"],ks={"mark","floor","delay","period"}},
  If[a===Null,fieldsQ[r,{"attempts","winner"}] && i===Length[counterGrid],
    fieldsQ[r,{"attempts","winner","certificate"}] && digestQ[r["certificate"]] &&
    IntegerQ[i] && 1<=i<=Length[counterGrid] && fieldsQ[a,ks] && Lookup[a,ks]===counterGrid[[i]]]];
caseQ[c_,given_] := fieldsQ[c,{"code","rows","goal","runs","counter"}] && c["goal"]==="cycles" &&
  c["rows"]===decode[c["code"]] && counterQ[c["counter"]] && MatchQ[c["runs"],{__Association}] &&
  With[{ref=wins[c]["Generate"],sources=Append[KeyDrop[given,c["code"]],"here"->given[c["code"]]]},
    AllTrue[c["runs"],runQ[#,c["rows"],sources,ref]&] &&
    Sort[runName /@ c["runs"]]===Sort[Join[{"Generate","Base","Direct","Ordered","Syntax"},
      If[MemberQ[{None,"bit"},sources["here"]],{},{"Remove","Restore","Without"}],
      ("From "<>ToString[#]& /@ Keys[Select[KeyDrop[sources,"here"],!MemberQ[{None,"bit"},#]&]])]]];
generated[c_] := With[{r=SelectFirst[c["runs"],#["method"]==="generate"&,None]},
  If[r===None || r["winner"]===Null,None,r["winner"]["definition"]]];
reportQ[d_] := fieldsQ[d,{"format","cases","budget"}] && d["format"]==="oel.d213.ingredients.v1" && d["budget"]===16 &&
  MatchQ[d["cases"],{__Association}] && With[{codes=Lookup[d["cases"],"code"]},
    Sort[codes]==={315,7998,11502,23649,25902,28350} &&
    With[{given=AssociationThread[codes,generated /@ d["cases"]]},AllTrue[d["cases"],caseQ[#,given]&]]];
D213IngredientsData[path_String:reportFile] := Quiet[Check[
  If[FileType[path]=!=File || FileByteCount[path]>2*2^20,$Failed,
    With[{d=Import[path,"RawJSON"]},If[TrueQ[reportQ[d]],d,$Failed]]],$Failed]];

scannerTable[c_] := table[{"State","Bit","Next","Emit"},
  MapIndexed[Join[IntegerDigits[First[#2]-1,2,2],#1]&,c["rows"]],Center];
readerTable[a_] := table[{"State","0 → state","Pay","1 → state","Pay","End fee"},
  Table[Join[{s},Flatten[Transpose[{a["next"],a["pay"]}][[2 s+1;;2 s+2]]],{a["end"][[1+s]]}],
    {s,0,Length[a["end"]]-1}],Center];
meaning["bit"] := line[hint["The base has one state. Only the current bit affects the charge."]];
meaning[name_] := If[KeyExistsQ[ordered,name],
  line[hint["Ordered numbers the reachable reader tables of each size from zero."]],
  Column[Prepend[Table[Row[{mono[op],hint[primitives[op]]},Spacer[10]],{op,terms[name]}],
    hint["Read from the inside out. The reader state remembers the joint state of these operations."]],Spacings->.35]];
tablesView[c_,sel_,open_] := With[{w=wins[c][sel]},
  Column[{
    title[Row[{"Supplied     •     Scanner ",c["code"]}]],
    line["A tick starts in state 0. Read the input low bit first, then two extra zeros. Drop the first emitted bit and interpret the rest as a new integer, low bit first."],
    scannerTable[c],
    title["What did the search produce?"],
    If[MissingQ[w],note["This run supplied no checked price. Open Attempts to inspect the results."],
      With[{a=w["reader"]},Column[{
        Row[{Style[sel,Bold,teal],hint["Definition"],mono[w["definition"]],hint["Gap"],a["gap"]},Spacer[12]],
        meaning[w["definition"]],
        line["The search assigns a positive price to each bit and a fee to each final state. The reader starts in state 0 and stops at the highest 1. Zero has no bits."],
        Pane[readerTable[a],ImageSize->{745,UpTo[210]},Scrollbars->Automatic],
        Row[{Button["Follow this reader",open[]],hint["Compare the price before and after the indicated number of ticks."]},Spacer[12]]
      },Spacings->.7]]],
    note["The lab supplies a language for building memories, a solver for prices and a test for all inputs. Generate chooses a definition and fits the numbers. Its choice can be compared with other methods in Search."]
  },Spacings->.8]];

(* No entry, an unsuccessful run and a checked reader have different marks. *)
resultCell[c_,name_,open_] := With[{r=SelectFirst[c["runs"],runName[#]===name&,None]},
  If[r===None,hint["—"],Button[Which[
    r["winner"]===Null,Style[Row[{"× ",r["attempts"]}],rust],
    r["method"]==="transfer" && r["winner"]["definition"]==="bit",Style[Row[{"Base ",r["attempts"]}],navy],
    True,Style[Row[{"✓ ",r["attempts"]}],Bold,teal]],open[c["code"],name,"Attempts"],Appearance->"Frameless"]]];
matrix[cs_,names_,open_] := Pane[table[Prepend[names,"Scanner"],
  Table[With[{c=d},Prepend[resultCell[c,#,open]& /@ names,
    Button[Style[c["code"],Bold,navy],open[c["code"],preferred[c],"Tables"],Appearance->"Frameless"]]],{d,cs}],Center],
  ImageSize->{760,UpTo[300]},Scrollbars->Automatic];
key=line[hint["Click a count to inspect the pairs of memory and gap tried. ✓ means Python checked a proof. × means no proof in this run. A dash means no run was recorded. Click a scanner number to see its rows."]];
counterRow[c_] := With[{r=c["counter"]},With[{w=r["winner"]},
  Join[{c["code"],r["attempts"]},If[w===Null,{"Open","—","—","—","—"},
    {"Checked",StringRiffle[ToString /@ (Flatten[Position[w["mark"],1]]-1),", "],w["floor"],w["delay"],w["period"]}]]]];
counterView[cs_] := OpenerView[{"M11   •   Separate check using the longest marked run",
  Column[{
    line["M11 counts consecutive marked bits. Above the floor the run must shorten. At or below the floor, the orbit must return after the stated period starting at the delay."],
    table[{"Scanner","Attempts","Finite check","Marked bits","Floor","Delay","Period"},counterRow /@ cs,Center],
    line[hint["These attempts test marked runs. They are counted separately from prices and have no Lean verdict here."]]
  },Spacings->.65]}];
searchView[cs_,open_] := Column[{
  title["Which ingredients supplied a proof?"],
  matrix[cs,Values[methods],open],key,
  title["What changes between runs?"],
  table[{"Run","Available memory"},
    {{"Base","One state."},
     {"Generate","Prefer definitions with fewer conflicts on inputs 0 through 63."},
     {"Remove","Run the one-state search again with all generated definitions removed."},
     {"Restore","Return only the winning definition alongside the base."},
     {"Without","Search again, excluding that definition and its aliases."},
     {"Direct","Try the base, then the scanner’s own memory."},
     {"Ordered","Try reachable readers in order of size."},
     {"Syntax","Try definitions in order of expression size."}}],
  counterView[cs],
  note["Each search tries at most 16 distinct memories with gaps one and two. Without can find a substitute. A miss leaves open what a larger search might do."]
},Spacings->.75];
transferView[cs_,open_] := Module[{src,donors},
  src=DeleteDuplicates[Cases[Flatten[Lookup[cs,"runs"]],r_Association/;r["method"]==="transfer":>r["source"]]];
  donors=Select[cs,MemberQ[src,#["code"]]&];
  Column[{
    title["Can another scanner use the same definition?"],
    line["Read across a row to keep the target scanner fixed. Each column offers the base and a definition frozen on the source. Only the expression travels. The target supplies its own scanner rows and fits new prices."],
    If[src==={},note["No transfers were recorded."],
      Column[{matrix[cs,Prepend[("From "<>ToString[#]& /@ src),"Base"],open],key,
        title["Where did each definition come from?"],
        table[{"Source","Definition chosen by Generate"},Table[With[{c=u},
          {Button[c["code"],open[c["code"],preferred[c],"Tables"]],
            If[KeyExistsQ[wins[c],"Generate"],mono[wins[c]["Generate"]["definition"]],hint["No generated reader"]]}],{u,donors}]]
      },Spacings->.8]],
    note["Base in a transfer cell means the base alone succeeded before the borrowed definition was tried. A check mark there means the target used the borrowed definition."]
  },Spacings->.8]];

arrow[u_,v_] := Row[{u," → ",v}];
attemptRow[rows_,t_,i_] := With[{x=t["witness"]},
  Join[{i,mono[t["definition"]],t["states"],t["gap"]},
    Switch[t["outcome"],
      "accepted",{Style["Checked",Bold,teal],"—"},
      "unsat",{"No fit","—"},
      "witness",{Style["Price rises",rust],arrow[x,Nest[tick[rows,#]&,x,t["gap"]]]}]]];
priceMatch[t_,try_] := With[{eq=t["equal"],affine=t["affine"]},
  If[eq["equal"],note[Row[{"Same price as Generate on every input. The local check covers ",
      eq["pairs"]," reachable pairs of reader states."}],mint],
    Column[{
      Row[{Button[Row[{"Read x = ",eq["seed"]}],try[eq["seed"]]],hint["Generate charges"],eq["left"],
        hint["This reader charges"],eq["right"]},Spacer[12]],
      line[hint[If[affine["equal"],"The two prices agree up to a positive scale and a constant.",
        "No positive scale and constant make these two price functions agree on every input."]]]
    }]]];
attemptsView[c_,sel_,go_,try_] := With[{r=SelectFirst[c["runs"],runName[#]===sel&]},
  Column[{
    title[Row[{sel,"     •     Scanner ",c["code"],"     •     Attempts  ",r["attempts"]}]],
    If[KeyExistsQ[r,"ingredient"],
      Row[{hint[If[r["method"]==="without","Excluded with its aliases","Available alongside the base"]],
        mono[r["ingredient"]],hint["States on this scanner"],
        If[r["instantiated"]===Null,"Over 8",Length[r["instantiated"]]/2]},Spacer[9]],Nothing],
    If[r["winner"]===Null,note["This run ended without a checked reader."],
      Row[{Button["Follow this reader",go[]],mono[r["winner"]["definition"]],hint["Gap"],r["winner"]["reader"]["gap"]},Spacer[10]]],
    If[KeyExistsQ[r,"comparison"],priceMatch[r["comparison"],try],Nothing],
    Pane[table[{"Try","Definition","States","Gap","Result","Input → image"},
      MapIndexed[attemptRow[c["rows"],#1,First[#2]]&,r["trace"]],Center],
      ImageSize->{750,UpTo[310]},Scrollbars->Automatic],
    line["Price rises gives a local obstruction. The image is longer, uses each reader transition at least as often and ends in the same state. Positive bit prices force the increase."],
    line[hint["No fit records a solver result for charges 1 through 8 and fees 0 through 8. The notebook checks the displayed obstructions locally. Solver and proof replay use the driver."]]
  },Spacings->.82]];
digitTable[rows_,a_,x_] := Module[{xs=scan[rows,x],l=ledger[a,x],n=Length[bits[x]]},
  table[{"Position","Bit","Scanner","Emit","Use","Reader","Charge","Sum"},
    Table[With[{s=xs[[j]]},Join[{
        If[j>n,Row[{"Flush ",j-n}],j-1],s[[2]],arrow[s[[1]],s[[3]]],s[[4]],If[j===1,Style["Drop",rust],"Keep"]},
      Which[j<=n,With[{r=l[[j]]},{arrow[r[[1]],r[[3]]],r[[4]],r[[5]]}],
        j===n+1,With[{f=Last[l]},{Style[Row[{"End in ",First[f]}],teal,Bold],f[[4]],Style[Last[f],teal,Bold]}],
        True,{"—","—","—"}]]],{j,n+2}],Center]];
readView[c_,sel_,x_,k_,go_] := Module[{w=wins[c][sel],a,vals,delta,y},
  If[MissingQ[w],Return[note["This run has no checked reader. Choose another run or inspect Attempts."]]];
  If[x===$Failed,Return[note["Enter a decimal integer from 0 through 2^256 − 1 and press Return.",apricot]]];
  a=w["reader"];vals=comparison[c["rows"],a,x];
  delta=vals[[-1,-1]]-vals[[1,-1]];y=vals[[1+k,1]];
  Column[{
    title[Row[{"Compare tick 0 with tick ",a["gap"],"     •     ",mono[w["definition"]]}]],
    table[{"Tick","Value","Bits","Bit charges","End fee","Price",""},
      MapIndexed[Function[{v,i},With[{j=First[i]-1},Join[{j,short[First[v]]},Rest[v],
        {If[j===k,Style["Reading",Bold,teal],Button["Read",go[j]]]}]]],vals],Center],
    note[Row[{"Price     ",arrow[vals[[1,-1]],vals[[-1,-1]]],"        Change     ",delta,"        ",
      If[delta>0,Style["Price rose. Check this record.",Bold,rust],"The price did not rise on this input."]}],If[delta>0,apricot,mint]],
    If[sel=!="Generate" && KeyExistsQ[wins[c],"Generate"],
      With[{ref=wins[c]["Generate"]["reader"]},
        Row[{hint["Generate on the same two values"],arrow[price[ref,x],price[ref,vals[[-1,1]]]],
          hint["Open Attempts for the all-input comparison."]},Spacer[10]]],Nothing],
    title[Row[{"Tick ",k,"     •     ",short[y]," goes to ",short[tick[c["rows"],y]]}]],
    line["Both start in state 0. The scanner flushes with two zeros. The reader pays only its end fee at the first flush. The scanner’s first emission is always discarded."],
    Pane[digitTable[c["rows"],a,y],ImageSize->{745,UpTo[245]},Scrollbars->Automatic],
    OpenerView[{"Reader transitions and fees",readerTable[a]}],
    line[hint["This comparison checks one input. The recorded Python check concerns all lengths. Lean replay is separate."]]
  },Spacings->.78]];

panel[$Failed,path_] := Column[{Style["Could not verify the ingredients report.",Bold,rust],
  line["Restore examples/d2/d213-ingredients.json and keep D28Clocks.wl and D24Evolution.wl beside the viewer."],mono[path]}];
panel[d_,path_] := With[{ds=AssociationThread[Lookup[d["cases"],"code"],d["cases"]],first=First[d["cases"]]},
  DynamicModule[{tab="Tables",code=first["code"],sel=preferred[first],seed="1",k=0},
    Column[{
      SetterBar[Dynamic[tab],tabs],
      Dynamic[If[MemberQ[{"Search","Transfer"},tab],"",
        Column[{
          Row[{hint["Scanner"],PopupMenu[Dynamic[code,(code=#;sel=preferred[ds[code]];k=0)&],Keys[ds]],
            hint["Run"],PopupMenu[Dynamic[sel,(sel=#;k=0)&],runName /@ ds[code]["runs"]]},Spacer[12]],
          If[tab==="Read bits" && KeyExistsQ[wins[ds[code]],sel],
            Row[{hint["Input x"],InputField[Dynamic[seed,(seed=#;k=0)&],String,FieldSize->15,ContinuousAction->False],
              SetterBar[Dynamic[seed,(seed=#;k=0)&],{"0","1","4","19","68"}],hint["Press Return after typing."]},Spacer[10]],Nothing]
        },Spacings->.65]],TrackedSymbols:>{tab,code,sel}],
      Dynamic[Module[{open,c=ds[code]},
        open=(code=#1;sel=#2;k=0;tab=#3)&;
        Switch[tab,"Tables",tablesView[c,sel,(tab="Read bits";k=0)&],
          "Search",searchView[Values[ds],open],"Transfer",transferView[Values[ds],open],
          "Attempts",attemptsView[c,sel,(tab="Read bits";k=0)&,(seed=ToString[#];tab="Read bits";k=0)&],
          "Read bits",readView[c,sel,seedValue[seed],k,(k=#)&]]
      ],TrackedSymbols:>{tab,code,sel,seed,k}],
      Tooltip[hint["Offline    •    Python checks recorded in the report    •    Lean replay runs separately."],path]
    },Spacings->.82]]];
D213IngredientsView[path_String:reportFile] := panel[D213IngredientsData[path],path];
End[];
EndPackage[];
