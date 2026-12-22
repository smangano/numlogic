(* The planning panels replay public examples only. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
failed = 0;
check[ok_, name_] := If[TrueQ[ok], Print["PASS  ",name], failed++; Print["FAIL  ",name]];
book = Get[FileNameJoin[{here,"OrbitEvolutionLab.nb"}]];
inputs = Cases[book, Cell[BoxData[s_String],"Input",___] :> s, Infinity];
panels = Check[ToExpression[StringReplace[#, "NotebookDirectory[]" -> ToString[here,InputForm]]] & /@ inputs,$Failed];
check[Head[book] === Notebook && Length[inputs] == 4 &&
  Count[panels,_DynamicModule] == 3 && Count[book,_DynamicModuleBox,Infinity] == 3,
  "Saved notebook and all three interactive inputs"];
check[FreeQ[book,_RunProcess | _URLRead | _StartProcess | _SystemOpen],
  "No process or external link actions"];

(* Exercise the saved button actions without mouse input. *)
actions = Cases[book, DynamicModuleBox[vars_, contents_, ___] :>
  Module[vars, Cases[contents,
    ButtonBox[_, ButtonFunction :> action_, ___] :> action, Infinity]], Infinity];
check[First[actions] === {3,4}, "Previous and Next from tick four"];

(* Recompute the traces directly from the six base-six digits. *)
tick[code_,x_] := Module[{q=0, i, d, out=0},
  Do[d = Mod[Quotient[code, 6^(2 q + BitGet[x,i])], 6];
    q = Quotient[d,2]; out += Mod[d,2] 2^i, {i,0,IntegerLength[x,2]+1}];
  Quotient[out,2]];
metric[321|25902,n_] := Max[Prepend[Length /@ Select[Split[IntegerDigits[n,2]],First[#] == 0 &],0]];
metric[17262,n_] := FromDigits[1-IntegerDigits[n,2],2];
metric[17169,n_] := Module[{w = FromDigits[#,2] & /@ Partition[IntegerDigits[n,2],4,1]},
  10 + Total[Lookup[<|7->5,9->4,11->6,15->5|>,w,2]] +
    Lookup[<|11->2,15->2,12->-2|>,Last[w],0] + If[First[w] == 15,3,0]];
examples = OrbitEvolutionLab`Private`examples;
Do[
  states = examples[c][[1]];
  check[NestList[tick[c,#] &, First[states], Length[states]-1] === states &&
    (metric[c,#]& /@ states) === examples[c][[2]], Row[{"Trace and reference measurement for ",c}]];
  views = Check[Table[OrbitEvolutionLab`Private`exampleFrame[c,t,r],
    {t,0,Length[states]-1},{r,{False,True}}],$Failed];
  check[ListQ[views] && AllTrue[views, Function[p,
    FreeQ[p[[1]],examples[c][[5]]] && !FreeQ[p[[2]],examples[c][[5]]] &&
    Count[ToBoxes[p[[2]]],_GraphicsBox, Infinity] == Length[states]]],
    Row[{"Hidden and revealed views at every tick for ", c}]],
  {c,Keys[examples]}];
check[NestList[tick[13173,#] &,8,4] === {8,29,62,126,62} &&
  Quotient[{8,29,62,126,62},2] === NestList[tick[17262,#] &,4,4], "One-bit projection example"];
check[metric[17262,8] == 7 && Total[Flatten[Position[Reverse@IntegerDigits[8,2],0]]] == 6,
  "Zero mask differs from position sum"];
descent[c_,x_,k_,p_] := Nest[tick[c,#]&,x,k+p] == Nest[tick[c,#]&,x,k] ||
  metric[c,tick[c,x]] < metric[c,x];
check[descent[321,86,1,2] && !descent[321,86,0,2] &&
  descent[25902,511,1,1] && !descent[25902,511,0,1] &&
  descent[17262,5,0,2] && !descent[17262,5,0,1] &&
  metric[17169,200] < metric[17169,Nest[tick[17169,#]&,200,2]],
  "Altered premises fail on all four witnesses"];
check[OrbitEvolutionLab`Private`stages[[All,1]] === Table["M"<>ToString[i],{i,11,18}] &&
  AllTrue[Range[8], Head[OrbitEvolutionLab`Private`stageFrame[#]] === Column &],
  "All milestone selections"];
rows = Flatten[Table[OrbitEvolutionLab`Private`schedule[i,rep],
  {i,6},{rep,{321,25902}}],1];
families = rows[[All,1;;3]] /. 25902 -> 321;
check[Length[DeleteDuplicates[rows]] == 12 &&
  AllTrue[rows, Sort[#] === {321,17169,17262,25902} && MemberQ[{321,25902},Last[#]] &] &&
  AllTrue[Transpose[families], Sort[Values[Counts[#]]] === {4,4,4} &] &&
  Tally[families] === ({#,2}& /@ Permutations[{321,17169,17262}]),
  "Six paired orders, three balanced families, transfer last"];
check[rows[[1]] === {321,17169,17262,25902} && rows[[-1]] === {17262,17169,25902,321} &&
  And @@ Flatten[Table[With[{view = OrbitEvolutionLab`Private`scheduleFrame[i,rep]},
    Head[view] === Column && !FreeQ[view,IntegerString[rep]] &&
    StringContainsQ[ToString[view,InputForm],"Search seed "<>ToString[10+i]<>"."]],
    {i,6},{rep,{321,25902}}]], "All schedule views and shared seeds"];
check[OrbitEvolutionLab`Private`budget[1,30] === {180,60,240,7200} &&
  OrbitEvolutionLab`Private`budget[2,5] === {360,120,480,2400} &&
  OrbitEvolutionLab`Private`budget[10,120] === {1800,600,2400,288000}, "Proposed and alternate CPU budgets"];

args = Join[$ScriptCommandLine,$CommandLine];
If[MemberQ[args,"--frontend"],
  initialView[p_] := p //. {
    HoldPattern[DynamicModule[locals_, body_, ___]] :> With[locals,body],
    HoldPattern[Dynamic[expr_,TrackedSymbols :> _]] :> expr};
  snapshots = initialView /@ Rest[panels];
  snapshots = Append[snapshots,OrbitEvolutionLab`Private`exampleFrame[17169,2,True]];
  Do[
    pic = UsingFrontEnd[Rasterize[snapshots[[i]], "Image", LightDark -> "Light", ImageResolution -> 96]];
    check[ImageQ[pic] && First[ImageDimensions[pic]] > 500,Row[{"Rendered panel ",i}]];
    If[ImageQ[pic] && MemberQ[args,"--preview"],
      Export[FileNameJoin[{here,"preview-"<>ToString[i]<>".png"}],pic]],
    {i,Length[snapshots]}]];
If[failed > 0, Exit[1]];
Print["PASS  Orbit Evolution Lab planning notebook"];
