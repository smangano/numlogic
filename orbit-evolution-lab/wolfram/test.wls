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
metric[17262,n_] := Total[Flatten[Position[Reverse@IntegerDigits[n,2],0]]];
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
check[OrbitEvolutionLab`Private`stages[[All,1]] === Table["M"<>ToString[i],{i,11,18}] &&
  AllTrue[Range[8], Head[OrbitEvolutionLab`Private`stageFrame[#]] === Column &],
  "All milestone selections"];
check[OrbitEvolutionLab`Private`budget[3,30] === {240,7200} &&
  OrbitEvolutionLab`Private`budget[1,5] === {80,400} &&
  OrbitEvolutionLab`Private`budget[10,120] === {800,96000}, "Proposed and alternate CPU budgets"];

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
