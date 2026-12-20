(* Builds the consolidated notebooks from their sources in notebooks/src/*.md.

   Run from the repository root with
       wolframscript -file notebooks/build-notebooks.wls
   or name the sources to build:
       wolframscript -file notebooks/build-notebooks.wls CollatzTrajectories

   No front end is needed.  Each example is evaluated and its result is
   saved as the output cell, so a successful build is
   also a check that each notebook runs from top to bottom.  The build fails if
   any input produces a message.

   Source format.  A line starting with #, ##, ### or #### is a Title, Section,
   Subsection or Subsubsection.  A line starting with "- " is an Item and one
   starting with "1. " is an ItemNumbered.  Any other paragraph is a Text cell.
   A fenced block ```wl ... ``` is one Input cell.  A block opened with
   ```wl setup is written as an initialization cell and is not evaluated here;
   it is where the notebook loads the package.  Without a setup block the
   notebook is self-contained and has its own symbol context.
   ```wl init is an initialization cell evaluated during the build.
   A block opened with
   ```wl noeval is written as an Input cell without being evaluated. *)

here = DirectoryName[ExpandFileName[$InputFileName]];
srcDir = FileNameJoin[{here, "src"}];
Get[FileNameJoin[{here, "CollatzBinary.wl"}]];

names = If[Length[$ScriptCommandLine] > 1, Rest[$ScriptCommandLine],
   FileBaseName /@ FileNames["*.md", srcDir]];

(* ---- parse a source file into {kind, text} pairs ---- *)
parse[file_] := Module[{lines, out = {}, para = {}, code = {}, mode = None, flush},
  lines = StringSplit[Import[file, "Text", CharacterEncoding -> "UTF8"], "\n", All];
  flush[] := (If[para =!= {}, AppendTo[out, {"Text", StringRiffle[para, " "]}]]; para = {});
  Do[
   Which[
    mode =!= None && StringStartsQ[line, "```"],
    AppendTo[out, {mode, StringTrim[StringRiffle[code, "\n"]]}]; code = {}; mode = None,
    mode =!= None, AppendTo[code, line],
    StringStartsQ[line, "```"],
    flush[]; mode = Which[StringContainsQ[line, "setup"], "Setup", StringContainsQ[line, "init"], "Init",
      StringContainsQ[line, "noeval"], "NoEval", True, "Input"],
    StringStartsQ[line, "#### "], flush[]; AppendTo[out, {"Subsubsection", StringDrop[line, 5]}],
    StringStartsQ[line, "### "], flush[]; AppendTo[out, {"Subsection", StringDrop[line, 4]}],
    StringStartsQ[line, "## "], flush[]; AppendTo[out, {"Section", StringDrop[line, 3]}],
    StringStartsQ[line, "# "], flush[]; AppendTo[out, {"Title", StringDrop[line, 2]}],
    StringStartsQ[line, "- "], flush[]; AppendTo[out, {"Item", StringDrop[line, 2]}],
    StringStartsQ[line, "1. "], flush[]; AppendTo[out, {"ItemNumbered", StringDrop[line, 3]}],
    StringTrim[line] === "", flush[],
    True, AppendTo[para, StringTrim[line]]],
   {line, lines}];
  flush[];
  out]

(* ---- evaluate one input cell in the notebook's own context ---- *)
problems = 0;
evaluate[code_String, name_] := Module[{held, results, before = Length[$MessageList], t0 = AbsoluteTime[], boxes},
  results = Block[{$Context = "Notebook`", $ContextPath = notebookPath},
    held = ImportString[code, {"Package", "HeldExpressions"}];
    DeleteCases[ReleaseHold /@ held, Null]];
  If[Length[$MessageList] > before || ! ListQ[held],
   problems++; Print["   MESSAGE in ", name, " while evaluating:\n", code]];
  If[AbsoluteTime[] - t0 > 20, Print["   slow cell (", Round[AbsoluteTime[] - t0], " s): ", StringTake[code, UpTo[70]]]];
  boxes = Block[{$Context = "Notebook`", $ContextPath = notebookPath},
    ToBoxes[#, StandardForm] & /@ results];
  If[Max[ByteCount /@ boxes, 0] > 400000, Print["   large output (", Max[ByteCount /@ boxes], " bytes): ", StringTake[code, UpTo[70]]]];
  Cell[BoxData[#], "Output"] & /@ boxes]

cellsFor[{"Setup", code_}, _] := {Cell[BoxData[code], "Input", InitializationCell -> True]}
cellsFor[{"Init", code_}, name_] := Prepend[evaluate[code, name], Cell[BoxData[code], "Input", InitializationCell -> True]]
cellsFor[{"NoEval", code_}, _] := {Cell[BoxData[code], "Input"]}
cellsFor[{"Input", code_}, name_] := With[{out = evaluate[code, name]},
  If[out === {}, {Cell[BoxData[code], "Input"]},
   {Cell[CellGroupData[Prepend[out, Cell[BoxData[code], "Input"]], Open]]}]]
cellsFor[{style_, text_}, _] := {Cell[text, style]}

serialize[expr_] := Block[{$ContextPath = {"System`"}, $Context = "Notebook`"},
  ToString[expr, InputForm, CharacterEncoding -> "ASCII", PageWidth -> Infinity]];

build[name_] := Module[{src = FileNameJoin[{srcDir, name <> ".md"}], target, blocks, standalone, cells, nb, content, stream, t0 = AbsoluteTime[]},
  target = FileNameJoin[{here, name <> ".nb"}];
  Print["Building ", name];
  Quiet[Remove["Notebook`*"]];
  blocks = parse[src];
  standalone = FreeQ[blocks, {"Setup", _}];
  cells = Block[{notebookPath = If[standalone, {"System`"}, {"CollatzBinary`", "System`"}]},
    Join @@ (cellsFor[#, name] & /@ blocks)];
  nb = If[standalone, Notebook[cells, CellContext -> Notebook, StyleDefinitions -> "Default.nb"],
    Notebook[cells, StyleDefinitions -> "Default.nb"]];
  content = "(* Content-type: application/vnd.wolfram.mathematica *)\n(* Wolfram Notebook File *)\n" <>
    "(* Generated by notebooks/build-notebooks.wls from notebooks/src/" <> name <> ".md *)\n\n" <>
    StringReplace[serialize[nb], ", Cell[" -> ",\nCell["] <> "\n";
  If[Head[ToExpression[content, InputForm]] =!= Notebook, problems++; Print["   notebook does not read back: ", name]];
  stream = OpenWrite[target, CharacterEncoding -> "ASCII"];
  WriteString[stream, content];
  Close[stream];
  Print["   wrote ", FileNameTake[target], "  (", Count[cells, Cell[_, "Input", ___] | Cell[_CellGroupData], Infinity], " inputs, ",
   Round[FileByteCount[target]/1000], " kB, ", Round[AbsoluteTime[] - t0], " s)"]]

Scan[build, names];
If[problems > 0, Print[problems, " problem(s). Build failed."]; Exit[1]];
Print["All notebooks built without messages."];
