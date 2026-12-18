(* Opens each built notebook in a hidden front end, evaluates it from top to
   bottom as a reader would, and reports the number of message cells.  Nothing
   is saved.  Needs a machine with the Mathematica front end.

       wolframscript -file notebooks/tests/frontend-check.wls *)
here = DirectoryName[ExpandFileName[$InputFileName]];
dir = DirectoryName[here];
names = FileBaseName /@ FileNames["*.md", FileNameJoin[{dir, "src"}]];
bad = 0;
Scan[Function[name, Module[{r},
    r = TimeConstrained[UsingFrontEnd[Module[{nb, expr},
        nb = NotebookOpen[FileNameJoin[{dir, name <> ".nb"}], Visible -> False];
        NotebookEvaluate[nb, InsertResults -> True];
        expr = NotebookGet[nb];
        NotebookClose[nb];
        {Count[expr, Cell[_, "Message" | "MSG", ___], Infinity], Count[expr, Cell[_, "Output", ___], Infinity]}]], 1200, $TimedOut];
    Print[name, ": ", If[ListQ[r], ToString[r[[1]]] <> " message cells, " <> ToString[r[[2]]] <> " output cells", r]];
    If[! ListQ[r] || r[[1]] > 0 || r[[2]] == 0, bad++]]], names];
Exit[If[bad == 0, 0, 1]]
