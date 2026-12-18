(* Runs CollatzBinaryTests.wlt and prints one line per test.  Exit code 1 on any failure. *)
here = DirectoryName[ExpandFileName[$InputFileName]];
Get[FileNameJoin[{DirectoryName[here], "CollatzBinary.wl"}]];
held = ReadList[FileNameJoin[{here, "CollatzBinaryTests.wlt"}], Hold[Expression]];
failed = 0; count = 0;
Scan[Function[h, Module[{r, t0 = AbsoluteTime[]},
    r = ReleaseHold[h];
    If[MatchQ[Head[r], TestObject | TestResultObject],
     count++;
     If[r["Outcome"] === "Success",
      Print["PASS    ", r["TestID"], "   ", Round[AbsoluteTime[] - t0, 0.01], " s"],
      failed++;
      Print["FAILED  ", r["TestID"], "   outcome ", r["Outcome"]];
      Print["   expected: ", Short[r["ExpectedOutput"], 4]];
      Print["   actual:   ", Short[r["ActualOutput"], 4]];
      Print["   messages: ", r["ActualMessages"]]]]]], held];
Print[count - failed, " of ", count, " tests passed."];
Exit[If[failed == 0 && count > 0, 0, 1]]
