-- Generated from the public report. Width, explicit count covers and singleton direct failures.
import D222dWindow
open D222d SmallMachineSlow
namespace D222dTable28935
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem widthExit :
    (∀ j : Fin 8, run 28935 42169973260551276469510633326624 j.val < 2^109) ∧
    2^109 ≤ run 28935 42169973260551276469510633326624 32 := by decide +kernel

end D222dTable28935
