-- Generated from the public report. Width, explicit count covers and singleton direct failures.
import D222dWindow
open D222d SmallMachineSlow
namespace D222dTable5022
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem widthExit :
    (∀ j : Fin 8, run 5022 22639832003407777420950313907788060329232 j.val < 2^138) ∧
    2^138 ≤ run 5022 22639832003407777420950313907788060329232 32 := by decide +kernel

theorem noWindow0 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 0], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 0] [
    (310, 8, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow1 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 1, 0, 0], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 1, 0, 0] [
    (484, 8, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow20 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 1, 0, 2, 2, 1], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 1, 0, 2, 2, 1] [
    (486, 8, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow32 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 1, 2, 0, 0, 1], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 1, 2, 0, 0, 1] [
    (15580, 10, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow35 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 1, 2, 0, 1, 1], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 1, 2, 0, 1, 1] [
    (15580, 10, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow38 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 5022 m ⟨[0, 1, 2, 0, 2, 1], pay, fees⟩ :=
  impossible (show Witness 5022 8 [0, 1, 2, 0, 2, 1] [
    (15580, 10, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

end D222dTable5022
