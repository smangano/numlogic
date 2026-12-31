-- Generated from the public report. Width, explicit count covers and singleton direct failures.
import D222dWindow
open D222d SmallMachineSlow
namespace D222dTable40554
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem widthExit :
    (∀ j : Fin 8, run 40554 1073741824 j.val < 2^32) ∧
    2^32 ≤ run 40554 1073741824 32 := by decide +kernel

theorem noWindow0 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[0, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [0, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow5 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 0, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 0, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow7 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 1, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 1, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow76 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 0, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 0, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow77 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 0, 1], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 0, 1] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow78 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 0, 2], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 0, 2] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow79 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 1, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 1, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow80 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 1, 1], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 1, 1] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow81 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 1, 2], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 1, 2] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow82 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 2, 0], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 2, 0] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow83 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 2, 1], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 2, 1] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow84 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40554 m ⟨[1, 0, 2, 0, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40554 8 [1, 0, 2, 0, 2, 2] [
    (30, 13, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

end D222dTable40554
