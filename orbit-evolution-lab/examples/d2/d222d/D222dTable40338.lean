-- Generated from the public report. Width, explicit count covers and singleton direct failures.
import D222dWindow
open D222d SmallMachineSlow
namespace D222dTable40338
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem widthExit :
    (∀ j : Fin 8, run 40338 1073741824 j.val < 2^32) ∧
    2^32 ≤ run 40338 1073741824 32 := by decide +kernel

theorem noWindow0 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[0, 0], pay, fees⟩ :=
  impossible (show Witness 40338 8 [0, 0] [
    (43, 9, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow4 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[0, 1, 1, 1], pay, fees⟩ :=
  impossible (show Witness 40338 8 [0, 1, 1, 1] [
    (8060249, 27, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow8 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 0, 1, 1], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 0, 1, 1] [
    (865, 18, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow12 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 1, 1, 1], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 1, 1, 1] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (600, 22, [[(1, 1)], [(1, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(1, 1)], [(2, 1)]]),
    (865, 18, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]]),
    (32295, 16, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow147 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 1, 2, 2, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 1, 2, 2, 2, 2] [
    (865, 18, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]]),
    (665, 15, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow174 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 0, 2, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 0, 2, 2, 2] [
    (865, 18, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]]),
    (665, 15, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow187 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 1, 1, 0], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 1, 1, 0] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (665, 15, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]]),
    (865, 18, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow188 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 1, 1, 1], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 1, 1, 1] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (665, 15, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]]),
    (865, 18, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow189 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 1, 1, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 1, 1, 2] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (665, 15, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]]),
    (865, 18, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow191 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 1, 2, 1], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 1, 2, 1] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (600, 22, [[(1, 1)], [(1, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)]]),
    (32295, 16, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow192 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 1, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 1, 2, 2] [
    (40, 9, [[(1, 1)], [(1, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)]]),
    (600, 22, [[(1, 1)], [(1, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(1, 1)], [(2, 1)]]),
    (865, 18, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]]),
    (32295, 16, [[(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)], [(2, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow201 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 1, 2, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 1, 2, 2, 2] [
    (865, 18, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]]),
    (665, 15, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow228 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 40338 m ⟨[1, 2, 2, 2, 2, 2], pay, fees⟩ :=
  impossible (show Witness 40338 8 [1, 2, 2, 2, 2, 2] [
    (865, 18, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]]),
    (665, 15, [[(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)], [(0, 1)], [(1, 1)]])]
    from by decide +kernel) hp hm

end D222dTable40338
