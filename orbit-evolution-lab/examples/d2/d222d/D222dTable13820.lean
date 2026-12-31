-- Generated from the public report. Width, explicit count covers and singleton direct failures.
import D222dWindow
open D222d SmallMachineSlow
namespace D222dTable13820
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem widthExit :
    (∀ j : Fin 8, run 13820 536870912 j.val < 2^31) ∧
    2^31 ≤ run 13820 536870912 32 := by decide +kernel

theorem noWindow0 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[0, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [0, 0] [
    (4, 15, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow5 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 0, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 0, 0] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow7 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 1, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 1, 0] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow76 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 0, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 0, 0] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow77 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 0, 1], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 0, 1] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow78 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 0, 2], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 0, 2] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow79 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 1, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 1, 0] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow80 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 1, 1], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 1, 1] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow81 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 1, 2], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 1, 2] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow82 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 2, 0], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 2, 0] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow83 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 2, 1], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 2, 1] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noWindow84 {m : Nat} (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) (hm : m ≤ 8) :
    ¬ Window 13820 m ⟨[1, 0, 2, 0, 2, 2], pay, fees⟩ :=
  impossible (show Witness 13820 8 [1, 0, 2, 0, 2, 2] [
    (11, 14, [[(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)], [(0, 1)]])]
    from by decide +kernel) hp hm

theorem noDirectEight106 (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) :
    ¬ Direct 13820 8 ⟨[1, 1, 0, 2, 1, 0], pay, fees⟩ := by
  intro h
  have link : Link [1, 1, 0, 2, 1, 0] 3 [(run 13820 3 8, 1)] := by decide +kernel
  have lt := Link.strict (r := ⟨[1, 1, 0, 2, 1, 0], pay, fees⟩) link hp
  simp only [mass, total, Nat.one_mul, Nat.add_zero] at lt
  exact Nat.not_lt_of_ge (h.2 3) lt

theorem noDirectEight115 (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) :
    ¬ Direct 13820 8 ⟨[1, 1, 1, 2, 1, 0], pay, fees⟩ := by
  intro h
  have link : Link [1, 1, 1, 2, 1, 0] 3 [(run 13820 3 8, 1)] := by decide +kernel
  have lt := Link.strict (r := ⟨[1, 1, 1, 2, 1, 0], pay, fees⟩) link hp
  simp only [mass, total, Nat.one_mul, Nat.add_zero] at lt
  exact Nat.not_lt_of_ge (h.2 3) lt

theorem noDirectEight142 (pay fees : List Nat)
    (hp : ∀ k ∈ pay, 0 < k) :
    ¬ Direct 13820 8 ⟨[1, 1, 2, 2, 1, 0], pay, fees⟩ := by
  intro h
  have link : Link [1, 1, 2, 2, 1, 0] 3 [(run 13820 3 8, 1)] := by decide +kernel
  have lt := Link.strict (r := ⟨[1, 1, 2, 2, 1, 0], pay, fees⟩) link hp
  simp only [mass, total, Nat.one_mul, Nat.add_zero] at lt
  exact Nat.not_lt_of_ge (h.2 3) lt

end D222dTable13820
