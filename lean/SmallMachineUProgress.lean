import SmallMachineUAlarm
import SmallMachineUCounter

/-!
# Exact state cost of recognizing strict width progress on U

A fixed-start monitor has to be sound on every seed x>1. Liveness is
required only on a chosen set S of such seeds. No obligation to alarm
immediately, and no promise that a seed outside S will ever alarm.
-/
namespace SmallMachineU
open SmallMachineRegular

/-- The maximum permitted increase in width *before* the first strict drop. -/
def LimitedRise (S : Nat → Prop) (n : Nat) : Prop :=
  ∀ x, 1 < x → S x → ∀ t, ¬ Fell x t → width (orbit x t) ≤ width x + n

def Recognizes (S : Nat → Prop) (q : Nat) : Prop :=
  ∃ D : Monitor q, ∃ s, (∀ x, 1 < x → D.safe s x) ∧
    ∀ x, 1 < x → S x → D.live s x

def capped (n : Nat) : Monitor (n+3) where
  step := capStep n
  ring state := state = capRing n

theorem recognition_cost {S : Nat → Prop} {q : Nat} (cert : Recognizes S q)
    {x : Nat} (hx : 1 < x) (picked : S x) {t : Nat} (h : ¬ Fell x t) :
    width (orbit x t) + 3 ≤ width x + q := by
  obtain ⟨D,s,sound,live⟩ := cert
  exact D.excess_cost sound hx (live x hx picked)
    (fun i le => Nat.le_of_not_gt (fun lt => h ⟨i,le,lt⟩))

/-- The capped one-counter algorithm is optimal among *all* finite
deterministic monitors, even with arbitrarily late answers. -/
theorem budget_iff (S : Nat → Prop) (n : Nat) :
    Recognizes S (n+3) ↔ LimitedRise S n := by
  constructor
  · intro cert x hx picked t before
    have := recognition_cost cert hx picked before
    omega
  intro bound
  refine ⟨capped n,capStart n,?_,?_⟩
  · intro x hx t alarm
    exact cap_sound n (by omega : 0 < x) t alarm
  · intro x hx picked
    exact cap_complete_excess n hx (bound x hx picked)

theorem finite_iff (S : Nat → Prop) :
    (∃ q, Recognizes S q) ↔ ∃ n, LimitedRise S n := by
  constructor
  · rintro ⟨q,cert⟩
    refine ⟨q,?_⟩
    intro x hx picked t before
    have := recognition_cost cert hx picked before
    omega
  rintro ⟨n,le⟩
  exact ⟨_,(budget_iff S n).mpr le⟩

/-- The lower bound already holds for the single seed 2^n−1.
The upper bound handles all positive seeds through n bits. -/
theorem exact_width_cost (n : Nat) (hn : 2 ≤ n) :
    Recognizes (fun x => width x ≤ n) (n+3) ∧
    ∀ q, Recognizes (fun x => width x ≤ n) q → n+3 ≤ q := by
  constructor
  · refine ⟨capped n,capStart n,?_,?_⟩
    · intro x hx t alarm
      exact cap_sound n (by omega : 0 < x) t alarm
    · intro x hx selected
      exact cap_complete n hx selected
  rintro q ⟨D,s,sound,live⟩
  have := Nat.pow_le_pow_right (n := 2) (by decide) hn
  exact D.mersenne_cost sound n hn
    (live _ (by omega) (Nat.le_of_eq (mersenne_width_input n)))

/-- The very same information stream suffices with one unbounded
unit-update counter. No seed-dependent initialization is needed. -/
theorem separation :
    (∀ q, ∀ D : Monitor q, ∀ start : Nat → Fin q, ∃ x, 1 < x ∧
      ¬ (D.safe (start x) x ∧ D.live (start x) x)) ∧
    (∀ x, 1 < x →
      (∀ t, (trace x t).foldl counterStep (some 0) = none ↔ Fell x t) ∧
      ∃ t, (trace x t).foldl counterStep (some 0) = none) := by
  constructor
  · intro q D start
    obtain ⟨x,hx,_,bad⟩ := D.defeat_advice
    exact ⟨x,hx,bad (start x)⟩
  exact fun x hx => ⟨counter_iff (by omega : 0 < x),counter_complete hx⟩

end SmallMachineU
