import SmallMachineRankLower

/-!
# A bounded wait for a strict decrease

Each comparison can choose its own delay between one and r ticks, provided
the first r inputs are all above 1. Transitivity lets us chain comparisons
until the first time they reach or cross the requested time t. A large
width at t keeps every input involved above 1, including the overshoot.
-/

namespace SmallMachineRank
open SmallMachineRegular

/-- The proof may ignore the whole interval up to B and any segment
that visits it before r ticks. -/
def DelayedAbove (F : Nat → Nat) (R : Rel) (r B : Nat) : Prop :=
  ∀ x, (∀ i : Nat, i < r → B < Nat.repeat F i x) →
    ∃ d : Nat, 0 < d ∧ d ≤ r ∧ R x (Nat.repeat F d x)

def Delayed (F : Nat → Nat) (R : Rel) (r : Nat) := DelayedAbove F R r 1

variable {F : Nat → Nat} {R : Rel} {r : Nat}

theorem delayed_one (h : Drops F R) : Delayed F R 1 := by
  intro x safe
  exact ⟨1,by decide,Nat.le_refl _,h x (safe 0 (by decide))⟩

theorem repeat_add (F : Nat → Nat) (x a b : Nat) :
    Nat.repeat F (a+b) x = Nat.repeat F b (Nat.repeat F a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, Nat.repeat, ih]; rfl

theorem width_ceiling (unit : UnitChange F) (x t : Nat) :
    width (Nat.repeat F t x) ≤ width x + t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.repeat]
    have := (unit (Nat.repeat F t x)).1
    omega

theorem width_floor (unit : UnitChange F) (x t : Nat) :
    width x ≤ width (Nat.repeat F t x) + t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.repeat]
    have := (unit (Nat.repeat F t x)).2
    omega

theorem segment_above {B : Nat} (unit : UnitChange F) (tr : Trans R) (drop : DelayedAbove F R r B)
    {x t : Nat} (ht : 0 < t) (big : t + r + width B < width (Nat.repeat F t x)) :
    ∃ k : Nat, k < r ∧ R x (Nat.repeat F (t+k) x) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    have safe (i : Nat) (hi : i ≤ t+r) : B < Nat.repeat F i x := by
      have wide : width B < width (Nat.repeat F i x) := by
        by_cases le : i ≤ t
        · have := width_ceiling unit (Nat.repeat F i x) (t-i)
          rw [← repeat_add, Nat.add_sub_of_le le] at this
          omega
        · have := width_floor unit (Nat.repeat F t x) (i-t)
          rw [← repeat_add, Nat.add_sub_of_le (by omega : t ≤ i)] at this
          omega
      exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt wide (width_mono le))
    obtain ⟨d,hd,bound,first⟩ := drop x (fun i hi => safe i (by omega))
    by_cases reached : t ≤ d
    · exact ⟨d-t,by omega,by rwa [Nat.add_sub_of_le reached]⟩
    have le : d ≤ t := by omega
    have rest : t-d + r + width B < width (Nat.repeat F (t-d) (Nat.repeat F d x)) := by
      rw [← repeat_add, Nat.add_sub_of_le le]
      omega
    obtain ⟨k,hk,tail⟩ := ih (t-d) (by omega) (by omega) rest
    rw [← repeat_add, ← Nat.add_assoc, Nat.add_sub_of_le le] at tail
    have start : B < x := safe 0 (by omega)
    have middle := safe d (by omega)
    have last := safe (t+k) (by omega)
    exact ⟨k,hk,tr _ _ _ (by omega) (by omega) (by omega) first tail⟩

theorem delayed_segment (unit : UnitChange F) (tr : Trans R) (drop : Delayed F R r)
    {x t : Nat} (ht : 0 < t) (big : t + r + 1 < width (Nat.repeat F t x)) :
    ∃ k : Nat, k < r ∧ R x (Nat.repeat F (t+k) x) := by
  apply segment_above (B:=1) unit tr drop ht
  rwa [(width_one (by decide : 0 < 1)).mpr rfl]

end SmallMachineRank
