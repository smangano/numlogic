import D214Base

/-! Independent countermodels for dropping one assumption at a time.
The strictly growing sequence n ↦ n has no repeated value. These controls
are checked separately and are unavailable to the generator. -/
namespace D214.Controls

def Accepts (p : Nat → Nat) (fee : Nat) : Prop :=
  ∀ x, 0 < x → p x = fee + p (x/2)

def Stable (p : Nat → Nat) (g : Nat) : Prop := ∀ i, p (i+g) ≤ p i

theorem distinct : ¬ Hit (fun i => i) := by
  rintro ⟨i,j,h,e⟩
  exact Nat.ne_of_lt h e

theorem freeBits : ∃ (p : Nat → Nat) (g : Nat),
    Accepts p 0 ∧ 0 < g ∧ Stable p g ∧ ¬ Hit (fun i => i) :=
  ⟨fun _ => 0, 1, fun _ _ => rfl, by decide, fun _ => Nat.le_refl _, distinct⟩

def length (x : Nat) : Nat :=
  if x = 0 then 0 else 1 + length (x/2)
termination_by x
decreasing_by omega

theorem step : Accepts length 1 := by
  intro x hx
  rw [length, if_neg (Nat.ne_of_gt hx)]

theorem zeroStride : ∃ (p : Nat → Nat) (fee : Nat),
    Accepts p fee ∧ 0 < fee ∧ Stable p 0 ∧ ¬ Hit (fun i => i) :=
  ⟨length, 1, step, by decide, fun _ => Nat.le_refl _, distinct⟩

theorem noComparison : ∃ (p : Nat → Nat) (fee g : Nat),
    Accepts p fee ∧ 0 < fee ∧ 0 < g ∧ ¬ Stable p g ∧ ¬ Hit (fun i => i) := by
  refine ⟨length, 1, 1, step, by decide, by decide, ?_, distinct⟩
  intro h
  have h0 := h 0
  change length 1 ≤ length 0 at h0
  have h1 := step 1 (by decide)
  change length 1 = 1 + length 0 at h1
  omega

end D214.Controls
