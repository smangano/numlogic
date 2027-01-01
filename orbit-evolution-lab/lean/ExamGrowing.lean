import SmallMachineSlow

/-!
Two explicit arithmetic controls for the offline examiner. Read the six
base-six digits from least significant to most significant. Each digit is
twice the next state plus the output bit. A state represents the carry w(q)
for multiplication by m. The scanner discards its first output bit.

* 21566 has digits [2,0,5,3,4,2], multiplier 2 and carries [2,1,0].
  Each tick increments the input, including zero.
* 42390 has digits [0,3,1,4,2,5], multiplier 3 and carries [0,1,2].
  Each tick computes floor(3*x/2). Zero and one are fixed, but seed 2 escapes.

These witnesses refute the exact universal conclusion of the examiner.
They are constructed from the digit equations alone.
-/

namespace ExamGrowing

open SmallMachineSlow

private theorem affine {c m : Nat} (w : State → Nat)
    (hf : Flushes c) (hz : ∀ q, flush c q = w q)
    (step : ∀ q b, out c q b + 2 * w (next c q b) = m * b.val + w q)
    (q : State) (x : Nat) : scan c q x = m * x + w q := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases h : x = 0
    · subst x
      rw [scan_zero, hz, Nat.mul_zero, Nat.zero_add]
    · rw [scan_step hf, ih (x / 2) (by omega), Nat.mul_add, Nat.mul_left_comm 2 m]
      have digit := step q (low x)
      have split : m * (low x).val + m * (2 * (x / 2)) = m * x := by
        rw [← Nat.mul_add]
        exact congrArg (m * ·) (Nat.mod_add_div x 2)
      omega

theorem increment (x : Nat) : tick 21566 x = x + 1 := by
  unfold tick
  rw [affine (c := 21566) (m := 2) (fun q => 2 - q.val)
      (by decide) (by decide) (by decide)]
  change (2 * x + 2) / 2 = x + 1
  omega

theorem tripleHalf (x : Nat) : tick 42390 x = (3 * x) / 2 := by
  unfold tick
  rw [affine (c := 42390) (m := 3) (fun q => q.val)
      (by decide) (by decide) (by decide)]
  rfl

private theorem unbounded {c seed : Nat} (step : ∀ x, seed ≤ x → x < tick c x) :
    ¬ (∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b) := by
  have lower (t : Nat) : seed + t ≤ run c seed t := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      rw [run]
      have := step (run c seed t) (by omega)
      omega
  intro claimed
  obtain ⟨b, hb⟩ := claimed seed
  have := lower (b + 1)
  specialize hb (b + 1)
  omega

theorem unbounded21566 :
    ¬ (∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run 21566 x t ≤ b) := by
  apply unbounded (seed := 0)
  intro x _
  rw [increment]
  omega

theorem unbounded42390 :
    ¬ (∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run 42390 x t ≤ b) := by
  apply unbounded (seed := 2)
  intro x hx
  rw [tripleHalf]
  omega

end ExamGrowing

#print axioms ExamGrowing.unbounded21566
#print axioms ExamGrowing.unbounded42390
