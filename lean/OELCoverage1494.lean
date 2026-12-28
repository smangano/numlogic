import OELCoverage1494Data
import SmallMachineRegular

/-!
# What the submitted graph says about 1494

Independently identify the reader's guard, target label and charges.
No reference transition graph is used, even to interpret the certificate.
-/

namespace OELCoverage.Submission1494
open SmallMachineSlow
open SmallMachineRegular (width)

/-- In ordinary binary notation, x begins with the bits of a positive a. -/
def Starts (x a : Nat) : Prop := ∃ k : Nat, x / 2^k = a

private theorem starts_step (x a : Nat) : Starts x a ↔ x = a ∨ Starts (x / 2) a := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · left; simpa using hk
    · right
      exact ⟨k, by rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ']⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨k + 1, by rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]⟩

private theorem starts_le {x a : Nat} (h : Starts x a) : a ≤ x := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.div_le_self _ _

/-- Check one band of words of the pattern's length from *every* state.
Any lower bits only change the incoming state. Check shorter words from
the root to exclude false matches. -/
private theorem identify (m a : Nat) (ha : m ≤ a) (hb : a < 2*m) (s : Fin 12)
    (short : ∀ r : Fin m, last reader reader.root r.val ≠ s)
    (band : ∀ u, ∀ r : Fin m, last reader u (m + r.val) = s ↔ m + r.val = a)
    (x : Nat) : last reader reader.root x = s ↔ Starts x a := by
  by_cases hx : x < m
  · exact iff_of_false (short ⟨x,hx⟩) (fun h => by have := starts_le h; omega)
  have long (u : Fin 12) (y : Nat) (hy : m ≤ y) :
      last reader u y = s ↔ Starts y a := by
    induction y using Nat.strongRecOn generalizing u with
    | ind y ih =>
      rw [starts_step]
      by_cases h : y < 2*m
      · have hh := band u ⟨y-m, by omega⟩
        dsimp only at hh
        rw [show m + (y-m) = y by omega] at hh
        rw [hh, or_iff_left (fun h' => by have := starts_le h'; omega)]
      · rw [last, if_neg (by omega), or_iff_right (by omega)]
        exact ih _ (by omega) _ (by omega)
  exact long _ _ (by omega)

theorem source (x : Nat) : guard (last reader reader.root x) = true ↔ Starts x 116 := by
  simp only [guard, decide_eq_true_eq]
  exact identify 64 116 (by decide) (by decide) 11 (by decide +kernel) (by decide +kernel) x

theorem target (x : Nat) : reader.label (last reader reader.root x) = 2 ↔ Starts x 11 := by
  have label : ∀ u, reader.label u = 2 ↔ u = 8 := by decide +kernel
  rw [label]
  exact identify 8 11 (by decide) (by decide) 8 (by decide +kernel) (by decide +kernel) x

theorem charge (u : Fin 12) (x : Nat) : height reader u x = (width x : Int) := by
  induction x using Nat.strongRecOn generalizing u with
  | ind x ih =>
    rw [height, width]
    split
    · rfl
    · rw [ih _ (by omega)]
      change 1 + (width (x / 2) : Int) = _
      omega

/-- High-first 1110100 forces high-first 1011 and a drop of at least
two bits. The number and contents of all the lower bits are arbitrary. -/
theorem top_drop (x : Nat) (h : Starts x 116) :
    Starts (tick 1494 x) 11 ∧ width (tick 1494 x) + 2 ≤ width x := by
  have hx := covers x ((source x).mpr h)
  unfold Fits edges at hx
  rw [charge, charge] at hx
  split at hx
  · next he => exact ⟨(target _).mp he.2, by simp at hx; omega⟩
  · simp at hx

def tighter : Graph := fun i j => if i = 1 ∧ j = 2 then some (-3) else none

/-- These are real counterexamples, independent of any certificate. -/
theorem witness : tick 1494 116 = 22 ∧
    ¬ Holds 1494 reader guard (fun _ _ => none) 116 ∧
    ¬ Holds 1494 reader guard tighter 116 := by decide +kernel

theorem missing_impossible (rs : List (Row 12)) (w : Nat) :
    ¬ Checked 1494 reader guard (fun _ _ => none) rs w :=
  fun h => witness.2.1 (h.sound 116)

theorem too_strict_impossible (rs : List (Row 12)) (w : Nat) :
    ¬ Checked 1494 reader guard tighter rs w :=
  fun h => witness.2.2 (h.sound 116)

theorem empty_impossible (rs : List (Row 12)) (w : Nat) :
    ¬ Checked 1494 reader (fun _ => false) edges rs w := by
  intro h
  exact Bool.false_ne_true h.nonempty

/-- A valid graph cannot rescue an incomplete induction table. -/
theorem truncated : ¬ Checked 1494 reader guard edges rows.tail 116 := by decide +kernel

end OELCoverage.Submission1494
