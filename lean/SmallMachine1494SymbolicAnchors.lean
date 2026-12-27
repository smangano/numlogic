import SmallMachine1494SymbolicGaps
import SmallMachine1494SymbolicPalette

/-!
# Cutting a path at its first arrival and removing initial waits

A normalized first arrival is still a qualifying path. In the other
direction every qualifying path contains such a path. Thus the common
factors are identical. A factor forced at a specific position in every
normalized first arrival is in particular a common factor. This argument
does not require a reader to accept any trimmed word.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

variable {H x z d : Nat} {w p : List Tag}

/-- Check a proposed first crossing, including the exact final row. -/
def hits (H z : Nat) : Nat → List Tag → Bool
  | x, [] => x == z && decide (H ≤ z)
  | x, t :: ts => decide (x < H) && low x == parity t &&
      hits H z (g (state (choice t)) x) ts

theorem hits_first (h : hits H z x w = true) : First H x w z := by
  induction w generalizing x with
  | nil => simpa only [hits, First, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h
  | cons t ts ih =>
    simp only [hits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [First]
    exact ⟨h.1.1,h.1.2,ih h.2⟩

theorem First.path (h : First H x w z) : Path x w z ∧ H ≤ z := by
  induction w generalizing x with
  | nil => simpa only [First, Path] using h
  | cons t w ih =>
    rw [First] at h
    obtain ⟨path,big⟩ := ih h.2.2
    rw [Path]
    exact ⟨⟨h.2.1,path⟩,big⟩

theorem Path.first_prefix (h : Path x w z) (high : H ≤ z) :
    ∃ v y, v <+: w ∧ First H x v y := by
  induction w generalizing x with
  | nil =>
    rw [Path] at h
    exact ⟨[], z, ⟨[],rfl⟩, h, high⟩
  | cons t w ih =>
    by_cases already : H ≤ x
    · exact ⟨[], x, ⟨_,rfl⟩, rfl, already⟩
    rw [Path] at h
    obtain ⟨v,y,⟨tail,eq⟩,first⟩ := ih h.2
    exact ⟨t :: v, y, ⟨tail, by rw [List.cons_append,eq]⟩, by
      rw [First]; exact ⟨by omega,h.1,first⟩⟩

/-- The equivalence holds for every positive height and every depth.
No limit on the length of the path or the number of waits is needed. -/
theorem compulsory_first_iff (pos : 0 < H) :
    Compulsory H d p ↔
      ∀ u y, First H 0 (1 :: u) y → LiftDepth d (1 :: u) → p <:+: (1 :: u) := by
  constructor
  · intro must u y first lifts
    exact must _ _ first.path.1 first.path.2 lifts
  · intro all w z path high lifts
    obtain ⟨v,y,pre,first⟩ := path.first_prefix high
    obtain ⟨b,u,eq,rest⟩ := first.strip pos
    have sub : (1 :: u) <:+: w :=
      (show (1 :: u) <:+: v from ⟨List.replicate b 0,[],by rw [List.append_nil,eq]⟩).trans
        pre.isInfix
    have hit : First H 0 (1 :: u) y := by
      rw [First, show g (state (choice 1)) 0 = 1 by decide +kernel]
      exact ⟨pos,rfl,rest⟩
    exact (all u y hit (lifts.segment sub)).trans sub

/-- Even cuts anchored at different positive thresholds share one
five-color cover in the tested range. Only the splice test is shared.
The argument does not require spliced paths to be first arrivals. -/
theorem anchored_five_colorable {n : Nat} (height : Fin n → Nat)
    (pos : ∀ i, 0 < height i) (hi : ∀ i, height i ≤ 4096) (depth : d ≤ 6)
    (u v : Fin n → List Tag)
    (must : ∀ i w y, First (height i) 0 (1 :: w) y → LiftDepth d (1 :: w) →
        (u i ++ v i) <:+: (1 :: w)) :
    ∃ c : Fin n → Fin 5, ∀ i j, c i = c j → LiftDepth d (u i ++ v j) := by
  apply compulsory_five_colorable (Nat.le_refl 4096) depth u v
  intro i w z path high lifts
  exact (compulsory_first_iff (pos i)).mpr (must i) w z path (Nat.le_trans (hi i) high) lifts

end SmallMachine1494Symbolic
