import SmallMachine1494SymbolicCoreWord
import SmallMachine1494SymbolicWideTable
import SmallMachine1494SymbolicIndividual

/-!
# Fifteen cuts rule out ten colors on the 69-label suffix

All indices count labels to the left of the cut, starting at zero.
Seven mutually adjacent cuts see all eight others. The latter contain
a triangle, so a ten-coloring would force all eight onto the three
colors of the triangle. Four further cuts are then forced, leaving
no choice for cut 52. Only the stated splice conflicts are checked.
-/

namespace SmallMachine1494Symbolic.Twelve
open SmallMachine1494Lift

private def failed (i j : Fin 70) : Bool :=
  (core.drop j.val).foldl step14 ((core.take i.val).foldl step14 0) == 18

private def edge (i j : Fin 70) : Bool := failed i j || failed j i

-- First the seven hubs, then a triangle among the remaining cuts.
private def base (i : Nat) : Fin 70 :=
  [21,24,28,36,48,49,51,22,37,50].getD i 0

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem ten : ∀ i j : Fin 10, i < j → edge (base i.val) (base j.val) = true := by
  decide +kernel

private theorem forced (c : Fin 70 → Fin 10)
    (apart : ∀ i j, edge i j = true → c i ≠ c j)
    (x : Fin 70) (sees : ∀ i : Fin 7, edge x (base i.val) = true) :
    c x = c 22 ∨ c x = c 37 ∨ c x = c 50 := by
  let f (i : Nat) := if i < 10 then c (base i) else c x
  obtain ⟨i,j,lt,bound,eq⟩ := Recognizer.collision 10 (fun i => (f i).val)
    (fun i => (f i).isLt)
  have hi : i < 10 := by omega
  have same : f i = f j := Fin.ext eq
  unfold f at same
  rw [if_pos hi] at same
  by_cases hj : j < 10
  · rw [if_pos hj] at same
    exact (apart _ _ (ten ⟨i,hi⟩ ⟨j,hj⟩ lt) same).elim
  rw [if_neg hj] at same
  by_cases hub : i < 7
  · exact (apart _ _ (sees ⟨i,hub⟩) same.symm).elim
  rcases (show i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl | rfl | rfl
  · exact Or.inl same.symm
  · exact Or.inr (Or.inl same.symm)
  · exact Or.inr (Or.inr same.symm)

theorem core_not_ten (filter : ∀ {w : List Tag}, LiftDepth 14 w → w.foldl step14 0 ≠ 18) :
    ¬ WordColorable core 14 10 := by
  intro paint
  obtain ⟨c,good⟩ := paint 70 (fun i => core.take i.val) (fun i => core.drop i.val)
    (fun i => by rw [List.take_append_drop]; exact List.infix_refl _)
  have directed (i j : Fin 70) (same : c i = c j) : failed i j ≠ true := by
    intro bad
    apply filter (good i j same)
    rw [List.foldl_append]
    exact eq_of_beq bad
  have apart (i j : Fin 70) (h : edge i j = true) : c i ≠ c j := by
    intro same
    rw [edge, Bool.or_eq_true] at h
    exact h.elim (directed i j same) (directed j i same.symm)
  -- Name the available colors by the vertices 22, 37 and 50.
  have h43 : c 43 = c 22 := by
    rcases forced c apart 43 (by decide +kernel) with h | h | h
    · exact h
    · exact (apart 43 37 (by decide +kernel) h).elim
    · exact (apart 43 50 (by decide +kernel) h).elim
  have h39 : c 39 = c 37 := by
    rcases forced c apart 39 (by decide +kernel) with h | h | h
    · exact (apart 39 22 (by decide +kernel) h).elim
    · exact h
    · exact (apart 39 50 (by decide +kernel) h).elim
  have h59 : c 59 = c 22 := by
    rcases forced c apart 59 (by decide +kernel) with h | h | h
    · exact h
    · exact (apart 59 39 (by decide +kernel) (h.trans h39.symm)).elim
    · exact (apart 59 50 (by decide +kernel) h).elim
  have h0 : c 0 = c 50 := by
    rcases forced c apart 0 (by decide +kernel) with h | h | h
    · exact (apart 0 43 (by decide +kernel) (h.trans h43.symm)).elim
    · exact (apart 0 39 (by decide +kernel) (h.trans h39.symm)).elim
    · exact h
  rcases forced c apart 52 (by decide +kernel) with h | h | h
  · exact apart 52 59 (by decide +kernel) (h.trans h59.symm)
  · exact apart 52 37 (by decide +kernel) h
  · exact apart 52 0 (by decide +kernel) (h.trans h0.symm)

end SmallMachine1494Symbolic.Twelve
