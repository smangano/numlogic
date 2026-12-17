import SmallMachineRankHeads
import Mathlib.Data.Nat.Basic

/-!
# Cutting the reader when both remaining words are unary

Until both heads are inside the prescribed suffixes, at least one suffix
is entirely unread. A single move cannot skip the start of a suffix.
-/

namespace SmallMachineRank.Tail
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t : Fin q} {x y : List Bool} {v : ℕ}

private theorem cross (p : Path D s x y v t) (a b : ℕ)
    (start : a ≤ x.length ∨ b ≤ y.length) :
    ∃ (l r X Y : List Bool) (u : Fin q) (w z : ℕ),
      x = l ++ X ∧ y = r ++ Y ∧ X.length ≤ a ∧ Y.length ≤ b ∧
      (X.length = a ∨ Y.length = b) ∧ Path D s l r w u ∧ Path D u X Y z t := by
  induction p with
  | nil s =>
    refine ⟨[], [], [], [], s, 0, 0, rfl, rfl, by simp, by simp, ?_, .nil s, .nil s⟩
    simp only [List.length_nil] at *
    omega
  | @step s u t i j c x y v mv edge rest ih =>
    by_cases both : (i.toList ++ x).length ≤ a ∧ (j.toList ++ y).length ≤ b
    · refine ⟨[], [], _, _, s, 0, _, rfl, rfl, both.1, both.2, ?_, .nil s,
        .step mv edge rest⟩
      exact start.imp (Nat.le_antisymm both.1) (Nat.le_antisymm both.2)
    have next : a ≤ x.length ∨ b ≤ y.length := by
      have hi : i.toList.length ≤ 1 := by cases i <;> simp
      have hj : j.toList.length ≤ 1 := by cases j <;> simp
      rw [List.length_append, List.length_append] at both
      omega
    obtain ⟨l,r,X,Y,m,w,z,hx,hy,lx,ly,full,left,right⟩ := ih next
    refine ⟨i.toList ++ l, j.toList ++ r, X,Y,m,_,z,?_,?_,lx,ly,full,.step mv edge left,right⟩
    · rw [List.append_assoc, hx]
    · rw [List.append_assoc, hy]

private theorem unary {P l X : List Bool} {a : ℕ}
    (eq : P ++ List.replicate a true = l ++ X) (le : X.length ≤ a) :
    X = List.replicate X.length true := by
  have len := congrArg List.length eq
  simp only [List.length_append, List.length_replicate] at len
  have drop := congrArg (List.drop l.length) eq
  rw [List.drop_append_length, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.drop_replicate] at drop
  rw [show a - (l.length - P.length) = X.length by omega] at drop
  exact drop.symm

/-- The cut consumes an arbitrary part of one terminal run, never both. -/
theorem cut {P : List Bool} {a b : ℕ}
    (p : Path D s (P ++ List.replicate a true) (P ++ List.replicate b true) v t) :
    ∃ (l r : List Bool) (u : Fin q) (i j w z : ℕ),
      P ++ List.replicate a true = l ++ List.replicate i true ∧
      P ++ List.replicate b true = r ++ List.replicate j true ∧
      (i = a ∨ j = b) ∧ Path D s l r w u ∧
      Path D u (List.replicate i true) (List.replicate j true) z t := by
  obtain ⟨l,r,X,Y,m,w,z,hx,hy,lx,ly,full,left,right⟩ :=
    cross p a b (Or.inl (by simp))
  refine ⟨l,r,m,X.length,Y.length,w,z,?_,?_,full,left,?_⟩
  · rw [← unary hx lx, hx]
  · rw [← unary hy ly, hy]
  · rw [← unary hx lx, ← unary hy ly]
    exact right

end SmallMachineRank.Tail
