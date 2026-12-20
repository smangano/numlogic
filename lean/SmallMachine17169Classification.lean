import SmallMachine17169Eval
import SmallMachine17169Cycles
import SmallMachine17169Time

/-!
# Table 17169 has exactly two cycles

The same assertion for the scalar recurrence is at the end. The only
compiled decision in these results is isolated in layers_checked.
-/

namespace SmallMachine17169
open SmallMachineSlow

theorem plateau (x : Nat) (eq : score (run 17169 x 24) = score (run 17169 x 2)) :
    run 17169 x 2 ∈ [0,15,27,30,54,60,108] :=
  plateau_of_check layers_checked x eq

/-- Equality at the endpoints already forces all eleven comparisons to
be equal. Each element of the list has a genuine witness in the image. -/
theorem plateau_iff (y : Nat) :
    (∃ x, run 17169 x 2 = y ∧ score (run 17169 x 24) = score y) ↔
      y ∈ [0,15,27,30,54,60,108] := by
  constructor
  · rintro ⟨x,rfl,h⟩
    exact plateau x h
  · intro hy
    obtain ⟨x,hx,he⟩ := last_realized y hy
    exact ⟨x,hx,he 11 (by decide)⟩

theorem reaches (x t : Nat) (ht : 22 * score (run 17169 x 2) + 3 ≤ t) :
    run 17169 x t ∈ [0,15,27,30,54,60] :=
  reaches_of_plateau plateau x t ht

theorem reaches_by_width (x n t : Nat) (hx : x < 2^n) (ht : 132*n + 267 ≤ t) :
    run 17169 x t ∈ [0,15,27,30,54,60] := by
  have := time_score x n hx
  exact reaches x t (by omega)

theorem periodic_iff (x : Nat) :
    (∃ p, 0 < p ∧ run 17169 x p = x) ↔ x ∈ [0,15,27,30,54,60] :=
  periodic_iff_of_plateau plateau x

theorem fixed_iff (x : Nat) : tick 17169 x = x ↔ x = 0 :=
  fixed_iff_of_plateau plateau x

theorem period_five_iff (x : Nat) :
    (run 17169 x 5 = x ∧ ∀ k, 0 < k → k < 5 → run 17169 x k ≠ x) ↔
      x ∈ [15,27,30,54,60] :=
  period_five_iff_of_plateau plateau x

/-- A statement about integers and the four arithmetic equations alone. -/
theorem recurrence_classification {f a : Nat → Nat} (hf : Equations f)
    (ha : ∀ t, a (t+1) = f (a t)) :
    f 0 = 0 ∧ [15,30,27,60,54].map f = [30,27,60,54,15] ∧
    ((∃ p, 0 < p ∧ a p = a 0) ↔ a 0 ∈ [0,15,27,30,54,60]) ∧
    ∀ n t, a 0 < 2^n → 132*n + 267 ≤ t → a t ∈ [0,15,27,30,54,60] := by
  have agrees (t : Nat) : a t = run 17169 (a 0) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [ha, unique hf, ih, run]
  refine ⟨hf.1, by rw [unique hf]; exact cycle_edges.2, ?_, ?_⟩
  · rw [← periodic_iff]
    exact exists_congr fun p => by rw [agrees p]
  · intro n t hx ht
    rw [agrees]
    exact reaches_by_width _ _ _ hx ht

end SmallMachine17169
