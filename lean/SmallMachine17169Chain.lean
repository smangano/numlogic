import SmallMachine17169Cascade
import SmallMachine17169Last

/-!
# Eleven consecutive comparisons

Equality of the endpoint scores forces equality at every intervening
even tick. Each equality feeds the next copy of the first reader.
-/

namespace SmallMachine17169
open SmallMachineSlow SmallMachinePump

private theorem later (x n : Nat) :
    score (run 17169 x (4+2*n)) ≤ score (run 17169 x 4) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.le_trans (nonincrease x _ (by omega)) ih

private theorem accepts_of_eq (n x : Nat)
    (eq : score (run 17169 x (2+2*n)) = score (run 17169 x 2)) :
    Cascade.accepts (Cascade.startLine n) (run 17169 x 2) = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show 2+2*(n+1) = 4+2*n by omega] at eq
    have firstEq : score (run 17169 x 4) = score (run 17169 x 2) :=
      Nat.le_antisymm (step_two x) (eq ▸ later x n)
    rw [Cascade.startLine, List.replicate_succ, Cascade.accepts, Bool.and_eq_true]
    refine ⟨first_sound x firstEq, ?_⟩
    apply ih (run 17169 x 2)
    rw [← run_add, ← run_add, show 2 + (2+2*n) = 4+2*n by omega, eq]
    exact firstEq.symm

theorem chain_sound (x : Nat) (eq : score (run 17169 x 24) = score (run 17169 x 2)) :
    Cascade.accepts (Cascade.startLine 11) (run 17169 x 2) = true :=
  accepts_of_eq 11 x eq

/-- Inclusion of the eleven-reader language in the seven-value language. -/
def allLayers : Prop :=
  ∀ y : Nat, Cascade.accepts (Cascade.startLine 11) y = true → lastReader.read 0 y = true

theorem plateau_of_check (h : allLayers) (x : Nat)
    (eq : score (run 17169 x 24) = score (run 17169 x 2)) :
    run 17169 x 2 ∈ [0,15,27,30,54,60,108] :=
  last_sound _ (h _ (chain_sound x eq))

end SmallMachine17169
