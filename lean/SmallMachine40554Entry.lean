import SmallMachine40554

/-!
# Reaching the return map on table 40554

Once the word has at most two zeros with odd spacing, follow the first
zero toward the low end. A double-zero word reaches a single-zero word.
The single-zero argument stops as soon as both run parities are right.
Empty final runs are allowed throughout.
-/

namespace SmallMachine40554
open SmallMachineSlow SmallMachine13820
open SmallMachinePump (run_add)
open SmallMachineRegular (width)

private def Reaches (x : Nat) : Prop :=
  ∃ t, run 40554 x t = 0 ∨
    ∃ a c, a%2 = 0 ∧ c%2 = 1 ∧ run 40554 x t = W a c

private theorem before {x y : Nat} (step : tick 40554 x = y) (hy : Reaches y) :
    Reaches x := by
  obtain ⟨t,h⟩ := hy
  refine ⟨1+t, ?_⟩
  rw [run_add, show run 40554 x 1 = y from step]
  exact h

private theorem normal {a c : Nat} (ha : a%2 = 0) (hc : c%2 = 1) :
    Reaches (W a c) :=
  ⟨0, .inr ⟨a,c,ha,hc,rfl⟩⟩

private theorem bare (n : Nat) : Reaches (M n) := by
  induction n with
  | zero => exact ⟨0, .inl rfl⟩
  | succ a ih =>
    by_cases h : (a+1)%2 = 0
    · exact before (m_even h) ih
    exact before (m_odd (by omega)) (normal (by omega) rfl)

/-- Stop before a double-zero word can be created. In particular W(1,c)
for odd c passes through W(0,c+1) and two bare words first. -/
private theorem single (a c : Nat) : Reaches (W a c) := by
  induction a generalizing c with
  | zero =>
    by_cases hc : c%2 = 0
    · exact before (w_end_even hc) (bare c)
    exact normal rfl (by omega)
  | succ a ih =>
    by_cases ha : (a+1)%2 = 0
    · by_cases hc : c%2 = 0
      · exact before (w_even_even ha hc) (ih c)
      exact normal ha (by omega)
    exact before (w_odd (by omega) c) (ih (c+1))

/-- Each step retaining two zeros preserves odd spacing and shortens
the low run, even if the middle run grows. -/
private theorem double (a b c : Nat) (hb : b%2 = 1) : Reaches (D a b c) := by
  induction a generalizing b c with
  | zero => exact before (d_end hb c) (single b (c+1))
  | succ a ih =>
    by_cases ha : (a+1)%2 = 0
    · exact before (d_even ha hb c) (ih b (c+1) hb)
    by_cases hc : c%2 = 0
    · exact before (d_odd_even (by omega) b hc) (single a (b+1+c))
    exact before (d_odd_odd (by omega) b (by omega)) (ih (b+1+c) 1 (by omega))

theorem normalize (x : Nat) : ∃ t, run 40554 x t = 0 ∨
    ∃ a c, a%2 = 0 ∧ c%2 = 1 ∧ run 40554 x t = W a c := by
  have reach {y : Nat} (hy : Sparse y) : Reaches y := by
    cases hy with
    | bare n => exact bare n
    | single a c => exact single a c
    | double a b c hb => exact double a b c hb
  obtain ⟨t,h⟩ := reach (enter x)
  exact ⟨width x + t, by rw [run_add]; exact h⟩

end SmallMachine40554
