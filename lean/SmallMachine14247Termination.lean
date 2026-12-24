import SmallMachine14247Finite
import SmallMachine14247Contraction

/-!
# Entry and exact periods for the original tick of 14247

Each 21-tick window removes at least one bit while the width exceeds 22.
The existing finite theorem handles the last 22 bits in at most 47 ticks.
This linear upper bound leaves the proposed sharp deadline 2n + 3 open.
-/

namespace SmallMachine14247
open SmallMachineSlow SmallMachineBound
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

private theorem width_iff (x n : Nat) : width x ≤ n ↔ x < 2^n := by
  induction n generalizing x with
  | zero =>
    rw [width]
    split <;> simp_all <;> omega
  | succ n ih =>
    by_cases h : x = 0
    · rw [h, width, if_pos rfl]
      exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
    rw [width, if_neg h, Nat.succ_le_succ_iff, ih, Nat.pow_succ]
    omega

/-- The least positive number of ticks returning x to itself. -/
def LeastPeriod (x p : Nat) : Prop :=
  0 < p ∧ run 14247 x p = x ∧ ∀ t, 0 < t → t < p → run 14247 x t ≠ x

private theorem unique_period {x p q : Nat} (hp : LeastPeriod x p)
    (hq : LeastPeriod x q) : p = q := by
  have h1 : ¬ q < p := fun lt => hp.2.2 q hq.1 lt hq.2.1
  have h2 : ¬ p < q := fun lt => hq.2.2 p hp.1 lt hp.2.1
  omega

theorem least_two {x : Nat} (hx : x ∈ [0,1]) : LeastPeriod x 2 := by
  have table : ∀ x ∈ [0,1], run 14247 x 2 = x ∧ run 14247 x 1 ≠ x := by decide +kernel
  refine ⟨by decide, (table x hx).1, fun t ht lt => ?_⟩
  rw [show t = 1 by omega]
  exact (table x hx).2

theorem least_six {x : Nat} (hx : x ∈ [15,29,58,117,30,59]) : LeastPeriod x 6 := by
  have table : ∀ x ∈ [15,29,58,117,30,59], ∀ t : Fin 6,
      0 < t.val → run 14247 x t.val ≠ x := by decide +kernel
  have onCycle : OnCycle x := by
    unfold OnCycle
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  exact ⟨by decide, onCycle.six, fun t ht lt => table x hx ⟨t,lt⟩ ht⟩

private theorem entry_aux (k x : Nat) (hx : width x ≤ 22 + k) :
    OnCycle (run 14247 x (21*k + 47)) := by
  induction k generalizing x with
  | zero => exact onCycle_mono (deadline22 x (by omega)) (by omega)
  | succ k ih =>
    have short := shrink21 x (22 + k.succ) (by omega) ((width_iff _ _).mp hx)
    have le := (width_iff _ _).mpr short
    rw [show 21*k.succ + 47 = 21 + (21*k + 47) by omega, run_add]
    exact ih _ (by omega)

theorem entry_bound (x : Nat) :
    OnCycle (run 14247 x (21*(width x - 22) + 47)) :=
  entry_aux _ x (by omega)

theorem cycles : Cycles 14247 := by
  refine ⟨flushes, fun x => ?_⟩
  let t := 21*(width x - 22) + 47
  exact ⟨t,t+6,by omega,by rw [run_add _ _ t 6]; exact (entry_bound x).six.symm⟩

/-- The two listed cycles exhaust all periodic points. To see necessity,
take a multiple of the return time at least as large as the entry bound. -/
theorem periodic_iff (x : Nat) :
    (∃ p, 0 < p ∧ run 14247 x p = x) ↔ OnCycle x := by
  constructor
  · rintro ⟨p,hp,ret⟩
    have back (k : Nat) : run 14247 x (p*k) = x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, run_add, ih, ret]
    have hit := onCycle_mono (entry_bound x) (Nat.le_mul_of_pos_left _ hp)
    rwa [back] at hit
  · exact fun h => ⟨6,by decide,h.six⟩

theorem least_period_iff (x p : Nat) :
    LeastPeriod x p ↔ (x ∈ [0,1] ∧ p = 2) ∨ (x ∈ [15,29,58,117,30,59] ∧ p = 6) := by
  constructor
  · intro h
    have mem := (periodic_iff x).mp ⟨p,h.1,h.2.1⟩
    have split : x ∈ [0,1] ∨ x ∈ [15,29,58,117,30,59] := by
      exact List.mem_append.mp mem
    rcases split with h2|h6
    · exact .inl ⟨h2, unique_period h (least_two h2)⟩
    · exact .inr ⟨h6, unique_period h (least_six h6)⟩
  · rintro (⟨h2,rfl⟩|⟨h6,rfl⟩)
    · exact least_two h2
    · exact least_six h6

end SmallMachine14247
