import SmallMachine14247Deadline
import SmallMachineGrowth

/-!
# The exact remaining obligation at tick n

Specialize SmallMachineGrowth.start_eq to the zero tail. One new input
bit updates *all* old boundary states and starts one new scan. The
last state is forced to be B or C. This gives an induction principle
for the deadline, conditional on a bound for the generated stacks.
-/

namespace SmallMachine14247
open SmallMachineSlow SmallMachineGrowth
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

def extend (qs : List State) (b : Bit) : List State :=
  let r := feed 14247 qs b.val
  r.1 ++ [next 14247 0 (low r.2)]

theorem start_succ (x n : Nat) :
    start 14247 x (n+1) = extend (start 14247 x n) (low (x / 2^n)) := rfl

theorem last_state (x n : Nat) :
    ∃ qs, start 14247 x (n+1) = qs ++ [1] ∨ start 14247 x (n+1) = qs ++ [2] := by
  have step : ∀ b : Bit, next 14247 0 b = 1 ∨ next 14247 0 b = 2 := by decide +kernel
  rw [start_succ, extend]
  let r := feed 14247 (start 14247 x n) (low (x / 2^n)).val
  refine ⟨r.1, ?_⟩
  rcases step (low r.2) with h | h
  · exact .inl (congrArg (fun q => r.1 ++ [q]) h)
  · exact .inr (congrArg (fun q => r.1 ++ [q]) h)

private theorem zero_tail {x n : Nat} (h : width x ≤ n) : x / 2^n = 0 := by
  induction n generalizing x with
  | zero =>
    by_cases z : x = 0
    · simp [z]
    rw [width, if_neg z] at h
    omega
  | succ n ih =>
    by_cases z : x = 0
    · simp [z]
    rw [width, if_neg z] at h
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih (by omega)

theorem at_cut {x n : Nat} (h : width x ≤ n) :
    run 14247 x n = stack 14247 (start 14247 x n) 0 := by
  simpa only [Nat.mul_zero, Nat.add_zero, zero_tail h] using start_eq flushes x 0 n

theorem deadline_iff_boundary (c : Nat) :
    Deadline c ↔ ∀ n x, width x ≤ n →
      OnCycle (run 14247 (stack 14247 (start 14247 x n) 0) (n+c)) := by
  constructor
  · intro d n x h
    rw [← at_cut h, ← run_add]
    exact onCycle_mono (d x) (by omega)
  · intro h x
    have hit := h (width x) x (Nat.le_refl _)
    rw [← at_cut (Nat.le_refl (width x)), ← run_add] at hit
    rwa [show 2 * width x + c = width x + (width x + c) by omega]

/-- I may relate the states to one another. The last premise is the
outstanding time bound on the zero-tail outputs of these stacks. -/
theorem deadline_of_invariant (c : Nat) (I : Nat → List State → Prop)
    (base : I 0 []) (step : ∀ n qs, I n qs → ∀ b, I (n+1) (extend qs b))
    (finish : ∀ n qs, I n qs → OnCycle (run 14247 (stack 14247 qs 0) (n+c))) :
    Deadline c := by
  apply (deadline_iff_boundary c).mpr
  intro n x hx
  clear hx
  apply finish
  induction n with
  | zero => exact base
  | succ n ih => rw [start_succ]; exact step n _ ih _

end SmallMachine14247
