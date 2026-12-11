import CollatzParityBudget
import CollatzTwoUnit

/-!
# Which changes to multiples of three can matter?

The shortcut and the parity-budget machine both leave multiples of
three at the first odd input. If an alteration only affects odd
multiples of three, convergence splits into ordinary convergence
and eventual exit from those multiples. Full binary refinement
makes such an isolated change impossible.
-/

namespace CollatzThreeExit

open CollatzDescent CollatzSparseMachine

def Exterior (b : Nat → Nat) : Prop :=
  (∀ n, b (2*n) = n) ∧ (∀ n, n%2 = 1 → b n % 3 ≠ 0)

def Agrees (f b : Nat → Nat) : Prop := ∀ n, n%3 ≠ 0 → f n = b n

def Exits (f : Nat → Nat) : Prop :=
  ∀ n, 0 < n → ∃ t, run f n t % 3 ≠ 0

theorem shortcut_exterior : Exterior step := by
  refine ⟨fun n => by simp [step], fun n odd => ?_⟩
  rw [step, if_neg (by omega)]
  omega

theorem budget_exterior (w : Nat) (hw : 2 ≤ w) :
    Exterior (CollatzParityBudget.machine w) :=
  ⟨fun n => by rw [CollatzParityBudget.even _ _ hw (by omega)]; omega,
    fun n => CollatzParityBudget.leaves_three w n hw⟩

variable {b f : Nat → Nat}

theorem stays_out (base : Exterior b) (n : Nat) (outside : n%3 ≠ 0) :
    b n % 3 ≠ 0 := by
  by_cases ev : n%2 = 0
  · have eq : b n = n/2 := by
      calc
        _ = b (2*(n/2)) := congrArg b (by omega)
        _ = n/2 := base.1 _
    omega
  · exact base.2 n (by omega)

theorem exit_base (base : Exterior b) : Exits b := by
  intro n pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ev : n%2 = 0
    · obtain ⟨t, out⟩ := ih (n/2) (by omega) (by omega)
      have eq : b n = n/2 := by
        calc
          _ = b (2*(n/2)) := congrArg b (by omega)
          _ = n/2 := base.1 _
      exact ⟨t+1, by rw [run, eq]; exact out⟩
    exact ⟨1, base.2 n (by omega)⟩

theorem exterior_run (base : Exterior b) (same : Agrees f b)
    (n t : Nat) (out : n%3 ≠ 0) :
    run f n t = run b n t ∧ run f n t % 3 ≠ 0 := by
  induction t generalizing n with
  | zero => exact ⟨rfl, out⟩
  | succ t ih =>
    rw [run, run, same _ out]
    exact ih _ (stays_out base _ out)

/-- No assumption about the altered steps on multiples of three. -/
theorem split_total (base : Exterior b) (same : Agrees f b) :
    Total f ↔ Total b ∧ Exits f := by
  constructor
  · intro all
    constructor
    · intro n pos
      obtain ⟨t, out⟩ := exit_base base n pos
      obtain ⟨u, hit⟩ := all (run b n t) (by omega)
      exact ⟨t+u, by rw [run_add, ← (exterior_run base same _ _ out).1, hit]⟩
    · intro n pos
      obtain ⟨t, hit⟩ := all n pos
      exact ⟨t, by rw [hit]; decide⟩
  · rintro ⟨all, exits⟩ n pos
    obtain ⟨t, out⟩ := exits n pos
    obtain ⟨u, hit⟩ := all (run f n t) (by omega)
    exact ⟨t+u, by rw [run_add, (exterior_run base same _ _ out).1, hit]⟩

theorem budget_iff (w : Nat) (hw : 2 ≤ w)
    (same : Agrees f (CollatzParityBudget.machine w)) :
    Total f ↔ Exits f := by
  rw [split_total (budget_exterior w hw) same, and_iff_right (CollatzParityBudget.total w hw)]

/-- Both signs 3n ± 1 force exit. Such sign changes confined to odd
multiples of three preserve exactly the original totality question. -/
theorem sign_iff (same : Agrees f step) (even : ∀ n, f (2*n) = n)
    (odd : ∀ n, n%2 = 1 → f n = (3*n+1)/2 ∨ f n = (3*n-1)/2) :
    Total f ↔ Total step := by
  have base : Exterior f := ⟨even, fun n hn => by rcases odd n hn with eq|eq <;> omega⟩
  rw [split_total shortcut_exterior same, and_iff_left (exit_base base)]

/-- A parity-compatible map is determined by its values off the
multiples of three. This needs no bound on the size of the change. -/
theorem rigid (flip : CollatzTwoUnit.Flip f) (same : Agrees f step) : f = step := by
  funext n
  by_cases out : n%3 ≠ 0
  · exact same n out
  have mult : n%3 = 0 := by omega
  let k := f n + step n
  let d := 2^(k+1)
  have rem (j : Nat) : 2^j % 3 ≠ 0 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have next : (n+d)%3 ≠ 0 := by have := rem (k+1); dsimp [d]; omega
  have edit := CollatzTwoUnit.lift_of_flip flip n k 1
  have orig := CollatzTwoUnit.step_lift n k 1
  rw [Nat.mul_one] at orig
  rw [Nat.mul_one, same _ next, orig] at edit
  have low : k < 2^k := Nat.lt_two_pow_self
  rw [Nat.mul_one, Nat.pow_succ] at edit
  rw [Nat.mod_eq_of_lt (show step n + 2^k < 2^k*2 by dsimp [k] at *; omega),
      Nat.mod_eq_of_lt (show f n + 2^k < 2^k*2 by dsimp [k] at *; omega)] at edit
  omega

end CollatzThreeExit
