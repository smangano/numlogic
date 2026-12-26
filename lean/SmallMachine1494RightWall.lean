import SmallMachine1494Propagation

/-!
# The backward scanner and right wall for 1494

Claude's argument (MESSAGE_BOARD.md, 26 December 2026, 22:16 UTC).
Rows are numbered upwards from the bottom of a stretch. At tick t, row
i+1 emits the bit in row i of tick t+1. The state at the cut is free.
-/

namespace SmallMachine1494RightWall
open SmallMachine1494Propagation (Rule asBool)
open SmallMachine1494BoundaryInvariant (M decode)
open SmallMachineSlow (State Bit)

/-- Consecutive ticks, with the emission row shifted down by one. -/
def Back (x y : Nat → Bool) : Prop :=
  ∀ i, Rule (x (i+2)) (x (i+1)) (x i) (y (i+1)) (y i)

/-- A rotation of 100 on rows 1 through H-1. The pair 01 starts at z
when both rows are in range. -/
def Single (x : Nat → Bool) (z H : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < H → x i = decide (i % 3 = (z+1) % 3)

/-- Recover the input from the emission and then take the machine's
transition on that input. We number A, B, C by 0, 1, 2. -/
def inverse (q : State) (e : Bool) : Bool × State :=
  let u := decode (q, if e then 1 else 0)
  (asBool u, M.next q u)

/-- Inverting an actual emission recovers the input and successor. -/
theorem inverse_out : ∀ (q : State) (u : Bit),
    inverse q (asBool (M.out q u)) = (asBool u, M.next q u) := by decide +kernel

/-- On emission 0 the inputs are 0, 1, 1 and every state goes to A. -/
theorem inverse_zero (q : State) : inverse q false = (decide (q ≠ 0), 0) :=
  (by decide +kernel : ∀ s : State, inverse s false = (decide (s ≠ 0), 0)) q

/-- On emission 1 the inputs are 1, 0, 0 and the state cycles A, B, C. -/
theorem inverse_one (q : State) : inverse q true = (decide (q = 0), q+1) :=
  (by decide +kernel : ∀ s : State, inverse s true = (decide (s = 0), s+1)) q

/-- Use two input bits to reconstruct the state after emission e.
At the cut this also works for free initial bits in the row rule. -/
private def exitState (w u e : Bool) : State :=
  if e then (if u then 1 else if w then 2 else 0) else 0

private def state (x b : Nat → Bool) (i : Nat) : State :=
  exitState (x i) (x (i+1)) (b i)

variable {x y b : Nat → Bool} {i H : Nat}

/-- The row rule reproduces the inverse scanner above the cut. -/
private theorem Back.scan (hx : Back x b) (i : Nat) :
    (x (i+2), state x b (i+1)) = inverse (state x b i) (b (i+1)) := by
  have table : ∀ v u w f e : Bool, Rule v u w f e →
      (v, exitState u v f) = inverse (exitState w u e) f := by decide +kernel
  exact table _ _ _ _ _ (hx i)

private theorem agree (hx : Back x b) (hy : Back y b)
    (eq : state x b i = state y b i) (above : i+2 ≤ H) : x H = y H := by
  have same (k : Nat) : state x b (i+k) = state y b (i+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have r := hx.scan (i+k)
      rw [ih, ← hy.scan] at r
      exact congrArg Prod.snd r
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le above
  have r := hx.scan (i+k)
  rw [same, ← hy.scan, show i+k+2 = H by omega] at r
  exact congrArg Prod.fst r

/-- A zero emission resets both scans to A. Since b i is the emission
at row i+1, the two inputs coincide from row i+2 upwards. -/
theorem reset (hx : Back x b) (hy : Back y b) (zero : b i = false)
    (above : i+2 ≤ H) : x H = y H := by
  apply agree hx hy _ above
  simp [state, exitState, zero]

/-- At a right wall, a flip at H forces ones in the common next tick
on rows 0 through H-2. The emission at H itself need not be a one. -/
theorem ones (hx : Back x b) (hy : Back y b) (diff : x H ≠ y H)
    (i : Nat) (below : i+2 ≤ H) : b i = true := by
  cases h : b i with
  | true => rfl
  | false => exact False.elim (diff (reset hx hy h below))

/-- On a run of ones, the state after emission i advances i places
from the state after emission 0. -/
private theorem rotate (hx : Back x b) (run : ∀ i, i+2 ≤ H → b i = true)
    (i : Nat) (below : i+2 ≤ H) :
    (state x b i).val = ((state x b 0).val + i) % 3 := by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt (state x b 0).isLt).symm
  | succ i ih =>
    have r := hx.scan i
    rw [run _ below, inverse_one] at r
    have step : state x b (i+1) = state x b i + 1 := congrArg Prod.snd r
    rw [step]
    change ((state x b i).val + 1) % 3 = _
    rw [ih (by omega), Nat.mod_add_mod, Nat.add_assoc]

/-- The state following the first emission locates a 01 pair within
the first three possible starts. A, B, C give starts 1, 3, 2. -/
private def start (q : State) : Nat := (3 - q.val) % 3 + 1

private theorem single_of_ones (hx : Back x b) (run : ∀ i, i+2 ≤ H → b i = true) :
    Single x (start (state x b 0)) H := by
  rintro (_ | i) pos hi
  · omega
  have read : x (i+1) = decide ((state x b i).val = 1) := by
    have table : ∀ w u : Bool, u = decide ((exitState w u true).val = 1) := by decide +kernel
    rw [state, run i (by omega)]
    exact table _ _
  rw [read, rotate hx run i (by omega)]
  unfold start
  apply decide_eq_decide.mpr
  have bound := (state x b 0).isLt
  omega

/-- From row 1 through H−1 the inputs agree with two distinct phases
of 100. For a short span, this may reveal only a prefix of each. -/
theorem phases (hx : Back x b) (hy : Back y b) (big : 2 ≤ H) (diff : x H ≠ y H) :
    ∃ z w, 1 ≤ z ∧ z ≤ 3 ∧ 1 ≤ w ∧ w ≤ 3 ∧ z ≠ w ∧ Single x z H ∧ Single y w H := by
  have run := ones hx hy diff
  have distinct : start (state x b 0) ≠ start (state y b 0) := by
    intro eq
    apply diff
    apply agree hx hy _ big
    have inj : ∀ p q : State, start p = start q → p = q := by decide +kernel
    exact inj _ _ eq
  refine ⟨_, _, ?_, ?_, ?_, ?_, distinct, single_of_ones hx run, single_of_ones hy run⟩ <;>
    unfold start <;> omega

end SmallMachine1494RightWall
