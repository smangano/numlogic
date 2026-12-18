import SmallMachineFive

/-!
# Shortcut Collatz and its one-transition neighbour

Require the usual start 1 ↦ 2. There are two choices left. On the odd
branch write x = 2u+1. One choice gives 3u+2. The other adds twice the
mask of ones in u immediately preceded by at least two zeros in reading
order. The correction can be arbitrarily large.
-/

namespace SmallMachineFiveArithmetic
open SmallMachineSlow SmallMachineToyMinimal SmallMachineFive

/-- The state is the carry 0, 1 or 2. With jump enabled, reading a one
resets it to 2. Each zero decreases a nonzero carry by one. -/
def dest (jump : Bool) (q : State) (b : Bit) : State :=
  if b = 0 then (if q = 2 then 1 else 0)
  else if q = 0 ∧ !jump then 1 else 2

def emit (q : State) (b : Bit) := (q.val + b.val) % 2

def mark (jump : Bool) (q : State) (b : Bit) :=
  if jump ∧ q = 0 then b.val else 0

def mask (jump : Bool) (q : State) (x : Nat) : Nat :=
  if x = 0 then 0
  else mark jump q (low x) + 2 * mask jump (dest jump q (low x)) (x/2)
termination_by x
decreasing_by omega

def value (jump : Bool) (q : State) (x : Nat) :=
  3*x + q.val + 2*mask jump q x

theorem arithmetic (jump : Bool) (q : State) (b : Bit) (x : Nat) :
    value jump q (2*x+b.val) =
      emit q b + 2*value jump (dest jump q b) x := by
  have row : ∀ j q b, 3*b.val + q.val + 2*mark j q b =
      emit q b + 2*(dest j q b).val := by decide
  have a : mask jump q (2*x+b.val) =
      mark jump q b + 2*mask jump (dest jump q b) x := by
    by_cases z : 2*x+b.val = 0
    · have hz : x = 0 := by omega
      have bz : b = 0 := Fin.ext (by change b.val = 0; omega)
      subst x; subst b
      simp [mask,mark]
    rw [mask, if_neg z, show low (2*x+b.val) = b from Fin.ext (by
      change (2*x+b.val)%2 = b.val; omega), show (2*x+b.val)/2 = x by omega]
  unfold value
  rw [a]
  have := row jump q b
  omega

def rule (jump : Bool) (x : Nat) :=
  if x%2 = 0 then x/2 else value jump 2 (x/2)

theorem even (j : Bool) (x : Nat) : rule j (2*x) = x := by
  unfold rule; rw [if_pos (by omega)]; omega

theorem odd (j : Bool) (x : Nat) :
    rule j (2*x+1) = 3*x+2+2*mask j 2 x := by
  unfold rule
  rw [if_neg (by omega), show (2*x+1)/2 = x by omega]
  rfl

theorem shortcut (x : Nat) : rule false (2*x+1) = 3*x+2 := by
  have z (y : Nat) (q : State) : mask false q y = 0 := by
    induction y using Nat.strongRecOn generalizing q with
    | ind y ih =>
      by_cases h : y = 0
      · simp [h,mask]
      rw [mask, if_neg h, ih (y/2) (by omega)]
      simp [mark]
  rw [odd,z]

theorem distinct : rule false 9 = 14 ∧ rule true 9 = 22 := by decide +kernel

/-! Both choices really occur in the specified class. -/

private def idx (q : State) : Fin 5 := ⟨2+q.val, by omega⟩
private def label (s : Fin 5) : State := ⟨s.val-2, by omega⟩

private def next5 (j : Bool) (s : Fin 5) (b : Bit) : Fin 5 :=
  if s = 0 then (if b = 0 then 1 else 4)
  else if s = 1 then 1 else idx (dest j (label s) b)

private def output5 (s : Fin 5) (b : Bit) : Nat :=
  if s = 0 then 0 else if s = 1 then b.val else emit (label s) b

private def value5 (j : Bool) (s : Fin 5) (x : Nat) :=
  if s = 0 then 2 * rule j x else if s = 1 then x else value j (label s) x

private theorem at_idx (j : Bool) (q : State) (x : Nat) :
    value5 j (idx q) x = value j q x := by
  have clear : ∀ a, idx a ≠ 0 ∧ idx a ≠ 1 ∧ label (idx a) = a := by decide
  rw [value5,if_neg (clear q).1,if_neg (clear q).2.1,(clear q).2.2]

def exampleMachine (j : Bool) : Machine 5 where
  start := 0
  dest := next5 j
  emit := output5
  bit := by decide
  value := value5 j
  step := by
    intro s b x
    by_cases z : s = 0
    · subst s
      rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl|rfl
      · change 2*rule j (2*x) = 0+2*x
        rw [even,Nat.zero_add]
      · change 2*rule j (2*x+1) = 0+2*value j 2 x
        rw [odd,Nat.zero_add]; rfl
    by_cases i : s = 1
    · subst s
      change 2*x+b.val = b.val+2*x
      omega
    rw [value5,if_neg z,if_neg i,output5,if_neg z,if_neg i,
      next5,if_neg z,if_neg i,at_idx,arithmetic]

theorem realized (j : Bool) :
    let a := exampleMachine j
    a.tick = rule j ∧ (∀ x, a.tick (2*x) = x) ∧
    (∀ x, 2*x+1 < a.tick (2*x+1)) ∧ Invertible a ∧ a.tick 1 = 2 := by
  have e : (exampleMachine j).tick = rule j := by
    funext x
    change 2*rule j x/2 = rule j x
    omega
  dsimp only
  rw [e]
  refine ⟨rfl,even _,fun x => ?_,?_,?_⟩
  · rw [odd]; omega
  · cases j <;> unfold Invertible <;> decide +kernel
  · cases j <;> decide +kernel

variable (m : Machine 5)

private def carry (q : State) := if q = 2 then m.B else if q = 1 then D m else E m

theorem read_rows {j : Bool} (h : Rows m false j) (q : State) (b : Bit) :
    m.dest (carry m q) b = carry m (dest j q b) ∧ m.emit (carry m q) b = emit q b := by
  rcases (by decide : ∀ q : State, q = 0 ∨ q = 1 ∨ q = 2) q with rfl|rfl|rfl <;>
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl|rfl
  · exact h.e0
  · cases j <;> exact h.e1
  · exact ⟨rfl,h.d0⟩
  · exact h.d1
  · exact ⟨rfl,h.b0⟩
  · exact h.b1

theorem realizes {j : Bool} (h : Rows m false j) (half : ∀ x, m.tick (2*x) = x) :
    m.tick = rule j := by
  have step (q : State) (b : Bit) (x : Nat) :
      m.value (carry m q) (2*x+b.val) =
        emit q b + 2*m.value (carry m (dest j q b)) x := by
    rw [m.step, (read_rows m h q b).1, (read_rows m h q b).2]
  have eq (x : Nat) (q : State) : m.value (carry m q) x = value j q x := by
    induction x using Nat.strongRecOn generalizing q with
    | ind x ih =>
      by_cases z : x = 0
      · subst x
        have a : m.value (E m) 0 = 0 + 2*m.value (E m) 0 := step 0 0 0
        have d : m.value (D m) 0 = 1 + 2*m.value (E m) 0 := step 1 0 0
        have b : m.value m.B 0 = 0 + 2*m.value (D m) 0 := step 2 0 0
        rw [value, mask, if_pos rfl]
        rcases (by decide : ∀ q : State, q = 0 ∨ q = 1 ∨ q = 2) q with rfl|rfl|rfl
        · change m.value (E m) 0 = 0; omega
        · change m.value (D m) 0 = 1; omega
        · change m.value m.B 0 = 2; omega
      have e : 2*(x/2)+(low x).val = x := by simp only [low,Fin.val_mk]; omega
      have s := step q (low x) (x/2)
      rw [ih (x/2) (by omega), ← arithmetic, e] at s
      exact s
  funext x
  rcases Nat.mod_two_eq_zero_or_one x with a|a
  · rw [show x = 2*(x/2) by omega, half, even]
  · have b : m.tick (2*(x/2)+1) = m.value (carry m 2) (x/2) := branch m 1 (x/2)
    rw [show 2*(x/2)+1 = x by omega,eq] at b
    rw [b,rule,if_neg (by omega)]

theorem classified (half : ∀ x, m.tick (2*x) = x)
    (grow : ∀ x, 2*x+1 < m.tick (2*x+1)) (inv : Invertible m) (one : m.tick 1 = 2) :
    m.tick = rule false ∨ m.tick = rule true := by
  rcases two m half grow inv one with h|h
  · exact Or.inl (realizes m h half)
  · exact Or.inr (realizes m h half)

/-- The first eight positive values agree. The neighbour reverses the
order of 9 and 11. This is enough to select shortcut Collatz. -/
theorem first_difference :
    (∀ i : Fin 9, rule true i.val = rule false i.val) ∧ rule true 11 = 17 := by
  decide +kernel

theorem ordered_iff (half : ∀ x, m.tick (2*x) = x)
    (grow : ∀ x, 2*x+1 < m.tick (2*x+1)) (inv : Invertible m) (one : m.tick 1 = 2) :
    (∀ a b : Nat, a < b → m.tick (2*a+1) < m.tick (2*b+1)) ↔
      ∀ x, m.tick (2*x+1) = 3*x+2 := by
  constructor
  · intro ordered
    rcases classified m half grow inv one with h|h
    · rw [h]; exact shortcut
    have bad : m.tick 9 < m.tick 11 := ordered 4 5 (by decide)
    rw [h,distinct.2,first_difference.2] at bad
    omega
  · intro branch_eq a b lt
    rw [branch_eq,branch_eq]
    omega

end SmallMachineFiveArithmetic
