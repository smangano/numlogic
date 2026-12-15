import SmallMachineSlow

/-!
# Escape on a regular language

A finite automaton labels canonical binary words with natural ranks.
Rank zero rejects a word. On accepted words the triple of width, rank
and numerical value increases lexicographically at every tick.
-/

namespace SmallMachineRegular
open SmallMachineSlow

/-- Rows give the successors on zero and one, followed by the rank. -/
abbrev Automaton := List (Nat × Nat × Nat)

def advance (A : Automaton) (u b : Nat) : Nat :=
  let r := A[u]?.getD (0,0,0)
  if b = 0 then r.1 else r.2.1

def rank (A : Automaton) (u : Nat) : Nat :=
  (A[u]?.getD (0,0,0)).2.2

def label (A : Automaton) (u x : Nat) : Nat :=
  if x = 0 then rank A u else label A (advance A u (x%2)) (x/2)
termination_by x
decreasing_by omega

def width (x : Nat) : Nat :=
  if x = 0 then 0 else width (x/2) + 1
termination_by x
decreasing_by omega

theorem width_pos {x : Nat} : 0 < width x ↔ 0 < x := by
  rw [width]
  split <;> omega

theorem width_one {x : Nat} (hx : 0 < x) : width x = 1 ↔ x = 1 := by
  have := width_pos (x := x/2)
  rw [width, if_neg (by omega)]
  omega

/-- At a cut through a tick, q is the machine state and u, v are the
automaton states on the input and output so far. Credit p accounts for
lower bits in a possible numerical tie-break. -/
structure Cut where
  q : State
  u : Nat
  v : Nat
  p : Nat
  deriving DecidableEq

/-- The output of the first wire is dropped. A constant credit of 2
is enough when width and rank decide all comparisons. -/
def first (c : Nat) (A : Automaton) (tight : Bool) (b : Bit) : Cut :=
  ⟨next c 0 b, advance A 0 b.val, 0, if tight then b.val + 1 else 2⟩

def step (c : Nat) (A : Automaton) (tight : Bool) (s : Cut) (d : Bit) : Cut :=
  let a := out c s.q d
  ⟨next c s.q d, advance A s.u d.val, advance A s.v a,
    if tight then (2*d.val + s.p + 1 - a)/2 else 2⟩

def Terminal (c : Nat) (A : Automaton) (s : Cut) : Prop :=
  let t := flush c s.q
  let r := rank A s.u
  let r' := label A s.v t
  0 < r → 0 < t ∧ 0 < r' ∧ (2 ≤ t ∨ r < r' ∨ (r = r' ∧ s.p ≤ t))

instance (c : Nat) (A : Automaton) (s : Cut) : Decidable (Terminal c A s) := by
  unfold Terminal
  infer_instance

def Checked (c : Nat) (A : Automaton) (tight : Bool) (nodes : List Cut) : Prop :=
  Flushes c ∧ rank A 0 = 0 ∧
  (∀ b, first c A tight b ∈ nodes) ∧
  ∀ s ∈ nodes, s.p ≤ 2 ∧ Terminal c A s ∧ ∀ b, step c A tight s b ∈ nodes

instance (c : Nat) (A : Automaton) (tight : Bool) (nodes : List Cut) :
    Decidable (Checked c A tight nodes) := by unfold Checked; infer_instance

variable {c : Nat} {A : Automaton} {tight : Bool} {nodes : List Cut}

/-- After all low wires in a cut, the remaining input x has one fewer
wire to contribute than the remaining output y. When the widths and
ranks tie, the stronger lower bound 2*x+p propagates back to the start. -/
theorem Checked.bound (h : Checked c A tight nodes) (x : Nat) (s : Cut)
    (hs : s ∈ nodes) (hx : 0 < label A s.u x) :
    let y := scan c s.q x
    let r := label A s.u x
    let r' := label A s.v y
    0 < r' ∧ (width x + 1 < width y ∨
      width x + 1 = width y ∧ (r < r' ∨ r = r' ∧ 2*x + s.p ≤ y)) := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    dsimp only
    obtain ⟨hp, ht, he⟩ := h.2.2.2 s hs
    by_cases hz : x = 0
    · subst x
      rw [label, if_pos rfl] at hx
      obtain ⟨ht0, ht1, ht2⟩ := ht hx
      have := width_pos.mpr ht0
      have := width_one ht0
      rw [scan_zero, label.eq_1 A s.u 0, if_pos rfl, width.eq_1 0, if_pos rfl]
      omega
    let d := low x
    let t := step c A tight s d
    let a := out c s.q d
    let z := scan c t.q (x/2)
    have hd : d.val = x%2 := rfl
    have ha : a < 2 := Nat.mod_lt _ (by decide)
    have hcredit : 2*d.val + s.p ≤ a + 2*t.p := by
      simp only [t, a, step]
      split <;> omega
    rw [label, if_neg hz] at hx
    have hi := ih (x/2) (by omega) t (he d) hx
    change 0 < label A t.v z ∧ (width (x/2) + 1 < width z ∨
      width (x/2) + 1 = width z ∧ (label A t.u (x/2) < label A t.v z ∨
      label A t.u (x/2) = label A t.v z ∧ 2*(x/2) + t.p ≤ z)) at hi
    have hz' : 0 < z := width_pos.mp (by omega)
    rw [scan_step h.1, label.eq_1 A s.u x, if_neg hz, width.eq_1 x, if_neg hz]
    change 0 < label A s.v (a + 2*z) ∧ (width (x/2) + 1 + 1 < width (a + 2*z) ∨
      width (x/2) + 1 + 1 = width (a + 2*z) ∧
      (label A t.u (x/2) < label A s.v (a + 2*z) ∨
      label A t.u (x/2) = label A s.v (a + 2*z) ∧ 2*x + s.p ≤ a + 2*z))
    have hlabel : label A s.v (a + 2*z) = label A t.v z := by
      rw [label, if_neg (by omega), show (a + 2*z)%2 = a by omega,
        show (a + 2*z)/2 = z by omega]
      rfl
    rw [hlabel, width.eq_1 (a + 2*z), if_neg (by omega), show (a + 2*z)/2 = z by omega]
    omega

def Grows (A : Automaton) (x y : Nat) : Prop :=
  width x < width y ∨ width x = width y ∧
    (label A 0 x < label A 0 y ∨ label A 0 x = label A 0 y ∧ x < y)

theorem Checked.grows (h : Checked c A tight nodes) (x : Nat) (hx : 0 < label A 0 x) :
    0 < label A 0 (tick c x) ∧ Grows A x (tick c x) := by
  have hx0 : x ≠ 0 := by
    intro eq
    rw [eq, label, if_pos rfl, h.2.1] at hx
    omega
  rw [label, if_neg hx0] at hx
  have hi := h.bound (x/2) _ (h.2.2.1 (low x)) hx
  simp only [first, low] at hi
  rw [tick_step h.1, Grows, label.eq_1 A 0 x, if_neg hx0, width.eq_1 x, if_neg hx0]
  unfold low
  split at hi <;> omega

theorem Checked.escapes (h : Checked c A tight nodes) {x : Nat}
    (hx : 0 < label A 0 x) : Escapes c x := by
  have good (i : Nat) : 0 < label A 0 (run c x i) := by
    induction i with
    | zero => exact hx
    | succ i ih => exact (h.grows _ ih).1
  have inc (i j : Nat) (lt : i < j) : Grows A (run c x i) (run c x j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (h.grows _ (good j)).2
      rw [run]
      by_cases he : i = j
      · subst i; exact step
      have prev := ih (by omega)
      unfold Grows at *
      omega
  apply NoRepeat.escapes
  intro i j lt eq
  have up := inc i j lt
  rw [eq, Grows] at up
  omega

end SmallMachineRegular
