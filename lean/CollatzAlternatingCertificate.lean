import Std

/-!
# A 17-dimensional natural affine certificate for the alternating rules

Each component is a constant or an input coordinate plus a natural offset.
Coefficient comparison is exactly the usual componentwise comparison of
the resulting affine matrix row and offset. Words are read from the leading
marker towards the right end, so successive letters act on the left of the
previous affine map. The certificate is for the two-phase alternating system.
-/

namespace CollatzAlternatingCertificate

abbrev Coord := Fin 17
abbrev State := Coord → Nat

inductive Expr where
  | const (k : Nat)
  | input (i : Coord) (k : Nat)
  deriving DecidableEq

namespace Expr

def coeff : Expr → Coord → Nat
  | .const _, _ => 0
  | .input i _, j => if i = j then 1 else 0

def offset : Expr → Nat
  | .const k | .input _ k => k

def eval : Expr → State → Nat
  | .const k, _ => k
  | .input i k, x => x i + k

def addOffset : Expr → Nat → Expr
  | .const k, n => .const (k+n)
  | .input i k, n => .input i (k+n)

def subst : Expr → (Coord → Expr) → Expr
  | .const k, _ => .const k
  | .input i k, f => (f i).addOffset k

theorem eval_addOffset (e : Expr) (n : Nat) (x : State) :
    (e.addOffset n).eval x = e.eval x + n := by
  cases e <;> simp [addOffset, eval, Nat.add_assoc]

theorem eval_subst (e : Expr) (f : Coord → Expr) (x : State) :
    (e.subst f).eval x = e.eval (fun j => (f j).eval x) := by
  cases e with
  | const k => rfl
  | input i k => exact eval_addOffset (f i) k x

end Expr

inductive Letter where
  | a | b | c | d | e | f | g | z
  deriving DecidableEq
open Letter

/-- Coordinates 0 through 15 carry the valuation estimates indexed by 1 through 16; coordinate 16
is an upper bound used for untracked ternary cases. -/
def bit (digit : Fin 2) (j : Coord) : Expr :=
  if hj : j.val = 16 then .input 16 1
  else if (j.val+1 + 17*digit.val)%2 = 0 then
    .input ⟨(j.val+1 + 17*digit.val)/2 - 1, by have := j.isLt; have := digit.isLt; omega⟩ 1
  else .const 0

def trit (digit : Fin 3) (j : Coord) : Expr :=
  if hj : j.val = 16 then .input 16 2
  else if (j.val+1 + 17*digit.val)%3 = 0 then
    .input ⟨(j.val+1 + 17*digit.val)/3 - 1, by have := j.isLt; have := digit.isLt; omega⟩ 0
  else .input 16 0

/-- On the leading marker these entries are the two-adic valuations of
`17+j` for `1 ≤ j ≤ 16`, followed by the bound 6. -/
def leading : Coord → Expr := fun j =>
  .const (match j.val with
    | 0 | 4 | 8 | 12 => 1
    | 2 | 10 => 2
    | 6 => 3
    | 14 => 5
    | 16 => 6
    | _ => 0)

def letter : Letter → Coord → Expr
  | .a => bit 0
  | .b => bit 1
  | .e => trit 0
  | .f => trit 1
  | .g => trit 2
  | .c => leading
  | .d => fun j => if j.val = 0 then .input 7 0 else .const 0
  | .z => fun j => if j.val = 0 then .input 8 0 else .const 0

/-- Composition computes rows symbolically, without sampling input states. -/
def word : List Letter → Coord → Expr
  | [] => fun j => .input j 0
  | l :: rest => fun j => (word rest j).subst (letter l)

def run : List Letter → State → State
  | [], x => x
  | l :: rest, x => run rest (fun j => (letter l j).eval x)

theorem eval_word (w : List Letter) (x : State) (j : Coord) :
    (word w j).eval x = run w x j := by
  induction w generalizing x with
  | nil => simp [word, run, Expr.eval]
  | cons l w ih => simp [word, run, Expr.eval_subst, ih]

abbrev Rule := List Letter × List Letter

def weakRules : List Rule :=
  [([a,e],[e,a]), ([a,f],[e,b]), ([a,g],[f,a]),
   ([b,e],[f,b]), ([b,f],[g,a]), ([b,g],[g,b]),
   ([c,e],[c,b]), ([c,f],[c,a,a]), ([c,g],[c,a,b])]

def endRules : List Rule :=
  [([a,a,a,d],[e,e,z]), ([b,b,b,z],[g,g,d])]

/-- Componentwise order on both matrix coefficients and offsets. -/
def RowLE (lo hi : Expr) : Prop :=
  lo.offset ≤ hi.offset ∧ ∀ j, lo.coeff j ≤ hi.coeff j

instance (lo hi : Expr) : Decidable (RowLE lo hi) := by
  unfold RowLE; infer_instance

def weak (r : Rule) : Prop := ∀ j, RowLE (word r.2 j) (word r.1 j)
instance (r : Rule) : Decidable (weak r) := by unfold weak; infer_instance

/-- All eleven rules are weak in every row. -/
theorem matrix_weak : ∀ r ∈ weakRules ++ endRules, weak r := by decide

/-- For each end rule the first output has the identical linear part and the
left-hand offset exceeds the right-hand offset by exactly three. -/
theorem end_row : ∀ r ∈ endRules,
    word r.1 0 = (word r.2 0).addOffset 3 := by decide

theorem eval_row_le (lo hi : Expr) (h : RowLE lo hi) (x : State) :
    lo.eval x ≤ hi.eval x := by
  obtain ⟨off, coeff⟩ := h
  cases lo with
  | const k =>
    cases hi <;> simp [Expr.offset, Expr.eval] at * <;> omega
  | input i k =>
    have positive := coeff i
    cases hi with
    | const m => simp [Expr.coeff] at positive
    | input j m =>
      by_cases eq : i=j
      · subst j; simpa [Expr.offset, Expr.eval] using off
      · simp [Expr.coeff, Ne.symm eq] at positive

/-- In particular these comparisons hold pointwise on all natural states. -/
theorem all_inputs_weak (r : Rule) (hr : r ∈ weakRules ++ endRules) (x : State) (j : Coord) :
    run r.2 x j ≤ run r.1 x j := by
  rw [← eval_word, ← eval_word]
  exact eval_row_le _ _ (matrix_weak r hr j) x

theorem both_inputs_drop_three (r : Rule) (hr : r ∈ endRules) (x : State) :
    run r.1 x 0 = run r.2 x 0 + 3 := by
  rw [← eval_word, ← eval_word, end_row r hr, Expr.eval_addOffset]

private theorem run_append (p q : List Letter) (x : State) :
    run (p++q) x = run q (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih => exact ih _

private theorem run_mono (w : List Letter) (x y : State) (h : ∀ j, x j ≤ y j) :
    ∀ j, run w x j ≤ run w y j := by
  induction w generalizing x y with
  | nil => exact h
  | cons l w ih =>
    apply ih
    intro j
    cases letter l j with
    | const k => exact Nat.le_refl _
    | input i k => exact Nat.add_le_add_right (h i) k

/-- A derivation of the printed rewrite system, indexed by the number of
end updates. Auxiliary rules act inside any context; end rules require the
right boundary. -/
inductive Derivation : List Letter → List Letter → Nat → Prop
  | done (w) : Derivation w w 0
  | aux (r : Rule) (hr : r ∈ weakRules) (p q) {y n}
      (tail : Derivation (p ++ r.2 ++ q) y n) :
      Derivation (p ++ r.1 ++ q) y n
  | update (r : Rule) (hr : r ∈ endRules) (p) {y n}
      (tail : Derivation (p ++ r.2) y n) :
      Derivation (p ++ r.1) y (n+1)

/-- A single initial rank bounds the number of alternating end updates in
every finite derivation, including arbitrary intermediate mixed spellings. -/
theorem derivation_budget {w y : List Letter} {n : Nat}
    (path : Derivation w y n) (x : State) :
    run y x 0 + 3*n ≤ run w x 0 := by
  induction path with
  | done => simp
  | aux r hr p q _ ih =>
    apply Nat.le_trans ih
    simp only [run_append]
    apply run_mono
    exact all_inputs_weak r (List.mem_append_left _ hr) (run p x)
  | update r hr p _ ih =>
    simp only [run_append] at ih ⊢
    have drop := both_inputs_drop_three r hr (run p x)
    omega

end CollatzAlternatingCertificate
