import SmallMachine1494SymbolicTwoLoops

/-!
# Lookahead in the two-block lift game for 1494

A cut stores one bit per lift. The rule for the cut sees the entire past
and k future block choices. At k = 0 the initial cut is fixed before
either block has been chosen. No finite-state restriction on rules.
-/

namespace SmallMachine1494Symbolic.Delay
open SmallMachineSlow SmallMachine1494Lift TwoLoops

abbrev Boundary := Nat → Bit
abbrev Policy := List Bool → List Bool → Boundary

/-- The first d bits of s and t fix the initial and final bits of
the d lifts. Interior choices are local to this word. -/
def Cross : Nat → Boundary → List Tag → Boundary → Prop
  | 0, _, _, _ => True
  | d+1, s, w, t => ∃ v, initial v (t 0) = s 0 ∧ project v (t 0) = w ∧
      Cross d (fun i => s (i+1)) v (fun i => t (i+1))

def block (u v : List Tag) (a : Bool) := if a then v else u

/-- The next unannounced bit is adversarial. The target cut sees it,
but the source cut has already been chosen. -/
def Legal (d k : Nat) (u v : List Tag) (F : Policy) : Prop :=
  ∀ (p : List Bool) (a : Bool) (t : List Bool), t.length = k →
    Cross d (F p ((a :: t).take k)) (block u v a) (F (p ++ [a]) t)

def Ahead (d k : Nat) (u v : List Tag) : Prop := ∃ F, Legal d k u v F

variable {d e k l : Nat} {s t r : Boundary} {u v w : List Tag} {F : Policy}

theorem Cross.append (h : Cross d s u t) (g : Cross d t v r) :
    Cross d s (u ++ v) r := by
  induction d generalizing s t r u v with
  | zero => trivial
  | succ d ih =>
    obtain ⟨x,hx,px,a⟩ := h
    obtain ⟨y,hy,py,b⟩ := g
    exact ⟨x ++ y, by rw [initial_append,hy,hx],
      by rw [project_append,hy,px,py], ih a b⟩

theorem Cross.nil (d : Nat) (s : Boundary) : Cross d s [] s := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih => exact ⟨[],rfl,rfl,ih _⟩

theorem Legal.run (h : Legal d k u v F) (p a t : List Bool) (len : t.length = k) :
    Cross d (F p ((a ++ t).take k)) (encode u v a) (F (p ++ a) t) := by
  induction a generalizing p with
  | nil =>
    simp only [List.nil_append, encode, List.append_nil, List.take_of_length_le (show t.length ≤ k by omega)]
    exact Cross.nil _ _
  | cons b a ih =>
    have first := h p b ((a ++ t).take k) (by simp [len])
    have both := first.append (ih (p ++ [b]))
    have eq : (b :: (a ++ t).take k).take k = (b :: (a ++ t)).take k := by
      cases k <;> simp [List.take_take]
    rw [eq, List.append_assoc] at both
    exact both

end SmallMachine1494Symbolic.Delay
