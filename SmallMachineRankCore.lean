import SmallMachineUEnvelopeLower

/-!
# Regular strict order comparisons on canonical positive binary words

R x y means y is below x. The recursion for Depth encodes height at
least n at a given point. Above encodes height at least ω+n. Thus Lower
requires height at least ω+ω. The Mathlib layer relates these predicates
to ordinal-valued ranks of well-founded relations.
-/

namespace SmallMachineRank
open SmallMachineU.EnvelopeLower

abbrev Rel := Nat → Nat → Prop

def Regular (R : Rel) : Prop :=
  ∃ q, ∃ D : DFA Bool q, ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y)

def Trans (R : Rel) : Prop :=
  ∀ x y z, 0 < x → 0 < y → 0 < z → R x y → R y z → R x z

def Drops (F : Nat → Nat) (R : Rel) : Prop := ∀ x, 1 < x → R x (F x)

def Depth (R : Rel) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, x => ∃ y, 0 < y ∧ R x y ∧ Depth R n y

def Above (R : Rel) : Nat → Nat → Prop
  | 0, x => ∀ n, Depth R n x
  | n+1, x => ∃ y, 0 < y ∧ R x y ∧ Above R n y

def Lower (R : Rel) : Prop := ∀ n, ∃ x, 0 < x ∧ Above R n x

/-- Two consecutive copies of the natural numbers. False is the first. -/
def TwoBlocks (R : Rel) : Prop :=
  ∃ block : Nat → Bool, ∃ index : Nat → Nat, ∀ x y, 0 < x → 0 < y →
    (R x y ↔ (block x = true ∧ block y = false) ∨
      (block x = block y ∧ index y < index x))

def Edge (R : Rel) (y x : Nat) : Prop := 0 < x ∧ 0 < y ∧ R x y
def Ranking (F : Nat → Nat) (R : Rel) : Prop :=
  Regular R ∧ Trans R ∧ Drops F R ∧ WellFounded (Edge R)

end SmallMachineRank
