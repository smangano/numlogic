import Std

/-!
# Integer centers for a finite periodic word of aligned pair choices

The aligned update with label `e` satisfies `8*y=9*x+e`. A single
denominator and a center for each cyclic phase make every such update an
exact multiplication by 9/8. No existence of an infinite orbit is assumed.
-/

namespace CollatzPeriodicCenters

def denominator (n : Nat) := 9^n - 8^n

/-- The offset in the composite map obtained after reading the label word. -/
def center : List Nat → Nat
  | [] => 0
  | e :: es => 9^es.length * e + 8*center es

private theorem powers (n : Nat) : 8^n ≤ 9^n :=
  Nat.pow_le_pow_left (by decide) n

private theorem denominator_add (n : Nat) :
    denominator n + 8^n = 9^n := Nat.sub_add_cancel (powers n)

theorem denominator_pos (n : Nat) (h : n > 0) : denominator n > 0 := by
  have : 8^n < 9^n := (Nat.pow_lt_pow_iff_left (by omega : n ≠ 0)).mpr (by decide)
  unfold denominator; omega

theorem center_append (es : List Nat) (e : Nat) :
    center (es ++ [e]) = 9*center es + 8^es.length*e := by
  induction es with
  | nil => simp [center]
  | cons a es ih =>
    simp only [List.cons_append, center, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add, ih, Nat.pow_succ', Nat.mul_add]
    ac_rfl

/-- Rotating a word once updates the center exactly as required by its
leading branch. This holds for every choice word, including a singleton. -/
theorem rotate (e : Nat) (es : List Nat) :
    denominator (es.length+1)*e + 8*center (es++[e]) = 9*center (e::es) := by
  have balance := congrArg (· * e) (denominator_add (es.length+1))
  dsimp only at balance
  rw [Nat.add_mul, Nat.pow_succ' (n := es.length), Nat.pow_succ' (m := 9)] at balance
  rw [center_append, center, Nat.mul_add, Nat.mul_add]
  calc
    _ = (denominator (es.length+1)*e + (8*8^es.length)*e) + 9*(8*center es) := by ac_rfl
    _ = _ := by rw [balance]; ac_rfl

theorem center_le (es : List Nat) (bits : ∀ e ∈ es, e ≤ 1) :
    center es ≤ denominator es.length := by
  induction es with
  | nil => simp [center, denominator]
  | cons a es ih =>
    have ha := bits a (by simp)
    have smaller := ih (fun e h => bits e (by simp [h]))
    have bound := denominator_add es.length
    have next := denominator_add (es.length+1)
    rw [Nat.pow_succ' (m := 8), Nat.pow_succ' (m := 9)] at next
    simp only [center, List.length_cons]
    have component : 9^es.length*a ≤ 9^es.length := by
      simpa using Nat.mul_le_mul_left (9^es.length) ha
    omega

/-- Both sides of an end rule read the *same* input valuation register.
The branch emits three copies of bit `e` on the left (digit value `7e`)
and two copies of trit `2e` on the right (digit value `8e`). -/
theorem common_register (e : Nat) (es : List Nat)
    (bits : ∀ b ∈ e::es, b ≤ 1) :
    ∃ j ≤ denominator (es.length+1),
      8*j = center (e::es) + 7*(denominator (es.length+1)*e) ∧
      9*j = center (es++[e]) + 8*(denominator (es.length+1)*e) := by
  have shift := rotate e es
  have he := bits e (by simp)
  have bound := center_le (e::es) bits
  simp only [List.length_cons] at bound
  have mulBound : denominator (es.length+1)*e ≤ denominator (es.length+1) := by
    simpa using Nat.mul_le_mul_left (denominator (es.length+1)) he
  refine ⟨center (es++[e]) + denominator (es.length+1)*e - center (e::es), ?_, ?_, ?_⟩
    <;> omega

/-- The phase-dependent rank argument on the positive integers: one legal
update sends `D*x+C` to a value whose product with 8 is nine times larger. -/
theorem conjugacy (e : Nat) (es : List Nat) (x y : Nat) (step : 8*y=9*x+e) :
    8*(denominator (es.length+1)*y + center (es++[e])) =
    9*(denominator (es.length+1)*x + center (e::es)) := by
  let D := denominator (es.length+1)
  change 8*(D*y+_) = 9*(D*x+_)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 8 D, Nat.mul_left_comm 9 D,
    step, Nat.mul_add, Nat.add_assoc]
  exact congrArg (D*(9*x) + ·) (rotate e es)

end CollatzPeriodicCenters
