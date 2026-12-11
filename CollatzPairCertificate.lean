import CollatzPairGap

/-!
# A three-comparison certificate for the aligned family

The search for the polynomials is outside the proof. All comparisons,
including the joint signed error estimate, use kernel arithmetic.
-/

namespace CollatzPairCertificate

open CollatzBalancedPairs CollatzPairGap

/-- Each list represents a difference of two seven-term sums. -/
def p : List Int :=
  [2,0,0,0,0,1,0,0,0,0,0,-1,1,0,0,0,-1,0,0,0,0,0,0,-1,0,-1,0,0,-1,0,0,0,1,1,-1,-1,0,0,1]

def q : List Int :=
  [-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,1,1,-1,0,0,0,0,-2,0,0,-1,0,-1,1,1,0,0,0]

def r : List Int :=
  [-1,0,0,0,0,0,0,0,0,0,-1,0,0,0,-2,1,0,0,2,-1,0,0,0,0,0,0,1,1,0,0,0,1,-1,1,0,0,0,0,-1]

/-- Taking the linear combination *before* bounding its rounding error
is essential. Independent bounds for the three errors lose too much. -/
def mix : List Int → List Int → List Int → List Int
  | x::xs, y::ys, z::zs => (3*x + 2*y + 3*z) :: mix xs ys zs
  | _, _, _ => []

private theorem mix_form (a b c : List Int) (w : Nat → Nat) (i : Nat)
    (ab : a.length = b.length) (ac : a.length = c.length) :
    form (mix a b c) w i = 3*form a w i + 2*form b w i + 3*form c w i := by
  induction a generalizing b c i with
  | nil =>
    have hb : b = [] := by simpa using ab.symm
    have hc : c = [] := by simpa using ac.symm
    subst b; subst c
    simp [mix, form]
  | cons x a ih =>
    cases b with
    | nil => simp at ab
    | cons y b =>
      cases c with
      | nil => simp at ac
      | cons z c =>
        simp only [List.length_cons, Nat.succ.injEq] at ab ac
        rw [mix, form, form, form, form, ih b c (i+1) ab ac]
        simp only [Int.add_mul, Int.mul_assoc]
        omega

def joint := mix p q r

def test (a : List Int) : Prop :=
  a.length = 39 ∧ posMass a = 7 ∧ 0 < num a ∧
    0 < num a * 6718419856558 + lower a

instance (a : List Int) : Decidable (test a) := by unfold test; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem arithmetic :
    test p ∧ test q ∧ test r ∧ joint.length = 39 ∧
    num joint = 848809085769013835460608 ∧
    upper joint = 690772384075390565139568106019749888 ∧
    (8:Int)^joint.length = 166153499473114484112975882535043072 := by
  decide +kernel

variable {w e : Nat → Nat} {n : Nat}

private theorem strict (h : Path w e n) (a : List Int) (ok : test a)
    (t : Nat) (room : t+39 ≤ n) (big : 6718419856558 ≤ w t) :
    1 ≤ form a w 0 := by
  obtain ⟨len, mass, pos, arith⟩ := ok
  have mul := Int.mul_le_mul_of_nonneg_left
    (show (6718419856558:Int) ≤ w t by omega) (Int.le_of_lt pos)
  have g := gap_at h a 0 t (by omega) (by
    rw [Nat.zero_add, mass, Int.sub_self, Int.mul_zero]
    omega)
  omega

/-- A dichotomy at any cut with enough room for the comparisons.
It is impossible to get from a small start to the indicated height
while still admitting all the comparison windows. -/
theorem seed_of_height (h : Path w e n) (t : Nat) (room : t+39 ≤ n)
    (big : 6718419856558 ≤ w t) : 752178107438 ≤ w 0 := by
  obtain ⟨hp,hq,hr,len,coeff,err,den⟩ := arithmetic
  have a := strict h p hp t room big
  have b := strict h q hq t room big
  have c := strict h r hr t room big
  have add : form joint w 0 = 3*form p w 0 + 2*form q w 0 + 3*form r w 0 :=
    mix_form p q r w 0 (by decide) (by decide)
  have up := (bounds h joint 0 (by omega)).2
  rw [coeff, err, den] at up
  omega

/-- A finite obstruction. No infinite continuation is assumed. -/
theorem seed_bound (h : Path w e n) (long : 281 ≤ n) : 752178107438 ≤ w 0 := by
  apply seed_of_height h 242 (by omega)
  have lo := (h.growth 0 242 (by omega)).1
  have start := h.start
  rw [Nat.zero_add] at lo
  have hit : 8^242 * 6718419856558 ≤ 9^242 * 3 := by decide +kernel
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans hit (Nat.le_trans (Nat.mul_le_mul_left _ start) lo))
    (Nat.pow_pos (by decide))

/-- In the original odd coordinate the bound holds for every actual
trace with at least 281 consecutive aligned pairs. -/
theorem odd_seed {y a : Nat → Nat}
    (tr : CollatzTernaryHistory.Trace false y a (2*n))
    (al : Aligned a e n) (long : 281 ≤ n) : 1504356214871 ≤ y 0 := by
  have := seed_bound (of_trace tr al) long
  simp only [Nat.mul_zero] at this
  omega

end CollatzPairCertificate
