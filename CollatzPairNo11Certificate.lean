import CollatzPairNo11Order

/-! # A stronger finite seed bound when adjacent one labels are excluded -/

namespace CollatzPairNo11Certificate

open CollatzBalancedPairs CollatzPairNo11 CollatzPairGap CollatzPairCertificate CollatzPairNo11Order

/-- Coefficients of the exact propagated error in the digit variables. -/
def errorCoeffs : List Int → List Int
  | [] => []
  | _ :: p => num p :: (errorCoeffs p).map (8 * ·)

private theorem error_length (p : List Int) : (errorCoeffs p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [errorCoeffs, ih]

private theorem scale_form (q : List Int) (f : Nat → Nat) (t : Nat) :
    form (q.map (8 * ·)) f t = 8 * form q f t := by
  induction q generalizing t with
  | nil => simp [form]
  | cons a q ih => simp [form, ih, Int.mul_add, Int.mul_assoc]

theorem exact_error {w e : Nat → Nat} {n : Nat} (h : Path w e n)
    (p : List Int) (t : Nat) (room : t+p.length ≤ n) :
    8^p.length * form p w t =
      num p * (w t : Int) + form (errorCoeffs p) e t := by
  induction p generalizing t with
  | nil => simp [form, num, errorCoeffs]
  | cons c p ih =>
    rw [List.length_cons] at room
    have tail := ih (t+1) (by omega)
    have eq : 8 * (w (t+1) : Int) = 9 * (w t : Int) + e t := by
      have := h.link t (by omega)
      omega
    have rel := congrArg (fun x => num p * x) eq
    dsimp only at rel
    rw [Int.mul_add, Int.mul_left_comm _ 8, Int.mul_left_comm _ 9] at rel
    rw [List.length_cons, errorCoeffs, form, form, scale_form, num,
      Int.mul_add, Int.add_mul, Int.add_assoc, Int.mul_assoc]
    have hmul := congrArg (fun x : Int => 8*x) tail
    dsimp only at hmul
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.pow_succ' (e := p.length),
      ← Int.mul_assoc] at hmul
    rw [Int.mul_assoc 8 (num p)] at hmul
    rw [Int.mul_assoc 9 (num p)]
    omega

private theorem joint_form (w : Nat → Nat) :
    form joint w 0 = 3 * form p w 0 + 2 * form q w 0 + 3 * form r w 0 := by
  simp only [joint, mix, p, q, r, form]
  omega

private def good (p : List Int) : Prop :=
  p.length = 39 ∧ 0 < num p ∧
  (8:Int)^p.length * (7-(weights p).1) < num p * 9496346157336 + lower p
private instance (p : List Int) : Decidable (good p) := by unfold good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem arithmetic :
    good p ∧ good q ∧ good r ∧ joint.length = 39 ∧
    num joint = 848809085769013835460608 ∧
    (weights (errorCoeffs joint)).1 = 473135231384236300428252141277937664 ∧
    (8:Int)^joint.length = 166153499473114484112975882535043072 := by
  decide +kernel

/-- Every 281-pair no11 window has this lower bound, even if its next pair fails. -/
theorem seed_bound_no11 {w e : Nat → Nat} {n : Nat} (h : Path w e n) (no : NoAdjacent e n)
    (long : 281 ≤ n) : 3357568628635 ≤ w 0 := by
  have early := seed_bound h long
  have gr := (h.growth 0 22 (by omega)).1
  have hit : 8^22 * 9496346157336 ≤ 9^22 * 752178107438 := by decide +kernel
  have big : 9496346157336 ≤ w 22 := Nat.le_of_mul_le_mul_left
    (Nat.le_trans hit (Nat.le_trans (Nat.mul_le_mul_left _ early) gr)) (Nat.pow_pos (by decide))
  obtain ⟨hp,hq,hr,len,coeff,err,den⟩ := arithmetic
  have strict (a : List Int) (ok : good a) : 8 ≤ form a w 0 + (weights a).1 := by
    obtain ⟨al,pos,ineq⟩ := ok
    have mul := Int.mul_le_mul_of_nonneg_left
      (show (9496346157336:Int) ≤ w 22 by omega) (Int.le_of_lt pos)
    apply gap_at_no11 h no a 0 22 (by omega)
    rw [Nat.zero_add]
    omega
  have hp' := strict p hp
  have hq' := strict q hq
  have hr' := strict r hr
  obtain ⟨wp,wq,wr⟩ := certificate_weights
  have jf := joint_form w
  have ex := exact_error h joint 0 (by omega)
  have hi := (digit_bounds h no (errorCoeffs joint) 0 (by rw [error_length]; omega)).1
  rw [den, coeff] at ex
  rw [err] at hi
  omega

theorem odd_seed_no11 {y a e : Nat → Nat} {n : Nat}
    (tr : CollatzTernaryHistory.Trace false y a (2*n))
    (al : Aligned a e n) (no : NoAdjacent e n) (long : 281 ≤ n) :
    6715137257265 ≤ y 0 := by
  have := seed_bound_no11 (of_trace tr al) no long
  simp only [Nat.mul_zero] at this
  omega

end CollatzPairNo11Certificate
