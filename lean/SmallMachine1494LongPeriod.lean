import SmallMachine1494QPrice

/-!
# A successful period on arbitrarily long real words of 1494

Claude's family from `claude/review/checks/q-prices/verify.py` is 13576
shifted left by n bits. For n ≥ 21 its first 21 column letters are fixed.
They suffice for the full period guard, independently of the rest of
the word. The number of successful periods asserted here is one.
-/

namespace SmallMachine1494QPrice
open SmallMachineSlow SmallMachine1494Stay SmallMachine1494Psi
open SmallMachineGrowth SmallMachine1494Top

private def fixed : List State :=
  [2,0,2,0,0,0,0,0,0,0,2,0,2,1,0,0,0,0,0,0]

private theorem fixed_period : Period fixed :=
  period_of_check _ (by decide +kernel)

private theorem blank_feed (n : Nat) :
    feed 1494 (List.replicate n 0) 0 = (List.replicate n 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, feed, show out 1494 0 (low 0) = 0 by rfl, ih]
    rfl

private theorem blanks (b n : Nat) :
    start 1494 (b*2^n) n = List.replicate n 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ', ← Nat.mul_assoc, start, ih, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.mul_mod_left, blank_feed, List.replicate_succ']
    simp only [show next 1494 0 (low 0) = 0 by decide +kernel]

private theorem feed_take (w : List State) (b t : Nat) :
    (feed 1494 w b).1.take t = (feed 1494 (w.take t) b).1 := by
  induction w generalizing b t with
  | nil => simp [feed]
  | cons q w ih =>
    cases t with
    | zero => rw [List.take_zero, List.take_zero]; rfl
    | succ t => simp only [feed, List.take_succ_cons, ih]

private theorem feed_length (w : List State) (b : Nat) :
    (feed 1494 w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [feed, List.length_cons, ih]

private theorem same_prefix (b n d k : Nat) (h : k ≤ n) :
    (start 1494 (b*2^n) (n+d)).take k = (start 1494 (b*2^k) (k+d)).take k := by
  have bit (m i : Nat) : b * 2^m / 2^(m+i) = b / 2^i := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  induction d with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, blanks, blanks, List.take_replicate, List.take_replicate,
      Nat.min_eq_left h, Nat.min_self]
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, start, start, bit, bit,
      List.take_append_of_le_length (by rw [feed_length, length_start]; omega),
      List.take_append_of_le_length (by rw [feed_length, length_start]; omega),
      feed_take, feed_take, ih]

theorem shifted_width (n : Nat) : width (13576*2^n) = n+14 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, width_step (Nat.ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by decide))),
      Nat.mul_div_cancel _ (by decide), ih]

private theorem fixed_prefix :
    (start 1494 (13576*2^21) (21+14)).take 21 = 0 :: fixed := by decide +kernel

/-- The guard through tick 20 sees only the prefix. At each future column
the earlier row has simply been divided by a power of two. -/
theorem wordStay_of_take {w v : List State} {T : Nat}
    (hw : T ≤ w.length + 1) (hv : T ≤ v.length + 1)
    (eq : (0 :: w).take T = (0 :: v).take T) (stay : WordStay v T) :
    WordStay w T := by
  intro t ht k
  rw [← stay t ht k, Clear, Clear]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have e := congrArg (List.take j) eq
  rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at e
  rw [stack_take_raws _ _ _ (by rw [List.length_cons]; omega),
      stack_take_raws _ _ _ (by rw [List.length_cons]; omega), e]

private theorem lift_period (col : List State)
    (valid : SmallMachine1494Gap.Valid none col) (pre : col.take 21 = 0 :: fixed) :
    ∃ w, col = 0 :: w ∧ Period w := by
  obtain ⟨w, eq⟩ : ∃ w, col = 0 :: w := by
    cases hc : col with
    | nil => rw [hc] at pre; contradiction
    | cons q w =>
      rw [hc, List.take_succ_cons] at pre
      exact ⟨w, by rw [(List.cons.inj pre).1]⟩
  have len := congrArg List.length pre
  simp only [eq, List.length_take, List.length_cons, show fixed.length = 20 by rfl] at len
  rw [eq] at pre valid
  have head : w.head? = some 2 := by
    have e := congrArg (fun v => (v.drop 1).head?) pre
    cases w <;> simp [fixed] at e ⊢ <;> exact e
  refine ⟨w,eq,⟨Or.inr head,valid.2⟩,wordStay_of_take (v := fixed) (by omega) (by decide) ?_ fixed_period.2⟩
  have e := congrArg (List.take 20) pre
  rwa [List.take_take, show min 20 21 = 20 by rfl] at e

private theorem lift_column (x m : Nat) (pre : (start 1494 x m ++ [0]).take 21 = 0 :: fixed) :
    ∃ w, start 1494 x m ++ [0] = 0 :: w ∧ w.length = m ∧ Period w := by
  obtain ⟨w, eq, p⟩ := lift_period _ (SmallMachine1494Gap.valid_column x m) pre
  have len := congrArg List.length eq
  simp only [List.length_append, length_start, List.length_cons, List.length_nil] at len
  exact ⟨w,eq,by omega,p⟩

/-- This is the actual column of the given input at its own width.
The initial A accounts for tick zero and the final A is appended. -/
theorem real_period (n : Nat) (h : 21 ≤ n) :
    ∃ w, start 1494 (13576*2^n) (width (13576*2^n)) ++ [0] = 0 :: w ∧
      w.length = n+14 ∧ Period w := by
  rw [shifted_width]
  let col := start 1494 (13576*2^n) (n+14) ++ [0]
  have pre : col.take 21 = 0 :: fixed := by
    unfold col
    rw [List.take_append_of_le_length (by rw [length_start]; omega),
      same_prefix _ _ _ _ h, fixed_prefix]
  exact lift_column _ _ pre

/-- The corresponding rows of real inputs actually follow Q through tick 20. -/
theorem real_follows (n : Nat) (h : 21 ≤ n) : Follows (13576*2^n) 20 := by
  obtain ⟨w, eq, _, p⟩ := real_period n h
  apply (follows_iff _ _).mpr
  intro t ht k
  have hx : 13576*2^n < 2^(width (13576*2^n)) := width_le_iff.mp (Nat.le_refl _)
  rw [← real_clear hx t k (by rw [shifted_width]; omega), eq]
  exact p.2 t ht k

/-- A successful period can start beyond any given length. -/
theorem long_period (n : Nat) : ∃ w, Period w ∧ n ≤ w.length := by
  obtain ⟨w, _, len, p⟩ := real_period (n+21) (by omega)
  exact ⟨w,p,by omega⟩

end SmallMachine1494QPrice
