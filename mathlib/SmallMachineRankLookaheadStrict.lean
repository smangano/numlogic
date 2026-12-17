import SmallMachineRankLookahead
import SmallMachineRankHigh

/-!
# A comparison outside the low-aligned finite-state class

The ordering of the two seeds (2^b−1)·2^a and 2^a−1 tests whether a ≤ b
for arbitrary positive lengths. Their paired columns have two runs, of
length a and b. A finite reader cannot compare these lengths.
-/
namespace SmallMachineRank.Entropy.Lookahead

open SmallMachineRegular SmallMachineFiveArithmetic SmallMachineU.EnvelopeLower

private theorem halvings (m : ℕ) {a t : ℕ} (h : t ≤ a) :
    Nat.repeat (rule false) t (m*2^a) = m*2^(a-t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.repeat,ih (by omega),show a-t = a-(t+1)+1 by omega,
        Nat.pow_succ,← Nat.mul_assoc,rule,if_pos (by omega)]
    omega

private theorem rise {b t : ℕ} (h : t ≤ b) :
    2^b-1 ≤ Nat.repeat (rule false) t (2^b-1) := by
  have eq := High.run (show 0 < 1 by decide) h
  rw [Nat.one_mul,Nat.mul_one] at eq
  rw [eq]
  apply Nat.sub_le_sub_right
  calc
    _ = 2^t*2^(b-t) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

/-- The a initial halvings give a strict decrease to the first
minimum. The following b odd ticks stay above that minimum. -/
theorem rank_shifted (a b : ℕ) (hb : 0 < b) :
    rank ((2^b-1)*2^a) = (2^b-1,a) := by
  let m := 2^b-1
  have pos : 0 < m := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hb.ne')
  have size : width (m*2^a) = b+a := by
    have w := width_plus pos (Nat.two_pow_pos a)
    rw [Nat.add_zero,show width m = b from SmallMachineU.mersenne_width_input b] at w
    exact w
  have at_a : Nat.repeat (rule false) a (m*2^a) = m := by
    rw [halvings m le_rfl,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  have first (t : ℕ) (ht : t ≤ b+a) :
      m ≤ Nat.repeat (rule false) t (m*2^a) ∧
      (Nat.repeat (rule false) t (m*2^a) = m → a ≤ t) := by
    by_cases early : t < a
    · rw [halvings m early.le]
      have step := Nat.mul_lt_mul_of_pos_left
        (Nat.one_lt_two_pow (show a-t ≠ 0 by omega)) pos
      rw [Nat.mul_one] at step
      omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    rw [repeat_add,at_a]
    exact ⟨rise (b:=b) (by omega),by omega⟩
  obtain ⟨bound,hit,best⟩ := rank_spec (m*2^a)
  rw [size] at bound best
  have lo := first _ bound
  rw [hit] at lo
  have hi := best a (by omega)
  rw [at_a] at hi
  change rank (m*2^a) = (m,a)
  exact Prod.ext (show (rank (m*2^a)).1 = m by omega)
    (show (rank (m*2^a)).2 = a by omega)

theorem compares_lengths {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    R ((2^b-1)*2^a) (2^a-1) ↔ a ≤ b := by
  have first := rank_shifted 0 a ha
  rw [Nat.pow_zero,Nat.mul_one] at first
  rw [R,Prod.lex_def,first,rank_shifted a b hb]
  simp only
  have := Nat.pow_le_pow_iff_right (a:=2) (n:=a) (m:=b) (by decide)
  have := Nat.two_pow_pos a
  have := Nat.two_pow_pos b
  omega

private theorem zeros (a : ℕ) : low_columns 0 a = List.replicate a false := by
  induction a with
  | zero => simp [low_columns]
  | succ a ih => rw [low_columns_next (Nat.two_pow_pos a),ih,List.replicate_succ']

private theorem ones (a : ℕ) : bits (2^a-1) = List.replicate a true := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    cases a with
    | zero => decide +kernel
    | succ a =>
      have m : 0 < 2^(a+1)-1 :=
        Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
      have eq : 2^(a+1+1)-1 = (2^(a+1)-1)*2^1+1 := by
        rw [Nat.pow_succ 2 (a+1),Nat.pow_one]
        omega
      rw [eq,bits_plus m (by decide),ih,List.replicate_succ (n:=a+1)]
      rfl

/-- Every putative reader reaches the same state on q copies and on
some j > q copies of the first column. Appending q remaining columns
forces the same answer to q ≤ q and j ≤ q. -/
theorem not_regular : ¬ Regular R := by
  rintro ⟨q,D,ok⟩
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt
  let f := fun i => scan D D.init (List.replicate i false) (List.replicate i true)
  let g := fun s => D.step s (some false) (some true)
  have step (i : ℕ) : f (i+1) = g (f i) := by
    unfold f
    rw [List.replicate_succ',List.replicate_succ',scan_append _ _ _ _ _ _ (by simp)]
    rfl
  obtain ⟨j,_,big,same⟩ := unary_many f g step (q+1)
  have read (a : ℕ) (ha : 0 < a) :
      D.final (scan D (f a) (bits (2^q-1)) []) ↔ a ≤ q := by
    have m : 0 < 2^q-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hq.ne')
    have bit : bits ((2^q-1)*2^a) = List.replicate a false ++ bits (2^q-1) := by
      have e := bits_plus m (Nat.two_pow_pos a)
      rwa [Nat.add_zero,zeros] at e
    have t := (ok _ _ (Nat.mul_pos m (Nat.two_pow_pos a))
      (Nat.sub_pos_of_lt (Nat.one_lt_two_pow ha.ne'))).trans (compares_lengths ha hq)
    unfold DFA.Accepts at t
    rw [bit,ones a,← List.append_nil (List.replicate a true),
        scan_append _ _ _ _ _ _ (by simp)] at t
    exact t
  have h := read j (by omega)
  rw [same] at h
  exact Nat.not_le_of_lt big (h.mp ((read q hq).mpr le_rfl))

end SmallMachineRank.Entropy.Lookahead
