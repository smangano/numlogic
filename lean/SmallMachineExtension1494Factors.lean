import SmallMachineExtension1494

/-!
# A finite cover of length-m factors of scanner columns

As for `SmallMachine14247Suffix`, every suffix is reachable. Here we
prove this directly by following the bit that enters the suffix. A
prefix of m scanners is then obtained from an (m-1)-bit column with a
fresh A by feeding successive bits through those m scanners alone.
Newer scanners cannot change that prefix.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

/-- One new column feeds a bit through the old column and its final A. -/
private theorem with_start (w : List State) (b : Nat) :
    (feed 1494 (w ++ [0]) b).1 =
      (feed 1494 w b).1 ++ [next 1494 0 (low (feed 1494 w b).2)] := by
  induction w generalizing b with
  | nil => rfl
  | cons q w ih => simp only [List.cons_append, feed, ih]

private theorem succ_col (x n : Nat) :
    start 1494 x (n+1) = (feed 1494 (start 1494 x n ++ [0]) (x / 2^n % 2)).1 := by
  rw [with_start, start]

private theorem col_mod (x n : Nat) : start 1494 (x % 2^n) n = start 1494 x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : start 1494 (x % 2^(n+1)) n = start 1494 x n := by
      rw [← ih (x % 2^(n+1)), Nat.pow_succ, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _), ih]
    rw [succ_col, succ_col x, h, Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem col_length (x n : Nat) : (start 1494 x n).length = n := by
  have len (w : List State) (b : Nat) : (feed 1494 w b).1.length = w.length := by
    induction w generalizing b with
    | nil => rfl
    | cons q w ih => simp only [feed, List.length_cons, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_col, len, List.length_append, ih]; rfl

private theorem drop_feed (w : List State) (i : Nat) (b : Bit) :
    ∃ c : Bit, (feed 1494 w b.val).1.drop i = (feed 1494 (w.drop i) c.val).1 := by
  induction i generalizing w b with
  | zero => exact ⟨b, rfl⟩
  | succ i ih =>
    cases w with
    | nil => exact ⟨b, rfl⟩
    | cons q w =>
      let d := out 1494 q (low b.val)
      obtain ⟨c,h⟩ := ih w (low d)
      rw [show (low d).val = d from Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at h
      exact ⟨c,h⟩

/-- A suffix is again the column of a padded input at the shorter width. -/
theorem suffix_column (x i k : Nat) :
    ∃ a < 2^k, (start 1494 x (i+k)).drop i = start 1494 a k := by
  induction k with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    rw [Nat.add_zero, List.drop_eq_nil_of_le (Nat.le_of_eq (col_length x i))]
    rfl
  | succ k ih =>
    obtain ⟨a,ha,e⟩ := ih
    let b := low (x / 2^(i+k))
    obtain ⟨c, hc⟩ := drop_feed (start 1494 x (i+k) ++ [0]) i b
    rw [List.drop_append_of_le_length (by rw [col_length]; omega), e] at hc
    refine ⟨a + 2^k*c.val, ?_, ?_⟩
    · rw [Nat.pow_succ]
      rcases (by decide : ∀ c : Bit, c.val = 0 ∨ c.val = 1) c with h|h <;>
        rw [h] <;> omega
    · have old : start 1494 (a + 2^k*c.val) k = start 1494 a k := by
        rw [← col_mod (a + _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rw [Nat.add_succ, succ_col, succ_col _ k, old, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt c.isLt]
      exact hc

private theorem take_feed (w : List State) (m b : Nat) :
    (feed 1494 w b).1.take m = (feed 1494 (w.take m) b).1 := by
  induction m generalizing w b with
  | zero => rfl
  | succ m ih =>
    cases w with
    | nil => rfl
    | cons q w => simp only [feed, List.take_succ_cons, ih]

/-- Every m-letter factor of every column belongs to any family that
contains the initial windows and is closed under the two one-bit moves. -/
theorem factor_mem (R : List State → Prop) {m n i : Nat} (hm : 1 ≤ m) (hi : i + m ≤ n)
    (base : ∀ a, a < 2^(m-1) → R (start 1494 a (m-1) ++ [0]))
    (closed : ∀ w, R w → ∀ b : Bit, R (feed 1494 w b.val).1)
    (x : Nat) : R (((start 1494 x n).drop i).take m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_assoc]
  obtain ⟨a, ha, eq⟩ := suffix_column x i (m+k)
  rw [eq]
  clear eq hi ha
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero, List.take_of_length_le (Nat.le_of_eq (col_length a m))]
    cases m with
    | zero => omega
    | succ m =>
      rw [succ_col]
      have b := base (a % 2^m) (Nat.mod_lt _ (Nat.two_pow_pos _))
      simp only [Nat.succ_sub_one, col_mod] at b
      exact closed _ b (low (a / 2^m))
  | succ k ih =>
    rw [Nat.add_succ, succ_col, take_feed, List.take_append_of_le_length (by rw [col_length]; omega)]
    exact closed _ (ih a) (low (a / 2^(m+k)))

end SmallMachine1494.Extensions
