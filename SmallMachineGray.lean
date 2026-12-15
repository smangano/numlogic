import SmallMachineGrayRule
import SmallMachinePump

/-!
# Width barriers for table 29132

Let G be binary Gray encoding. At every power of two N ≥ 4, the
all-ones word of width N−1 reaches the single high bit 2^(N−1)
after N ticks. Another N ticks return to that high bit. Width can
increase only at an all-ones word, so these barriers suffice for all
finite starts, regardless of the orbit between barriers.
-/

namespace SmallMachineGray
open SmallMachineSlow SmallMachineBound SmallMachinePump

/-- Repeated Gray encoding with no table correction. -/
def gray (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => G (gray x t)

theorem gray_add (x t u : Nat) : gray x (t+u) = gray (gray x t) u := by
  induction u <;> simp_all [gray]

/-- G = I + R over the binary field, where R drops the low bit.
Squaring cancels the two middle terms. -/
theorem gray_pow (m x : Nat) : gray x (2^m) = x ^^^ (x / 2^(2^m)) := by
  induction m generalizing x with
  | zero => simp [gray,G]
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two, gray_add, ih, ih, Nat.xor_div_two_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.xor_assoc, ← Nat.xor_assoc (x / _),
      Nat.xor_self, Nat.zero_xor]

theorem gray_return {d : Nat} (m : Nat) (hd : d+1 = 2^m) :
    gray (2^d) (d+1) = 2^d := by
  rw [hd, gray_pow, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    Nat.xor_zero]

/-- Each Gray step moves the lowest one a single place down until
it reaches wire zero. -/
theorem gray_low (d t : Nat) (ht : t ≤ d) :
    gray (2^d) t % 2^(d-t+1) = 2^(d-t) := by
  induction t with
  | zero =>
    rw [gray, Nat.sub_zero, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  | succ t ih =>
    have h := ih (by omega)
    let r := d-(t+1)
    rw [show d-t = r+1 by unfold r; omega] at h
    change G (gray (2^d) t) % 2^(r+1) = 2^r
    have hlo : gray (2^d) t % 2^(r+1) = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ (r+1))), h,
        Nat.mod_self]
    have hhi : gray (2^d) t / 2 % 2^(r+1) = 2^r := by
      rw [← Nat.mod_mul_right_div_self, Nat.mul_comm, ← Nat.pow_succ, h,
        Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [G, Nat.xor_mod_two_pow, hlo, hhi, Nat.zero_xor]

theorem mask_high (r : Nat) : 2^r ^^^ M (r+1) = M r := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [M, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  rcases Nat.lt_trichotomy i r with h | h | h
  · simp [h, show r ≠ i by omega, show i < r+1 by omega]
  · subst i; simp
  · simp [show r ≠ i by omega, show ¬i < r by omega, show ¬i < r+1 by omega]

theorem mask_gray (r : Nat) : G (M (r+1)) ^^^ M (r+1) = M r := by
  rw [G, Nat.xor_comm (M (r+1)), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  unfold M
  rw [Nat.pow_succ]
  omega

/-- Starting from d ones, the mask loses exactly one wire per tick. -/
theorem mask_run (d t : Nat) (ht : t ≤ d+1) :
    run 29132 (M d) t = gray (2^d) t ^^^ M (d+1-t) := by
  induction t with
  | zero => rw [run,gray,Nat.sub_zero,mask_high]
  | succ t ih =>
    rw [run, ih (by omega), show d+1-t = d-t+1 by omega, show d+1-(t+1) = d-t by omega]
    have small : M (d-t+1) < 2^(d-t+1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have lowbits : (gray (2^d) t ^^^ M (d-t+1)) % 2^(d-t+1) = M (d-t) := by
      rw [Nat.xor_mod_two_pow, gray_low d t (by omega), Nat.mod_eq_of_lt small, mask_high]
    rw [tick_rule _ _ lowbits, gray]
    have linear (x y : Nat) : G (x ^^^ y) = G x ^^^ G y := by
      simp only [G, Nat.xor_div_two]
      ac_rfl
    rw [linear, Nat.xor_assoc, mask_gray]

theorem to_high {d : Nat} (m : Nat) (hd : d+1 = 2^m) :
    run 29132 (M d) (d+1) = 2^d := by
  rw [mask_run _ _ (Nat.le_refl _), Nat.sub_self, gray_return m hd]
  exact Nat.xor_zero _

private theorem gray_clear (d t l : Nat) (ht : t+l ≤ d) :
    gray (2^d) t % 2^l = 0 := by
  have div := Nat.pow_dvd_pow 2 (show l ≤ d-t by omega)
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show l ≤ d-t+1 by omega)),
    gray_low d t (by omega), Nat.mod_eq_zero_of_dvd div]

private theorem corrected (x y d : Nat) (h : (x ^^^ y) % 2^(d+1) = M d) :
    tick 29132 (x ^^^ y) = G x ^^^ (G y ^^^ M (d+1)) := by
  rw [tick_rule _ _ h, ← Nat.xor_assoc]
  simp only [G,Nat.xor_div_two]
  ac_rfl

private theorem high_first (d : Nat) (hd : 3 ≤ d) :
    run 29132 (2^d) 1 = gray (2^d) 1 ^^^ 1 := by
  have hz := gray_clear d 0 1 (by omega)
  rw [gray] at hz
  rw [run,run,tick_rule _ 0 hz]
  rfl

/-- Up to the final tick, the high-bit orbit differs from repeated
Gray encoding by a single bit at position one, starting on tick two. -/
theorem high_run (d t : Nat) (hd : 3 ≤ d) (lo : 2 ≤ t) (hi : t ≤ d) :
    run 29132 (2^d) t = gray (2^d) t ^^^ 2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 1
    · subst t
      rw [run, high_first _ hd, corrected _ _ 1]
      · rfl
      rw [Nat.xor_mod_two_pow, gray_clear d 1 2 (by omega)]
      rfl
    rw [run, ih (by omega) (by omega), corrected _ _ 0]
    · rfl
    rw [Nat.xor_mod_two_pow, gray_clear d t 1 (by omega)]
    rfl

/-- When the low one arrives, its neighbour is also one, since the
next uncorrected Gray word has both low wires clear. -/
private theorem gray_pair {d : Nat} (m : Nat) (hd : d+1 = 2^m) (large : 3 ≤ d) :
    gray (2^d) d % 4 = 3 := by
  have odd := gray_low d d (Nat.le_refl _)
  rw [Nat.sub_self] at odd
  change gray (2^d) d % 2 = 1 at odd
  have even : G (gray (2^d) d) % 2^1 = 0 := by
    change gray (2^d) (d+1) % 2^1 = 0
    rw [gray_return m hd]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
  rw [G, Nat.xor_mod_two_pow] at even
  change gray (2^d) d % 2 ^^^ (gray (2^d) d / 2 % 2) = 0 at even
  by_cases h : gray (2^d) d / 2 % 2 = 0
  · rw [odd,h,Nat.xor_zero] at even; contradiction
  omega

theorem high_returns {d : Nat} (m : Nat) (hd : d+1 = 2^m) (large : 3 ≤ d) :
    run 29132 (2^d) (d+1) = 2^d := by
  rw [run,high_run _ _ large (by omega) (Nat.le_refl _), corrected _ _ 1]
  · change gray (2^d) (d+1) ^^^ 0 = 2^d
    rw [gray_return m hd,Nat.xor_zero]
  rw [Nat.xor_mod_two_pow]
  change gray (2^d) d % 4 ^^^ 2 = 1
  rw [gray_pair m hd large]
  rfl

theorem barrier {d : Nat} (m : Nat) (hd : d+1 = 2^m) (large : 3 ≤ d)
    (x : Nat) (hx : x ≤ M d) :
    ∃ i j, i < j ∧ run 29132 x i = run 29132 x j := by
  by_cases hit : ∃ t, run 29132 x t = M d
  · obtain ⟨t,ht⟩ := hit
    have reach : run 29132 x (t+(d+1)) = 2^d := by
      rw [run_add,ht,to_high m hd]
    refine ⟨t+(d+1), t+(d+1)+(d+1), by omega, ?_⟩
    rw [run_add 29132 x (t+(d+1)),reach,high_returns m hd large]
  apply repeat_of_bounded
  refine ⟨M d,fun t => ?_⟩
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [run]
    exact tick_small _ _ (Nat.lt_of_le_of_ne ih (fun h => hit ⟨t,h⟩))

theorem cycles : Cycles 29132 := by
  refine ⟨hf, fun x => ?_⟩
  let m := x+3
  let d := 2^m-1
  have hm : x+3 < 2^m := Nat.lt_two_pow_self
  have hl : x < 2^d := Nat.lt_of_le_of_lt (by unfold d; omega) Nat.lt_two_pow_self
  exact barrier (d := d) m (by unfold d; omega) (by unfold d; omega) x
    (by unfold M; omega)

/-- For powers of two at least eight, the displayed return is the
first one. In particular the finite cycles have unbounded periods. -/
theorem high_first_return {d : Nat} (m : Nat) (hd : d+1 = 2^m) (large : 7 ≤ d)
    (t : Nat) (lo : 0 < t) (hi : t < d+1) : run 29132 (2^d) t ≠ 2^d := by
  have clear (l : Nat) (hl : l ≤ d) : 2^d % 2^l = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hl)
  intro eq
  by_cases h : t = 1
  · subst t
    rw [high_first d (by omega)] at eq
    have e := congrArg (fun x => x % 2^1) eq
    dsimp only at e
    rw [Nat.xor_mod_two_pow, gray_clear _ _ _ (by omega), clear _ (by omega)] at e
    contradiction
  rw [high_run d t (by omega) (by omega) (by omega)] at eq
  have val : gray (2^d) t = 2^d ^^^ 2 := by
    have e := congrArg (fun x => x ^^^ 2) eq
    dsimp only at e
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
    exact e
  have same := gray_low d t (by omega)
  rw [val, Nat.xor_mod_two_pow, clear _ (by omega), Nat.zero_xor] at same
  have near : d-t = 1 := by
    by_cases zero : d-t = 0
    · rw [zero] at same; contradiction
    by_cases one : d-t = 1
    · exact one
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d-t by omega)
    have := Nat.mod_le 2 (2^(d-t+1))
    omega
  have back := gray_return m hd
  rw [show d+1 = t+2 by omega, gray_add, val] at back
  have two : gray (2^d ^^^ 2) 2 = (2^d ^^^ 2) ^^^ ((2^d ^^^ 2) / 2^2) :=
    gray_pow 1 _
  rw [two, Nat.xor_div_two_pow] at back
  have e := congrArg (fun x => x % 2^2) back
  dsimp only at e
  have z : 2^d / 2^2 % 2^2 = 0 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, clear _ (by omega)]
  simp only [Nat.xor_mod_two_pow, z, clear 2 (by omega)] at e
  contradiction

private theorem gray_bounded (d t : Nat) : gray (2^d) t < 2^(d+1) := by
  induction t with
  | zero => exact Nat.pow_lt_pow_right (by decide) (by omega)
  | succ t ih =>
    rw [gray,G]
    exact Nat.xor_lt_two_pow ih (by omega)

private theorem high_bounded {d : Nat} (m : Nat) (hd : d+1 = 2^m)
    (large : 3 ≤ d) (t : Nat) : run 29132 (2^d) t < 2^(d+1) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t ≤ d
    · have big := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < d+1 by omega)
      by_cases zero : t = 0
      · subst t; exact gray_bounded d 0
      by_cases one : t = 1
      · rw [one,high_first _ large]
        exact Nat.xor_lt_two_pow (gray_bounded _ _) (by omega)
      rw [high_run _ _ large (by omega) h]
      exact Nat.xor_lt_two_pow (gray_bounded _ _) big
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ t by omega)
    rw [e,run_add,high_returns m hd large]
    exact ih _ (by omega)

theorem barrier_bound {d : Nat} (m : Nat) (hd : d+1 = 2^m) (large : 3 ≤ d)
    (x t : Nat) (hx : x ≤ M d) : run 29132 x t < 2^(d+1) := by
  induction t generalizing x with
  | zero =>
    rw [run,Nat.pow_succ]
    unfold M at hx
    have := Nat.two_pow_pos d
    omega
  | succ t ih =>
    by_cases e : x = M d
    · subst x
      by_cases early : t+1 ≤ d+1
      · rw [mask_run _ _ early]
        apply Nat.xor_lt_two_pow (gray_bounded _ _)
        unfold M
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1-(t+1) ≤ d+1 by omega)
        have := Nat.two_pow_pos (d+1)
        omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ t+1 by omega)
      rw [hu,run_add,to_high m hd]
      exact high_bounded m hd large u
    rw [Nat.add_comm,run_add]
    exact ih _ (tick_small x d (Nat.lt_of_le_of_ne hx e))

private theorem next_power (n : Nat) (hn : 2 ≤ n) :
    ∃ m d : Nat, d+1 = 2^m ∧ 3 ≤ d ∧ n ≤ d ∧ d+1 ≤ 2*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 1
    · subst n; exact ⟨2,3,by decide⟩
    obtain ⟨m,d,hd,large,le,small⟩ := ih (by omega)
    by_cases eq : n = d
    · exact ⟨m+1,2*d+1,by rw [Nat.pow_succ,← hd]; omega,by omega⟩
    exact ⟨m,d,hd,large,by omega⟩

/-- Any input fitting in n bits, n ≥ 1, stays within 2n bits at every tick. -/
theorem width_bound (n x t : Nat) (hn : 1 ≤ n) (hx : x < 2^n) :
    run 29132 x t < 2^(2*n) := by
  by_cases one : n = 1
  · subst n
    have tiny : run 29132 x t ≤ 2 := by
      induction t with
      | zero => rw [run]; omega
      | succ t ih =>
        rw [run]
        rcases (show run 29132 x t = 0 ∨ run 29132 x t = 1 ∨ run 29132 x t = 2 by omega)
          with e | e | e <;> rw [e] <;> decide +kernel
    omega
  obtain ⟨m,d,hd,large,le,small⟩ := next_power n (by omega)
  have hxd := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) le)
  exact Nat.lt_of_lt_of_le (barrier_bound m hd large x t (by unfold M; omega))
    (Nat.pow_le_pow_right (by decide) small)

end SmallMachineGray
