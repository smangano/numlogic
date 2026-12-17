import SmallMachineRankParity
import SmallMachineRankFlank

/-!
# Keeping a parity surplus through an arbitrary completion

The shadow reaches one, so the long fixed block eventually supplies
only odd ticks. A chosen middle word pays its own cost at each prefix.
The initial surplus covers the uncontrolled ticks between the two blocks
and beyond the word, even when they are all halvings.
-/
namespace SmallMachineRank.Entropy
open SmallMachineFiveArithmetic Low

theorem parity_take (x : ℕ) {t n : ℕ} (le : t ≤ n) :
    (parity x n).take t = parity x t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [parity_append,List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

theorem tailOdds_mono (x : ℕ) {t n : ℕ} (le : t ≤ n) :
    tailOdds x t ≤ tailOdds x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← parity_count,← parity_count,parity_append,List.count_append]
  exact Nat.le_add_right _ _

/-- Before the lift ends the two inputs have the same parity. -/
theorem shadow_count {H c V t : ℕ} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^V) (le : t ≤ V) : tailOdds (H*2^V-c) t = odds c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := lift_shadow_sum hH hc small (show t ≤ V by omega)
    rw [show V-t = V-t.succ+1 by omega,Nat.pow_succ,← Nat.mul_assoc] at e
    rw [tailOdds,odds,ih (by omega)]
    omega

private theorem initial_gain {H c V t h : ℕ} (hH : 0 < H) (hc : 0 < c)
    (small : c < 2^V) (hit : mag c h = 1) (early : 32*(h+1) ≤ t)
    (le : t ≤ V) : 2^(t+t/4) ≤ 3^tailOdds (H*2^V-c) t := by
  rw [shadow_count hH hc small le,(shadow_stays_one hit (by omega : h ≤ t)).2]
  let j := (t-h)/2
  calc
    _ ≤ 2^(3*j) := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
    _ ≤ 3^(2*j) := by
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold j; omega)

/-- A parity prefix paying its own cost supplies this many additional
odd ticks. The bits after the prescribed word are unrestricted. -/
private theorem middle_count {x X a V N t i : ℕ} {w : List Bool}
    (par : parity x N = parity X a ++ w) (va : V ≤ a) (vt : V ≤ t)
    (atime : i ≤ t-a) (len : i ≤ w.length) :
    tailOdds X V + (w.take i).count true ≤ tailOdds x t := by
  have eq := congrArg List.length par
  rw [List.length_append,parity_length,parity_length] at eq
  by_cases le : a ≤ t
  · have parts := congrArg (List.take (a+i)) par
    rw [parity_take x (by omega : a+i ≤ N),List.take_append,
        List.take_of_length_le (by simp),parity_length,Nat.add_sub_cancel_left] at parts
    apply le_trans _ (tailOdds_mono x (by omega : a+i ≤ t))
    rw [← parity_count x,parts,List.count_append,parity_count]
    exact Nat.add_le_add_right (tailOdds_mono X va) _
  · have parts := congrArg (List.take V) par
    rw [parity_take x (by omega : V ≤ N),
        List.take_append_of_le_length (by rwa [parity_length]),parity_take X va] at parts
    apply le_trans _ (tailOdds_mono x vt)
    rw [← parity_count,← parity_count,parts,show i = 0 by omega]
    simp

/-- The initial surplus is uniform over all seeds with the indicated
parity prefix, including every choice of the high input bits. -/
theorem gain {x X a V N c h B L t₀ t : ℕ} {u w : List Bool}
    (start : X = (value u+1)*2^V-c) (split : a = V+u.length) (hit : mag c h = 1)
    (hh : h ≤ B) (hu : u.length ≤ B) (hc : 0 < c) (small : c < 2^V)
    (le : a ≤ N) (par : parity x N = parity X a ++ w)
    (rise : ∀ i ≤ w.length, 2^i ≤ 3^((w.take i).count true))
    (early : 32*(B+1) ≤ t₀) (room : 16*(L+B+t₀+1) ≤ V)
    (lo : t₀ ≤ t) (hi : t ≤ N+L+B+2*t₀) :
    2^(t+min L (t/4)) ≤ 3^tailOdds x t := by
  have first (j : ℕ) (startTime : t₀ ≤ j) (stop : j ≤ V) :
      2^(j+j/4) ≤ 3^tailOdds X j := by
    rw [start]
    exact initial_gain (by omega) hc small hit (by omega) stop
  by_cases short : t ≤ V
  · have parts := congrArg (List.take t) par
    rw [parity_take x (by omega : t ≤ N),
        List.take_append_of_le_length (by rw [parity_length]; omega),
        parity_take X (by omega)] at parts
    rw [← parity_count,parts,parity_count]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (first t lo short)
  have eq := congrArg List.length par
  rw [List.length_append,parity_length,parity_length] at eq
  let i := min (t-a) w.length
  have ii := min_le_right (t-a) w.length
  have more := middle_count par (by omega : V ≤ a) (by omega : V ≤ t)
    (min_le_left _ _) ii
  calc
    _ ≤ 2^(V+V/4+i) := Nat.pow_le_pow_right (by decide) (by unfold i; omega)
    _ ≤ 3^(tailOdds X V + (w.take i).count true) := by
      rw [Nat.pow_add,Nat.pow_add 3]
      exact Nat.mul_le_mul (first V (by omega) (le_refl _)) (rise i ii)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) more

end SmallMachineRank.Entropy
