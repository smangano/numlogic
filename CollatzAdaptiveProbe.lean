import CollatzTiltedSparse

/-!
# Probing a surviving parameter prefix

If two live prefixes have different odd counts, append enough even
decisions to bring the smaller score down to the return line. On the
same parameter continuation the larger score is still strictly positive,
even if every new decision there is even too.
-/

namespace CollatzAdaptiveProbe

open CollatzDescent CollatzRunDescent CollatzTiltedFamily CollatzTiltedSparse

def Live (t k : Nat) := ¬ ByTime k (t+2)

/-- Agree on every common extension by at most h more parameter bits. -/
def Agree (t k l h : Nat) :=
  ∀ n q : Nat, n ≤ h → (Live (t+n) (k+2^t*q) ↔ Live (t+n) (l+2^t*q))

/-- Higher parameter digits preserve each of the existing prefix counts. -/
theorem counts_lift (t k q j : Nat) (le : j ≤ t+2) :
    oddCount (seed (k+2^t*q)) j = oddCount (seed k) j := by
  obtain ⟨p, lift⟩ := seed_shift k t q
  have factor : 2^(t+2) * p = 2^j * (2^(t+2-j) * p) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]
  rw [lift, factor, oddCount_add_pow_mul]

/-- The next parameter bit switches the next parity decision. -/
theorem flip (t k : Nat) :
    iterate (seed (k+2^t)) (t+2) % 2 ≠ iterate (seed k) (t+2) % 2 := by
  obtain ⟨p, lift⟩ := seed_lift k t
  have odd : (3^oddCount (seed k) (t+2) * (2*p+1)) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, show 3%2 = 1 by decide, Nat.one_pow]
    omega
  rw [lift, iterate_add_pow_mul, Nat.add_mod _ _ 2, odd]
  omega

/-- Choose n new digits so that the following n inputs are all even. -/
theorem even_extension (t k n : Nat) :
    ∃ q < 2^n, oddCount (seed (k+2^t*q)) (t+n+2) = oddCount (seed k) (t+2) := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨q, small, count⟩ := ih
    rw [Nat.pow_succ 2 n, show t+(n+1)+2 = t+n+2+1 by omega]
    by_cases even : iterate (seed (k+2^t*q)) (t+n+2) % 2 = 0
    · refine ⟨q, by omega, ?_⟩
      rw [oddCount_add_steps _ (t+n+2) 1, count]
      simp only [oddCount_succ _ 0, even, if_pos, oddCount_zero, Nat.add_zero]
    · have toggled := flip (t+n) (k+2^t*q)
      have zero : iterate (seed (k+2^t*q+2^(t+n))) (t+n+2) % 2 = 0 := by omega
      have same := counts_lift (t+n) (k+2^t*q) 1 (t+n+2) (Nat.le_refl _)
      rw [Nat.mul_one] at same
      refine ⟨q+2^n, by omega, ?_⟩
      rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.pow_add, oddCount_add_steps _ (t+n+2) 1,
        same, count]
      simp only [oddCount_succ _ 0, zero, if_pos, oddCount_zero, Nat.add_zero]

/-- A score that can pay for n even steps survives every n-bit continuation. -/
theorem live_of_slack (t k n q : Nat) (hk : Live t k)
    (slack : 7*(t+n+2) < 13 * oddCount (seed k) (t+2)) :
    Live (t+n) (k+2^t*q) := by
  rintro ⟨j, pos, le, low⟩
  by_cases early : j ≤ t+2
  · rw [counts_lift t k q j early] at low
    exact hk ⟨j, pos, early, low⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : t+2 ≤ j)
    rw [hd, oddCount_add_steps, counts_lift t k q _ (Nat.le_refl _)] at low
    omega

private theorem same_not_lt (t k l : Nat) (hk : Live t k) (hl : Live t l)
    (eq : Agree t k l (t+2)) : ¬ oddCount (seed k) (t+2) < oddCount (seed l) (t+2) := by
  intro less
  have pos : 7*(t+2) < 13 * oddCount (seed k) (t+2) :=
    Nat.lt_of_not_ge fun h => hk ⟨t+2, by omega, Nat.le_refl _, h⟩
  let n := (13 * oddCount (seed k) (t+2) - 7*(t+2) + 6) / 7
  obtain ⟨q, _, count⟩ := even_extension t k n
  have slack : 7*(t+n+2) < 13 * oddCount (seed l) (t+2) := by dsimp only [n]; omega
  have short : n ≤ t+2 := by
    have := oddCount_le (seed k) (t+2)
    dsimp only [n]
    omega
  have survivor := (eq n q short).mpr (live_of_slack t l n q hl slack)
  apply survivor
  refine ⟨t+n+2, by omega, Nat.le_refl _, ?_⟩
  rw [count]
  dsimp only [n]
  omega

/-- Identical future return answers force identical current odd counts. -/
theorem same_count (t k l : Nat) (hk : Live t k) (hl : Live t l) (eq : Agree t k l (t+2)) :
    oddCount (seed k) (t+2) = oddCount (seed l) (t+2) := by
  have left := same_not_lt t k l hk hl eq
  have right := same_not_lt t l k hl hk (fun n q len => (eq n q len).symm)
  omega

end CollatzAdaptiveProbe
