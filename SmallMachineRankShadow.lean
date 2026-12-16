import SmallMachineRankCore

/-!
# The multiplier of a negative Collatz orbit

Track the positive magnitude of the negative integer. For every fixed
integer K, the ratio of 3^s to 2^t eventually exceeds K at every
sufficiently large count s of odd ticks.
-/

namespace SmallMachineRank

def shadow (c : Nat) := if c % 2 = 0 then c / 2 else (3*c-1)/2

def mag (c t : Nat) := Nat.repeat shadow t c

def odds (c : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => odds c t + mag c t % 2

theorem mag_succ (c t : Nat) : mag c (t+1) = shadow (mag c t) := rfl

theorem mag_pos {c : Nat} (hc : 0 < c) (t : Nat) : 0 < mag c t := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [mag_succ, shadow]
    split <;> omega

/-- Waiting for the next odd tick can only decrease the magnitude. -/
private theorem next_odd {c : Nat} (hc : 0 < c) (t : Nat) :
    ∃ u, t ≤ u ∧ mag c u ≤ mag c t ∧ odds c u = odds c t ∧ mag c u % 2 = 1 := by
  by_cases h : mag c t % 2 = 1
  · exact ⟨t, Nat.le_refl _, Nat.le_refl _, rfl, h⟩
  have even : mag c t % 2 = 0 := by omega
  have smaller : mag c (t+1) < mag c t := by
    rw [mag_succ,shadow,if_pos even]
    have := mag_pos hc t
    omega
  obtain ⟨u,tu,um,uo,odd⟩ := next_odd hc (t+1)
  refine ⟨u, by omega, by omega, ?_, odd⟩
  rw [uo,odds,even,Nat.add_zero]
termination_by mag c t

theorem shadow_time {c : Nat} (hc : 0 < c) (s : Nat) :
    ∃ t, s ≤ t ∧ odds c t = s := by
  induction s with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ s ih =>
    obtain ⟨t,st,ht⟩ := ih
    obtain ⟨u,tu,_,uo,odd⟩ := next_odd hc t
    refine ⟨u+1, by omega, ?_⟩
    rw [odds,uo,ht,odd]

private theorem mag_eq (c t : Nat) :
    2 * mag c (t+1) + mag c t % 2 = 3^(mag c t % 2) * mag c t := by
  rw [mag_succ,shadow]
  rcases Nat.mod_two_eq_zero_or_one (mag c t) with h|h
  · rw [if_pos h,h,Nat.pow_zero,Nat.one_mul]; omega
  rw [if_neg (by omega),h,Nat.pow_one]
  omega

/-- n is an integer lower bound for C * 3^odds / (2^t * mag). -/
private def Credit (c C t n : Nat) : Prop :=
  n * (2^t * mag c t) ≤ C * 3^odds c t

/-- One step preserves every lower bound. On an odd tick with small
magnitude, the same calculation allows a strict increase. -/
private theorem credit_step {c C t n : Nat} (h : Credit c C t n)
    (extra : Nat) (add : extra * (2 * mag c (t+1)) ≤ n * (mag c t % 2)) :
    Credit c C (t+1) (n+extra) := by
  unfold Credit at *
  rw [Nat.pow_succ,odds,Nat.pow_add]
  have small : (n+extra) * (2*mag c (t+1)) ≤ n * (3^(mag c t%2)*mag c t) := by
    rw [← mag_eq, Nat.add_mul, Nat.mul_add]
    omega
  calc
    _ = ((n+extra) * (2*mag c (t+1))) * 2^t := by ac_rfl
    _ ≤ (n * (3^(mag c t%2)*mag c t)) * 2^t := Nat.mul_le_mul_right _ small
    _ = (n * (2^t*mag c t)) * 3^(mag c t%2) := by ac_rfl
    _ ≤ (C * 3^odds c t) * 3^(mag c t%2) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc]

private theorem persist {c C t n u : Nat} (h : Credit c C t n) (tu : t ≤ u) :
    Credit c C u n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le tu
  clear tu
  induction k with
  | zero => exact h
  | succ k ih => exact credit_step ih 0 (by simp)

theorem shadow_bound (c t : Nat) : 2^t * mag c t ≤ c * 3^odds c t := by
  have start : Credit c c 0 1 := by
    change 1 * (2^0 * c) ≤ c * 3^0
    simp
  simpa only [Credit,Nat.one_mul] using persist start (Nat.zero_le t)

/-- At every sufficiently late tick the multiplier is at least K.
If this failed, arbitrarily late ticks would have magnitude at most c*K.
The next odd tick would be just as small, so we could repeatedly increase
the certified lower bound. At ticks with multiplier below K that lower
bound cannot exceed C*K, since the magnitude is at least one. -/
theorem shadow_eventual {c : Nat} (hc : 0 < c) (K : Nat) :
    ∃ T, ∀ t, T ≤ t → K * 2^t ≤ 3^odds c t := by
  apply Classical.byContradiction
  intro neg
  have small (T : Nat) : ∃ t, T ≤ t ∧ 3^odds c t < K * 2^t := by
    apply Classical.byContradiction
    intro no
    exact neg ⟨T,fun t ht => Nat.le_of_not_gt (fun lt => no ⟨t,ht,lt⟩)⟩
  let A := 3 * (c*K)
  let C := A * c
  have hit (k : Nat) : ∃ t, Credit c C t (A+k) := by
    induction k with
    | zero =>
      refine ⟨0,?_⟩
      change A * (2^0*c) ≤ A*c * 3^0
      simp
    | succ k ih =>
      obtain ⟨t,h⟩ := ih
      obtain ⟨v,tv,bad⟩ := small t
      have low : mag c v ≤ c*K := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=v))
        calc
          _ ≤ c * 3^odds c v := shadow_bound c v
          _ ≤ c * (K * 2^v) := Nat.mul_le_mul_left _ (Nat.le_of_lt bad)
          _ = _ := by ac_rfl
      obtain ⟨u,vu,smaller,_,odd⟩ := next_odd hc v
      refine ⟨u+1,credit_step (persist h (Nat.le_trans tv vu)) 1 ?_⟩
      have eq := mag_eq c u
      rw [odd,Nat.pow_one] at eq
      rw [odd,Nat.mul_one,Nat.one_mul]
      unfold A
      omega
  obtain ⟨t,h⟩ := hit (C*K+1)
  obtain ⟨v,tv,bad⟩ := small t
  have big := persist h tv
  unfold Credit at big
  have low : (A+(C*K+1)) * 2^v ≤ C*K * 2^v := by
    calc
      _ ≤ (A+(C*K+1)) * (2^v * mag c v) := by
        apply Nat.mul_le_mul_left
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^v) (show 1 ≤ mag c v from mag_pos hc v)
      _ ≤ C * 3^odds c v := big
      _ ≤ C * (K * 2^v) := Nat.mul_le_mul_left _ (Nat.le_of_lt bad)
      _ = _ := by rw [Nat.mul_assoc C K (2^v)]
  have := Nat.le_of_mul_le_mul_right low (Nat.pow_pos (by decide))
  omega

/-- Every odd count past a threshold depending on c and K is realized
at a time when the multiplier is at least K. -/
theorem shadow_growth {c : Nat} (hc : 0 < c) (K : Nat) :
    ∃ N : Nat, ∀ s : Nat, N ≤ s → ∃ t : Nat, odds c t = s ∧ K * 2^t ≤ 3^s := by
  obtain ⟨N,late⟩ := shadow_eventual hc K
  refine ⟨N,?_⟩
  intro s hs
  obtain ⟨t,st,eq⟩ := shadow_time hc s
  exact ⟨t,eq,by rw [←eq]; exact late t (Nat.le_trans hs st)⟩

end SmallMachineRank
