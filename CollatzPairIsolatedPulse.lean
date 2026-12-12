import CollatzBalancedPairs

/-!
# Isolated one pulses from the seeds 7 · 8^L

Powers of 9 permit arbitrarily many zeros following the one at index L.
The multiplier 7 in these seeds is independent of the requested padding.
-/

namespace CollatzPairIsolatedPulse

/-- The power used to flip the next bit above a modulus 8 · 2^k. -/
theorem nine_lift (k : Nat) :
    ∃ u : Nat, u % 2 = 1 ∧ 9^(2^k) = 1 + (8*2^k)*u := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u, odd, eq⟩ := ih
    refine ⟨u*(1+(4*2^k)*u), ?_, ?_⟩
    · simp [Nat.mul_mod, Nat.add_mod, odd]
    · rw [Nat.pow_succ, Nat.pow_mul, eq]
      grind

/-- Lift any solvable residue modulo 8 to every power 8 · 2^k, with
an exponent at least E. A must be odd for the lift to flip the next bit. -/
theorem solve_nine (a b E k : Nat) (odd : a%2 = 1) (base : 8 ∣ a*9^E+b) :
    ∃ J, E ≤ J ∧ J < E+2^k ∧ 8*2^k ∣ a*9^J+b := by
  induction k with
  | zero => exact ⟨E, by omega, by simp, by simpa using base⟩
  | succ k ih =>
    obtain ⟨J, lower, upper, t, eq⟩ := ih
    have scale : 8*2^(k+1) = (8*2^k)*2 := by rw [Nat.pow_succ]; ac_rfl
    by_cases even : t%2 = 0
    · refine ⟨J, lower, by rw [Nat.pow_succ]; omega, t/2, ?_⟩
      rw [eq, scale, Nat.mul_assoc (8*2^k) 2, show 2*(t/2) = t by omega]
    · obtain ⟨u, uodd, jump⟩ := nine_lift k
      have unit : 9^J%2 = 1 := by rw [Nat.pow_mod]; simp
      have nextOdd : (a*9^J*u)%2 = 1 := by
        rw [Nat.mul_mod, Nat.mul_mod a, odd, unit, uodd]
      let v := t+a*9^J*u
      have veven : 2*(v/2) = v := by
        have : v%2 = 0 := by
          dsimp [v]; rw [Nat.add_mod, nextOdd]; omega
        omega
      refine ⟨J+2^k, by omega, by rw [Nat.pow_succ]; omega, v/2, ?_⟩
      rw [scale, Nat.mul_assoc, veven, Nat.pow_add, jump]
      calc
        a*(9^J*(1+8*2^k*u))+b = (a*9^J+b)+(8*2^k)*(a*9^J*u) := by grind
        _ = (8*2^k)*v := by rw [eq]; dsimp [v]; rw [Nat.mul_add]

/-- For every requested suffix length R, the synchronizing spike can be
placed after any prefix lower bound. -/
theorem isolated_pulse_congruence (R lower : Nat) :
    ∃ L, lower ≤ L ∧ L < lower+8^R ∧ 8^(R+1) ∣ 7*9^(L+1)+1 := by
  have residue : 9^(lower+1)%8 = 1 := by rw [Nat.pow_mod]; simp
  have base : 8 ∣ 7*9^(lower+1)+1 := by omega
  obtain ⟨J, late, soon, modEq⟩ := solve_nine 7 1 (lower+1) (3*R) (by decide) base
  have convert : 8^R = 2^(3*R) := by rw [Nat.pow_mul]
  refine ⟨J-1, by omega, by rw [convert]; omega, ?_⟩
  rw [show J-1+1 = J by omega, Nat.pow_succ', show 8^R = 2^(3*R) by rw [Nat.pow_mul]]
  exact modEq

/-- Starting at 7 · 8^L, the labels are L zeros, one, then R zeros.
The exponent L may be forced beyond any prescribed lower bound. -/
theorem isolated_pulse_bounded (m R : Nat) :
    ∃ (L : Nat) (w : Nat → Nat), m ≤ L ∧ L < m+8^R ∧ w 0 = 7*8^L ∧
      CollatzBalancedPairs.Path w (fun i => if i=L then 1 else 0) (L+1+R) := by
  obtain ⟨L, lower, upper, t, hit⟩ := isolated_pulse_congruence R m
  let w (i : Nat) := if i ≤ L then 7*8^(L-i)*9^i else
      8^(R-(i-(L+1)))*9^(i-(L+1))*t
  have seed : w 0 = 7*8^L := by simp [w]
  refine ⟨L, w, lower, upper, seed, ?_, ?_, ?_⟩
  · rw [seed]; have := Nat.pow_pos (a := 8) (n := L) (by decide); omega
  · intro i _; split <;> decide
  · intro i room
    by_cases before : i < L
    · simp only [w, if_pos (show i+1 ≤ L by omega), if_pos (show i ≤ L by omega),
        if_neg (show i ≠ L by omega), Nat.add_zero]
      rw [show L-i = (L-(i+1))+1 by omega, Nat.pow_succ 8, Nat.pow_succ 9]; ac_rfl
    · by_cases onSpike : i = L
      · subst i
        simp only [w, if_neg (show ¬ L+1 ≤ L by omega), if_pos (Nat.le_refl L),
          Nat.sub_self, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
        rw [Nat.pow_succ 9] at hit
        rw [Nat.pow_succ' (m := 8) (n := R)] at hit
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hit.symm
      · simp only [w, if_neg (show ¬i+1 ≤ L by omega), if_neg (show ¬i ≤ L by omega),
          if_neg onSpike, Nat.add_zero]
        rw [show R-(i-(L+1)) = (R-(i+1-(L+1)))+1 by omega,
          show i+1-(L+1) = (i-(L+1))+1 by omega, Nat.pow_succ 8, Nat.pow_succ 9]
        ac_rfl

theorem isolated_pulse (m R : Nat) :
    ∃ (L : Nat) (w : Nat → Nat), m ≤ L ∧ w 0 = 7*8^L ∧
      CollatzBalancedPairs.Path w (fun i => if i=L then 1 else 0) (L+1+R) := by
  obtain ⟨L, w, lower, _, seed, path⟩ := isolated_pulse_bounded m R
  exact ⟨L, w, lower, seed, path⟩

end CollatzPairIsolatedPulse
