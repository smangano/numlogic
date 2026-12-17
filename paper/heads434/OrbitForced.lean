import OrbitWindow

/-!
# The orbit cell is forced by the ratio and exact gain

The construction picks a convenient multiple of 2^e−1 in the seed plus
one. The same high digits occur without that choice, for every exact run
with the indicated gain and interval.
-/

namespace SmallMachineRank.OrbitMarker

/-- The exact odd and even run equations force the chosen high cell at
every width for which the required additive gain occurs. -/
theorem forced_window {s e x y H h w u : ℕ}
    (big : 8*2^h < 2^e) (hH : H < 2^h)
    (lo : 4*2^h*(2^s*2^e*2^e) < (4*H+3)*3^s)
    (hi : (4*H+1)*3^s < 4*2^h*(2^s*2^e*2^e))
    (seed : x+1 = 2^s*u) (step : 3^s*u = 2^e*y+1)
    (gain : y = (2^e-1)*2^(h+w)+x) :
    H*2^w ≤ x ∧ x < (H+1)*2^w := by
  have under : 2^s*2^e*2^e < 3^s := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*2^h)
    exact lo.trans_le (Nat.mul_le_mul_right _ (by omega))
  have le := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos e)).trans under.le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm] at hk
  let m := 2^e-1
  have hm : 2^e = m+1 := (Nat.sub_add_cancel (Nat.two_pow_pos _)).symm
  rw [pow_add] at gain
  change y = m*(2^h*2^w)+x at gain
  have eq : k*u+m = m*(2^e*2^h*2^w) := by
    rw [hk,gain] at step
    linarith only [step,congrArg (fun z => 2^e*z) seed,hm]
  obtain ⟨bottom,top⟩ := orbit_window_mul (Nat.two_pow_pos s) (Nat.two_pow_pos w)
    hm big hH hk lo hi eq
  omega

end SmallMachineRank.OrbitMarker
