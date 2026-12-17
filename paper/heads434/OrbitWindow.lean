import SyncWitness

/-!
# Prescribing the high digits of the shared-word orbit

For u = 2^s, v = 2^e and z = 3^s, the open interval gives the middle
half of a chosen unit cell for N u v² / z. The condition 8N < v absorbs
the correction from solving the exact orbit equation.
-/

namespace SmallMachineRank.OrbitMarker

/-- The seed plus one lands strictly above the lower boundary. Subtracting
one therefore puts the seed in the desired cell even at its upper edge. -/
theorem orbit_window_mul {u v m H N J k t z : ℕ}
    (hu : 0 < u) (hJ : 0 < J) (hv : v=m+1) (big : 8*N < v) (hH : H < N)
    (hz : z = k+u*v) (lo : 4*N*(u*v*v) < (4*H+3)*z)
    (hi : (4*H+1)*z < 4*N*(u*v*v)) (eq : k*t+m = m*(v*N*J)) :
    H*J < u*t ∧ u*t ≤ (H+1)*J := by
  have hN : 0 < N := by omega
  have hv' : 0 < v := by omega
  have uv : 0 < u*v := Nat.mul_pos hu hv'
  have under : u*v*v < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*N)
    exact lo.trans_le (Nat.mul_le_mul_right z (by omega))
  have hk : 0 < k := by have := Nat.le_mul_of_pos_right (u*v) hv'; omega
  have small : 4*(u*v*(N*J)) + 4*(u*m) < z*J := by
    have first : u*m ≤ u*v*(N*J) :=
      (Nat.mul_le_mul_left u (by omega : m ≤ v)).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hJ))
    have second : 8*(u*v*(N*J)) < z*J := by
      rw [show 8*(u*v*(N*J)) = (u*v*(8*N))*J by ring]
      exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_lt_mul_of_pos_left big uv).trans under) hJ
    omega
  have identity : 4*N*(u*v*v)*J =
      4*k*(u*t) + 4*(u*v*(N*J)) + 4*(u*m) := by
    calc
      _ = 4*u*(m*(v*N*J)) + 4*(u*v*(N*J)) := by rw [hv]; ring
      _ = _ := by rw [← eq]; ring
  have cell (b : ℕ) : 4*b*z*J = 4*k*(b*J) + 4*(u*v*(b*J)) := by rw [hz]; ring
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := 4*k)
    linarith only [Nat.mul_lt_mul_of_pos_right hi hJ, cell H, identity, small,
      Nat.zero_le (u*v*(H*J))]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hk)
    have cap := Nat.mul_le_mul_left (u*v) (Nat.mul_le_mul_right J hH)
    linarith only [Nat.mul_lt_mul_of_pos_right lo hJ, cell (H+1), identity, cap,
      Nat.zero_le (z*J), Nat.zero_le (u*m)]

/-- The exact divisibility construction uses the special case t = m*n. -/
theorem orbit_window {u v m H N J k n z : ℕ}
    (hu : 0 < u) (hJ : 0 < J) (hv : v=m+1) (big : 8*N < v) (hH : H < N)
    (hz : z = k+u*v) (lo : 4*N*(u*v*v) < (4*H+3)*z)
    (hi : (4*H+1)*z < 4*N*(u*v*v)) (eq : k*n+1 = v*N*J) :
    H*J < u*(m*n) ∧ u*(m*n) ≤ (H+1)*J := by
  apply orbit_window_mul hu hJ hv big hH hz lo hi
  rw [← eq]
  ring

end SmallMachineRank.OrbitMarker
