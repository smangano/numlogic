import SyncWitness

/-!
# Putting a run ratio inside a prescribed interval

Start with an aligned ratio just above one. Its powers cross the
lower boundary with a controlled overshoot. The two run lengths
stay divisible by the requested modulus throughout.
-/

namespace SmallMachineRank.OrbitMarker

theorem orbit_ratio (H N D E : ℕ) (hH : H < N) (hD : 0 < D) :
    ∃ s e : ℕ, E < e ∧ D ∣ e ∧ D ∣ s ∧
      4*N*(2^s*2^e*2^e) < (4*H+3)*3^s ∧ (4*H+1)*3^s < 4*N*(2^s*2^e*2^e) := by
  obtain ⟨_,runs⟩ := SyncCover.runs (D*(E+1)) (4*H+2) (by positivity) (by omega)
  obtain ⟨s,e,_,_,he,de,ds,gt,close⟩ := runs 0
  obtain ⟨k,lo,hi⟩ := CollatzPowerPrefixes.cross (4*H+2) (4*H+3) (4*N)
    (3^s) (2^s*2^e*2^e) (by omega) (by omega) (by positivity) gt close
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,pow_zero] at lo
    omega
  have cap : E+1 ≤ e := Nat.le_of_dvd he (dvd_trans (dvd_mul_left _ _) de)
  refine ⟨s*k,e*k,cap.trans (Nat.le_mul_of_pos_right _ hk),
    dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right _ _) de) _,
    dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right _ _) ds) _,?_⟩
  rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  refine ⟨lo,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 4*H+3)
  calc
    _ = (4*H+1)*((4*H+3)*(3^s)^k) := by ac_rfl
    _ ≤ (4*H+2)*((4*H+3)*(3^s)^k) := Nat.mul_le_mul_right _ (by omega)
    _ < _ := hi

end SmallMachineRank.OrbitMarker
