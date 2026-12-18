import CollatzSuffixBridge

/-!
# Ordinary visit times under the two balanced comparisons

The clock counts one ordinary step per shortcut plus one per odd tick.
The estimates on how often balanced meetings occur are separate.
-/

namespace CollatzInverseClock

open CollatzDescent CollatzRunDescent CollatzSuffixBridge

/-- A visit to 1 at exactly v ordinary steps, including later returns. -/
def Visits (x v : Nat) : Prop :=
  ∃ t, iterate x t = 1 ∧ t + oddCount x t = v

/-- No earlier visit to 1 can be lost when the common tail starts at L. -/
theorem visit_time_lower {x L t : Nat} (size : 2^L ≤ x) (hit : iterate x t = 1) :
    L ≤ t := by
  have upper := scaled_input_le_iterate x t
  rw [hit,Nat.mul_one] at upper
  have le : 2^L ≤ 2^t := Nat.le_trans size (Nat.le_trans (Nat.le_mul_of_pos_left x
    (Nat.pow_pos (by decide : 0 < 3))) upper)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

private theorem transfer {x y L v : Nat} (size : 2^L ≤ x) (meet : Balanced x y L)
    (visit : Visits x v) : Visits y v := by
  obtain ⟨t,hit,time⟩ := visit
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (visit_time_lower size hit)
  rw [iterate_add_steps,meet.1] at hit
  rw [oddCount_add_steps,meet.1,meet.2] at time
  exact ⟨L+r,by rwa [iterate_add_steps],by rwa [oddCount_add_steps]⟩

/-- The two inputs have the same set of visit times, possibly empty. -/
theorem balanced_visits_iff {x y L : Nat} (hx : 2^L ≤ x) (hy : 2^L ≤ y)
    (meet : Balanced x y L) (v : Nat) : Visits x v ↔ Visits y v :=
  ⟨transfer hx meet,transfer hy ⟨meet.1.symm,meet.2.symm⟩⟩

private theorem double_visit {x v : Nat} (visit : Visits x v) : Visits (2*x) (v+1) := by
  obtain ⟨t,hit,time⟩ := visit
  refine ⟨t+1,by rw [iterate_succ,step_two_mul,hit],?_⟩
  rw [oddCount_succ,step_two_mul,if_pos (Nat.mul_mod_right 2 x)]
  omega

private theorem erase_even {x v : Nat} (visit : Visits (2*x) v) :
    ∃ u, Visits x u ∧ v = u+1 := by
  obtain ⟨t,hit,time⟩ := visit
  cases t with
  | zero => rw [iterate_zero] at hit; omega
  | succ t =>
    rw [iterate_succ,step_two_mul] at hit
    rw [oddCount_succ,step_two_mul,if_pos (Nat.mul_mod_right 2 x)] at time
    exact ⟨_,⟨t,hit,rfl⟩,by omega⟩

private theorem erase_odds {x v : Nat} (hx : 0 < x) (visit : Visits (2*x+1) v) :
    ∃ u, Visits (3*x+2) u ∧ v = u+2 := by
  obtain ⟨t,hit,time⟩ := visit
  cases t with
  | zero => rw [iterate_zero] at hit; omega
  | succ t =>
    rw [Nat.add_comm (2*x) 1,iterate_succ,step_one_add_two_mul] at hit
    rw [Nat.add_comm (2*x) 1,oddCount_succ,step_one_add_two_mul,if_neg (by omega)] at time
    exact ⟨_,⟨t,hit,rfl⟩,by omega⟩

private theorem erase_doublings {y v b : Nat} (visit : Visits (2^b*y) v) :
    ∃ u, Visits y u ∧ v = u+b := by
  induction b generalizing v with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at visit
    exact ⟨v,visit,rfl⟩
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at visit
    obtain ⟨w,h,e⟩ := erase_even visit
    obtain ⟨u,hu,f⟩ := ih h
    exact ⟨u,hu,by omega⟩

/-- The rotation uses b = 1 or 2. The comparison works for any b. -/
theorem clock_saving {x y n b v : Nat} (hx : 2^n ≤ x) (hy : 2^n ≤ y)
    (near : Balanced (2*x) (2*x+1) n) (rot : Balanced (3*x+2) (2^b*y) n)
    (visit : Visits x v) : ∃ u, Visits y u ∧ v = u+1+b := by
  have h := (balanced_visits_iff (by omega) (by omega) near (v+1)).mp (double_visit visit)
  obtain ⟨w,hw,e⟩ := erase_odds (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) hx) h
  have wide := Nat.le_trans hy (Nat.le_mul_of_pos_left y (Nat.two_pow_pos b))
  obtain ⟨u,hu,f⟩ := erase_doublings ((balanced_visits_iff (by omega) wide rot w).mp hw)
  exact ⟨u,hu,by omega⟩

end CollatzInverseClock
