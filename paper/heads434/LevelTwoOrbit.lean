import SyncWitness

/-!
# Odd runs with prescribed high and low bits

The seed plus one has coefficient 2^(k+1)-1, halfway between the
boundaries for k leading ones. Under the odd rule it gains a factor
3/2 at each tick. Extra powers of two give both endpoints an arbitrarily
long common suffix of ones and keep the entire orbit above the cutoff.
-/

namespace SmallMachineRank.Depth
open CollatzDescent CollatzRunDescent

/-- Inside the open window, subtracting one preserves the k leading ones. -/
private lemma leading_ones {k m u : ℕ}
    (lo : (2^(k+1)-1-1)*2^m < u) (hi : u < (2^(k+1)-1+1)*2^m) (t : ℕ) :
    (2^k-1)*2^(1+m+t) ≤ u*2^t-1 ∧ u*2^t-1 < 2^(k+1+m+t) := by
  have bot : (2^k-1)*2^(1+m+t) < u*2^t := by
    have eq : (2^k-1)*2 = 2^(k+1)-1-1 := by rw [pow_succ]; omega
    rw [pow_add _ (1+m),pow_add _ 1,pow_one,← Nat.mul_assoc,← Nat.mul_assoc,eq]
    exact Nat.mul_lt_mul_of_pos_right lo (Nat.two_pow_pos _)
  have top : u*2^t < 2^(k+1+m+t) := by
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _)] at hi
    rw [pow_add _ (k+1+m),pow_add _ (k+1)]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
  omega

private lemma trailing_ones {u j t : ℕ} (hu : 0 < u) (hj : j ≤ t) :
    (u*2^t-1) % 2^j = 2^j-1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h : 0 < u*2^d := by positivity
  rw [pow_add,Nat.mul_comm (2^j),← Nat.mul_assoc]
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [hz,Nat.succ_mul,Nat.add_sub_assoc (Nat.two_pow_pos j),Nat.add_comm,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos j) (by decide))]

/-- An odd run consumes s powers of two while preserving the last t
ones at both endpoints. -/
theorem odd_window_run {H t B : ℕ} (hH : 0 < H) (s : ℕ) (ht : B < t) :
    let x := H*2^s*2^t-1
    (∀ i ≤ s, B < iterate x i) ∧ iterate x s = H*3^s*2^t-1 ∧
      ∀ j ≤ t, x % 2^j = 2^j-1 ∧ iterate x s % 2^j = 2^j-1 := by
  intro x
  have orbit (i : ℕ) (le : i ≤ s) :
      iterate x i = H*3^i*2^(s-i)*2^t-1 := by
    have eq : H*2^s*2^t = 2^i*(H*2^(s-i)*2^t) := by
      calc
        _ = H*(2^i*2^(s-i))*2^t := by rw [← pow_add,Nat.add_sub_of_le le]
        _ = _ := by ac_rfl
    unfold x
    rw [eq,iterate_two_pow_mul_sub_one _ _ (by positivity)]
    congr 1
    ac_rfl
  have above (i : ℕ) (le : i ≤ s) : B < iterate x i := by
    rw [orbit i le]
    have := Nat.le_mul_of_pos_left (2^t) (show 0 < H*3^i*2^(s-i) by positivity)
    have : t < 2^t := Nat.lt_two_pow_self
    omega
  have finish : iterate x s = H*3^s*2^t-1 := by
    rw [orbit s le_rfl,Nat.sub_self,pow_zero,Nat.mul_one]
  refine ⟨above,finish,?_⟩
  intro j hj
  rw [finish]
  unfold x
  exact ⟨trailing_ones (by positivity) hj,trailing_ones (by positivity) hj⟩

/-- A near power of two gives an orbit gaining e bits in s ticks.
Only k+1+s of the seed's bits need be reserved when choosing the
length of the common low suffix. -/
theorem window_orbit_all {k s e : ℕ} (hk : 0 < k)
    (lo : (2^(k+1)-1-1)*2^(s+e) < (2^(k+1)-1)*3^s)
    (hi : (2^(k+1)-1)*3^s < (2^(k+1)-1+1)*2^(s+e)) (b B : ℕ) :
    ∃ (x a : ℕ), B ≤ a ∧ k ≤ a ∧ b ≤ a-(k+1+s) ∧
      (∀ i ≤ s, B < iterate x i) ∧
      (2^k-1)*2^(a-k) ≤ x ∧ x < 2^a ∧
      (2^k-1)*2^(a+e-k) ≤ iterate x s ∧ iterate x s < 2^(a+e) ∧
      ∀ j ≤ a-(k+1+s), x % 2^j = 2^j-1 ∧ iterate x s % 2^j = 2^j-1 := by
  let H := 2^(k+1)-1
  let t := b+B+1
  let a := k+1+s+t
  let x := H*2^s*2^t-1
  have hH : 0 < H := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨above,finish,low⟩ := odd_window_run hH s (show B < t by omega)
  have start := leading_ones (k := k) (m := s) (u := H*2^s)
    (Nat.mul_lt_mul_of_pos_right (show H-1 < H by omega) (Nat.two_pow_pos _))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self H) (Nat.two_pow_pos _)) t
  have stop := leading_ones lo hi t
  refine ⟨x,a,by omega,by omega,by omega,above,?_,start.2,?_,?_,?_⟩
  · rw [show a-k = 1+s+t by omega]
    exact start.1
  · rw [finish,show a+e-k = 1+(s+e)+t by omega]
    exact stop.1
  · rw [finish,show a+e = k+1+(s+e)+t by omega]
    exact stop.2
  · exact fun j hj => low j (by omega)

end SmallMachineRank.Depth
