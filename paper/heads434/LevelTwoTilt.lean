import LevelTwoOrbit

/-!
# Odd runs with unequal requirements on the leading bits

Choose the seed coefficient by rounding down from the upper edge of
the target window. Extra bits absorb the rounding error, so the number
of leading ones required at the endpoint can be chosen independently
of the precision of the approximation to a power of two.
-/

namespace SmallMachineRank.Depth
open CollatzDescent

/-- The product H * 3^s misses the upper edge by less than 3^s.
Reserving 2s bits in each window covers the entire rounding error. -/
private lemma tilted_coefficient {s e h k w : ℕ}
    (lo : 2^(s+e) < 3^s) (hi : (2^h-1)*3^s < 2^h*2^(s+e))
    (hw : h+2*s ≤ w) (kw : k+2*s ≤ w) :
    ∃ H : ℕ, (2^h-1)*2^(w-h) < H ∧ H ≤ 2^w ∧
      (2^k-1)*2^(w+(s+e)-k) < H*3^s ∧ H*3^s ≤ 2^(w+(s+e)) := by
  let H := 2^(w+(s+e)) / 3^s
  have pos : 0 < 3^s := Nat.pow_pos (by decide)
  have room (n : ℕ) (hn : 2*s ≤ n) : 3^s ≤ 2^n := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have top : H*3^s ≤ 2^(w+(s+e)) := Nat.div_mul_le_self _ _
  refine ⟨H,?_,?_,?_,top⟩
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.succ_mul]
    calc
      _ = (2^h-1)*3^s*2^(w-h) + 3^s := by ac_rfl
      _ ≤ ((2^h-1)*3^s+1)*2^(w-h) := by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_left (room _ (by omega)) _
      _ ≤ 2^h*2^(s+e)*2^(w-h) := Nat.mul_le_mul_right _ hi
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [pow_add _ w] at top
    exact top.trans (Nat.mul_le_mul_left _ lo.le)
  · have close : 2^(w+(s+e)) < (H+1)*3^s :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self H)
    rw [Nat.succ_mul] at close
    have edge : (2^k-1)*2^(w+(s+e)-k) + 2^(w+(s+e)-k) = 2^(w+(s+e)) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _),← pow_add,
        Nat.add_sub_of_le (by omega)]
    have := room (w+(s+e)-k) (by omega)
    omega

private lemma extend_window {k w H : ℕ} (le : k ≤ w)
    (lo : (2^k-1)*2^(w-k) < H) (hi : H ≤ 2^w) (t : ℕ) :
    (2^k-1)*2^(w+t-k) ≤ H*2^t-1 ∧ H*2^t-1 < 2^(w+t) := by
  rw [show w+t-k = w-k+t by omega,pow_add _ (w-k),← Nat.mul_assoc]
  have bot := Nat.mul_lt_mul_of_pos_right lo (Nat.two_pow_pos t)
  have top := Nat.mul_le_mul_right (2^t) hi
  rw [← pow_add] at top
  have := Nat.two_pow_pos (w+t)
  omega

/-- Only the h leading ones of the seed constrain the near-power
condition. The endpoint can have any prescribed k leading ones. -/
theorem tilted_orbit {s e h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (lo : 2^(s+e) < 3^s) (hi : (2^h-1)*3^s < 2^h*2^(s+e)) (b B : ℕ) :
    ∃ (x a : ℕ), B ≤ a ∧ h+b ≤ a ∧ k+b ≤ a+e ∧
      (∀ i ≤ s, B < iterate x i) ∧
      (2^h-1)*2^(a-h) ≤ x ∧ x < 2^a ∧
      (2^k-1)*2^(a+e-k) ≤ iterate x s ∧ iterate x s < 2^(a+e) ∧
      x % 2^b = 2^b-1 ∧ iterate x s % 2^b = 2^b-1 := by
  let w := h+k+2*s
  let t := b+B+1
  let a := w+(s+t)
  obtain ⟨H,hlo,hhi,klo,khi⟩ := tilted_coefficient lo hi
    (show h+2*s ≤ w by omega) (show k+2*s ≤ w by omega)
  have hH : 0 < H := (Nat.zero_le _).trans_lt hlo
  obtain ⟨above,finish,low⟩ := odd_window_run hH s (show B < t by omega)
  have start := extend_window (by omega) hlo hhi (s+t)
  rw [pow_add _ s,← Nat.mul_assoc H] at start
  have stop := extend_window (by omega) klo khi t
  refine ⟨H*2^s*2^t-1,a,by omega,by omega,by omega,above,start.1,start.2,
    ?_,?_,low b (by omega)⟩
  · rw [finish,show a+e = w+(s+e)+t by omega]
    exact stop.1
  · rw [finish,show a+e = w+(s+e)+t by omega]
    exact stop.2

end SmallMachineRank.Depth
