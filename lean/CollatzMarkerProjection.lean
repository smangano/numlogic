import CollatzMarkerSchedule

/-! Removing a periodic track by taking differences a period apart. -/
namespace CollatzInterleaved

private theorem strictly_growing {v : Nat → Nat} (step : ∀ n, v n < v (n+1))
    {a b : Nat} (h : a < b) : v a < v b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases eq : a = b
    · subst b; exact step a
    · exact Nat.lt_trans (ih (by omega)) (step b)

private theorem tm_bit (n : Nat) : tm n ≤ 1 := by
  cases n with
  | zero => rw [tm]; decide
  | succ n => rw [tm]; omega

/-- The two positions of every pair are processed together. The odd-position
track recurs with any fixed positive period, with no restriction on its values. -/
theorem no_periodic_track {w e : Nat → Nat} {p : Nat} (period_pos : 0 < p)
    (start : 0 < w 0) (link : ∀ n, 8*w (n+1) = 9*w n + e n)
    (even : ∀ n, e (2*n) = tm n)
    (odd_period : ∀ n, e (2*(n+p)+1) = e (2*n+1)) : False := by
  have positive (n : Nat) : 0 < w n := by
    induction n with
    | zero => exact start
    | succ n ih => have := link n; omega
  have inc (n : Nat) : w n < w (n+1) := by
    have := positive n; have := link n; omega
  have paired (n : Nat) : 64*w (2*(n+1)) = 81*w (2*n) + 9*tm n + 8*e (2*n+1) := by
    have a := link (2*n)
    have b := link (2*n+1)
    rw [even] at a
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    omega
  -- Taking the difference across a whole period cancels the odd-position track.
  let v (n : Nat) := w (2*(n+p)) - w (2*n)
  have vpos (n : Nat) : 0 < v n := by
    have := strictly_growing inc (a := 2*n) (b := 2*(n+p)) (by omega)
    dsimp [v]; omega
  have lag (n : Nat) : 64*v (n+1) + 9*tm n = 81*v n + 9*tm (n+p) := by
    have a := paired n
    have b := paired (n+p)
    rw [odd_period] at b
    have c := vpos n; have d := vpos (n+1)
    dsimp [v] at *
    rw [show n+p+1=n+1+p by omega] at b
    omega
  have vinc (n : Nat) : v n < v (n+1) := by
    have := lag n; have := vpos n; have := tm_bit n; omega
  have upper (n : Nat) : v n ≤ 2^n * v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := lag n; have := vpos n; have := tm_bit (n+p)
      rw [Nat.pow_succ, Nat.mul_right_comm]; omega
  -- A long Thue–Morse repeat covers both copies of the lag difference.
  let M := 2^(p + v 0)
  have large : p + v 0 < M := Nat.lt_pow_self (by decide)
  let a := 4*M
  let b := 8*M
  let K := 2*M
  have same (h : Nat) (hh : h < 4*M) : tm (a+h) = tm (b+h) :=
    tm_scaled_repeat (p+v 0) h hh
  let gap (r : Nat) := v (b+r) - v (a+r)
  have gap_pos (r : Nat) : 0 < gap r := by
    have ab : a+r < b+r := by dsimp [a,b]; omega
    have := strictly_growing vinc ab
    dsimp [gap]; omega
  have scale (h : Nat) (hh : h < K) : 64*gap (h+1) = 81*gap h := by
    have left := lag (a+h)
    have right := lag (b+h)
    have first := same h (by dsimp [K] at hh; omega)
    have shifted := same (h+p) (by dsimp [K] at hh; omega)
    simp only [Nat.add_assoc] at left right
    rw [first, shifted] at left
    have p₀ := gap_pos h; have p₁ := gap_pos (h+1)
    dsimp [gap] at *; omega
  have powers (s : Nat) (hs : s ≤ K) : 64^s*gap s = 81^s*gap 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      have advance := scale s (by omega)
      simp only [Nat.pow_succ, Nat.mul_assoc]
      rw [advance, ← Nat.mul_assoc]; rw [Nat.mul_right_comm, ih (by omega)]
      ac_rfl
  -- Positivity turns the resulting divisibility into a lower bound on the gap.
  have div : 64^K ∣ gap 0 := ((by decide : Nat.Coprime 64 81).pow K K).dvd_of_dvd_mul_left
    ⟨gap K, (powers K (Nat.le_refl K)).symm⟩
  have lower := Nat.le_of_dvd (gap_pos 0) div
  have hi : gap 0 ≤ 2^b * v 0 := by
    exact Nat.le_trans (Nat.sub_le _ _) (upper b)
  have room : v 0 < 2^(4*M) := by
    have pow : 4*M < 2^(4*M) := Nat.lt_pow_self (by decide)
    omega
  have split : 64^K = 2^b * 2^(4*M) := by
    rw [show (64:Nat) = 2^6 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; dsimp [K,b]; omega
  have too_small : 2^b * v 0 < 2^b * 2^(4*M) :=
    Nat.mul_lt_mul_of_pos_left room (Nat.pow_pos (by decide : 0 < 2))
  rw [split] at lower
  omega

/-- The automatic test word in the companion file cannot be realized by
any positive integer seed. -/
theorem marker_schedule_impossible {w : Nat → Nat} (start : 0 < w 0)
    (link : ∀ n, 8*w (n+1) = 9*w n + CollatzMarkerSchedule.digit n) : False := by
  apply no_periodic_track (p := 257) (by decide) start link CollatzMarkerSchedule.read_tm
  intro n
  simp [CollatzMarkerSchedule.read_marker, CollatzMarkerSchedule.marker]

end CollatzInterleaved
