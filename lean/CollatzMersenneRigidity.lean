import CollatzMersenneObstacle

namespace CollatzMersenneRigidity

open CollatzDescent CollatzRunDescent CollatzMersenneObstacle

private theorem shifted_affine_bounds (n t : Nat) :
    ∃ c : Nat,
      2^t * (iterate n t+1) = 3^(oddCount n t)*(n+1)+c ∧
      c+3^(oddCount n t) ≤ 2^t*3^(oddCount n t) ∧
      c+3^(oddCount n t) ≤ 3^t := by
  induction t generalizing n with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨c, exactTail, bound, sharp⟩ := ih (step n)
    let a := 3^(oddCount (step n) t)
    have factored : 2^(t+1)*(iterate n (t+1)+1) =
        a*(2*(step n+1))+2*c := by
      rw [iterate_succ, Nat.pow_succ]
      calc
        _ = 2*(2^t*(iterate (step n) t+1)) := by ac_rfl
        _ = _ := by rw [exactTail, Nat.mul_add]; dsimp [a]; ac_rfl
    by_cases even : n%2=0
    · have hs : 3^(oddCount n (t+1)) = a := by simp [oddCount_succ, even, a]
      refine ⟨a+2*c, ?_, ?_, ?_⟩
      · rw [hs, factored, step_shift_eq_of_even n even,
          show n+2 = (n+1)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      · rw [hs, Nat.pow_succ]
        have bound2 := Nat.mul_le_mul_left 2 bound
        change 2*(c+a) ≤ 2*(2^t*a) at bound2
        have eq : 2*(2^t*a) = 2^t*2*a := by ac_rfl
        rw [eq] at bound2
        omega
      · rw [hs, Nat.pow_succ]
        change c+a ≤ 3^t at sharp
        omega
    · have hs : 3^(oddCount n (t+1)) = 3*a := by
        rw [oddCount_succ, if_neg even, Nat.pow_add]
      refine ⟨2*c, ?_, ?_, ?_⟩
      · rw [hs, factored, step_shift_eq_of_odd n even, Nat.mul_left_comm a 3, ← Nat.mul_assoc]
      · rw [hs, Nat.pow_succ]
        have bound6 := Nat.mul_le_mul_left 6 bound
        change 6*(c+a) ≤ 6*(2^t*a) at bound6
        have eq : 6*(2^t*a) = (2^t*2)*(3*a) := by
          rw [show 6=2*3 by decide]
          ac_rfl
        rw [eq] at bound6
        omega
      · rw [hs, Nat.pow_succ]
        change c+a ≤ 3^t at sharp
        omega

/-- In the shifted coordinate, odd steps contribute no additive term. -/
theorem shifted_affine (n t : Nat) :
    ∃ c : Nat,
      2^t * (iterate n t+1) = 3^(oddCount n t)*(n+1)+c ∧
      c+3^(oddCount n t) ≤ 2^t*3^(oddCount n t) := by
  obtain ⟨c, exactValue, bound, _⟩ := shifted_affine_bounds n t
  exact ⟨c, exactValue, bound⟩

/-- At a common denominator `2^h`, the shifted offset is less than `3^h`. -/
theorem normalized_affine_tight (n t h : Nat) (ht : t≤h) :
    ∃ c, 2^h*(iterate n t+1) = (2^(h-t)*3^(oddCount n t))*(n+1)+c ∧
      c < 3^h := by
  obtain ⟨c, hc, _, bound⟩ := shifted_affine_bounds n t
  have apos : 0 < (3:Nat)^(oddCount n t) := Nat.pow_pos (by decide)
  have cLt : c < 3^t := by omega
  have powSplit : (2:Nat)^h = 2^(h-t)*2^t := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  refine ⟨2^(h-t)*c, ?_, ?_⟩
  · calc
      _ = 2^(h-t)*(2^t*(iterate n t+1)) := by rw [powSplit]; ac_rfl
      _ = _ := by rw [hc, Nat.mul_add, Nat.mul_assoc]
  · have hlt := Nat.mul_lt_mul_of_pos_left cLt
        (Nat.pow_pos (n := h-t) (show 0<2 by decide))
    have scale : 2^(h-t) * 3^t ≤ 3^h := by
      calc
        _ ≤ 3^(h-t) * 3^t :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (h-t))
        _ = _ := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
    exact Nat.lt_of_lt_of_le hlt scale

/-- Express the shifted iterate at a common denominator `2^h`. -/
theorem normalized_affine (n t h : Nat) (ht : t≤h) :
    ∃ c, 2^h*(iterate n t+1) = (2^(h-t)*3^(oddCount n t))*(n+1)+c ∧
      c < 2^h*3^h := by
  obtain ⟨c, exactValue, bound⟩ := normalized_affine_tight n t h ht
  exact ⟨c, exactValue, Nat.lt_of_lt_of_le bound
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))⟩

theorem normalized_upper (n t h : Nat) (ht : t≤h) :
    2^h*(iterate n t+1) ≤ 3^h*(n+1) := by
  have powSplit : (2:Nat)^h = 2^(h-t)*2^t := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have factor : 2^(h-t)*3^t ≤ 3^h := by
    have powSplit3 : (3:Nat)^h = 3^(h-t)*3^t := by
      rw [← Nat.pow_add, Nat.sub_add_cancel ht]
    rw [powSplit3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) (h-t))
  calc
    _ = 2^(h-t)*(2^t*(iterate n t+1)) := by rw [powSplit]; ac_rfl
    _ ≤ 2^(h-t)*(3^t*(n+1)) := Nat.mul_le_mul_left _ (shifted_iterate_bound n t)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ factor

private theorem powers_two_odd_unique (p i j a b : Nat) (greater : 1 < p)
    (odd : p % 2 = 1) (eq : 2^i*p^a = 2^j*p^b) : i=j ∧ a=b := by
  have oddPow (k : Nat) : p^k % 2 = 1 := by rw [Nat.pow_mod, odd]; simp
  have h : i=j := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at eq
        have hmod := congrArg (fun x : Nat => x%2) eq
        dsimp only at hmod
        rw [oddPow a] at hmod
        have reord : 2^j*2*p^b = 2*(2^j*p^b) := by ac_rfl
        rw [reord, Nat.mul_mod_right] at hmod
        omega
    | succ i ih =>
      cases j with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at eq
        have hmod := congrArg (fun x : Nat => x%2) eq
        dsimp only at hmod
        rw [oddPow b] at hmod
        have reord : 2^i*2*p^a = 2*(2^i*p^a) := by ac_rfl
        rw [reord, Nat.mul_mod_right] at hmod
        omega
      | succ j =>
        simp only [Nat.pow_succ] at eq
        have l : 2^i*2*p^a = 2*(2^i*p^a) := by ac_rfl
        have r : 2^j*2*p^b = 2*(2^j*p^b) := by ac_rfl
        rw [l, r] at eq
        exact congrArg Nat.succ (ih j (by omega))
  subst j
  have hpow : p^a=p^b := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq
  have expLe : a≤b := (Nat.pow_le_pow_iff_right greater).mp (Nat.le_of_eq hpow)
  have expGe : b≤a := (Nat.pow_le_pow_iff_right greater).mp (Nat.le_of_eq hpow.symm)
  exact ⟨rfl, Nat.le_antisymm expLe expGe⟩

/-- Below the common odd scale `p^k`, the offset and the two leading
exponents are uniquely determined. The base `p` need only be odd. -/
theorem scale_offset_unique (p k i j a b c d : Nat) (greater : 1 < p)
    (odd : p % 2 = 1) (ka : k ≤ a) (kb : k ≤ b)
    (smallC : c < p^k) (smallD : d < p^k)
    (eq : 2^i*p^a+c = 2^j*p^b+d) : i=j ∧ a=b ∧ c=d := by
  have dividesPower (n : Nat) (kn : k ≤ n) : p^k ∣ p^n := by
    refine ⟨p^(n-k), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_of_le kn]
  have dividesLeft : p^k ∣ 2^i*p^a := Nat.dvd_mul_left_of_dvd (dividesPower a ka) _
  have dividesRight : p^k ∣ 2^j*p^b := Nat.dvd_mul_left_of_dvd (dividesPower b kb) _
  have sameOffset := congrArg (fun x : Nat => x % p^k) eq
  dsimp only at sameOffset
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dividesLeft, Nat.mod_eq_zero_of_dvd dividesRight,
    Nat.zero_add, Nat.mod_eq_of_lt smallC, Nat.mod_eq_of_lt smallD] at sameOffset
  obtain ⟨times, counts⟩ := powers_two_odd_unique p i j a b greater odd (by omega)
  exact ⟨times, counts, sameOffset⟩

private theorem twice_three_pow_sub_one_le_four_pow (t : Nat) :
    2*(3^t-1) ≤ 4^t := by
  cases t with
  | zero => decide
  | succ t =>
      induction t with
      | zero => decide
      | succ t ih =>
          have four : 4 ≤ (4:Nat)^(t+1) :=
            Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (by omega : 1 ≤ t+1)
          have pos : 0 < (3:Nat)^(t+1) := Nat.pow_pos (by decide)
          rw [Nat.pow_succ 3 (t+1), Nat.pow_succ 4 (t+1)]
          omega

private theorem normalized_offsets (n t h : Nat) (ht : t ≤ h) :
    ∃ c, 2^h*(iterate n t+1) = (2^(h-t)*3^(oddCount n t))*(n+1)+c ∧
      c < 2^h*3^(oddCount n t) ∧ (2^(h-t)+1)*c ≤ 4^h := by
  obtain ⟨c, exactValue, looseBound, tightBound⟩ := shifted_affine_bounds n t
  let scale := (2:Nat)^(h-t)
  let oddPower := (3:Nat)^(oddCount n t)
  have pos : 0 < oddPower := Nat.pow_pos (by decide)
  have scalePos : 0 < scale := Nat.pow_pos (by decide)
  have split : (2:Nat)^h = scale*2^t := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have loose : c < 2^t*oddPower := by
    change c+oddPower ≤ 2^t*oddPower at looseBound
    omega
  have tight : c ≤ 3^t-1 := by
    change c+oddPower ≤ 3^t at tightBound
    omega
  have square : scale*scale = 4^(h-t) := by
    dsimp [scale]
    rw [← Nat.mul_pow]
  refine ⟨scale*c, ?_, ?_, ?_⟩
  · rw [split, Nat.mul_assoc, exactValue, Nat.mul_add, Nat.mul_assoc]
  · rw [split, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left loose scalePos
  · calc
      (scale+1)*(scale*c) ≤ (scale+scale)*(scale*c) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
      _ = (scale*scale)*(2*c) := by rw [← Nat.two_mul]; ac_rfl
      _ ≤ (scale*scale)*4^t := Nat.mul_le_mul_left _ <|
        Nat.le_trans (Nat.mul_le_mul_left 2 tight) (twice_three_pow_sub_one_le_four_pow t)
      _ = 4^h := by rw [square, ← Nat.pow_add, Nat.sub_add_cancel ht]

/-- If `3^r > 4^h`, any actual collision within the two bounded suffixes
forces equal clocks and equal total odd counts. This uses the offset
bound from the side with the larger offset. -/
theorem bounded_collision_rigidity_above_four_power (r m i j h : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (large : 4^h < 3^r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i=j ∧ r+oddCount (3^r-1) i = m+oddCount (3^m-1) j := by
  let x := 3^r-1
  let y := 3^m-1
  let s := oddCount x i
  let a := r+s
  let b := m+oddCount y j
  let left := 2^(h-i)*3^a
  let right := 2^(h-j)*3^b
  obtain ⟨c, hc, cLoose, cBound⟩ := normalized_offsets x i h hi
  obtain ⟨d, hd, _, dBound⟩ := normalized_offsets y j h hj
  have crest (e : Nat) : 3^e-1+1 = 3^e := by
    have pos : 0 < (3:Nat)^e := Nat.pow_pos (by decide)
    omega
  have rx : x+1=3^r := crest r
  have my : y+1=3^m := crest m
  rw [rx, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (oddCount x i) r] at hc
  rw [my, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (oddCount y j) m] at hd
  have total : left+c = right+d := by
    change iterate x i = iterate y j at collision
    rw [← hc, ← hd, collision]
  have leftLower : 3^a ≤ left := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have largeA : 4^h < 3^a :=
    Nat.lt_of_lt_of_le large (Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega))
  have cA : c < 3^a := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) cBound) largeA
  have dA : d < 3^a := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) dBound) largeA
  have cB_dB : c < 3^b ∧ d < 3^b := by
    by_cases order : d ≤ c
    · suffices c < 3^b by omega
      apply Nat.lt_of_not_ge
      intro largeC
      have close : left ≤ right := by omega
      have forbidden : 3^a < 4^h*3^s := calc
        _ ≤ left := leftLower
        _ ≤ right := close
        _ ≤ 2^(h-j)*c := Nat.mul_le_mul_left _ largeC
        _ < 2^(h-j)*(2^h*3^s) :=
          Nat.mul_lt_mul_of_pos_left cLoose (Nat.pow_pos (by decide))
        _ ≤ 2^h*(2^h*3^s) := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le h j))
        _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_pow]
      have separated : 4^h*3^s < 3^a := by
        dsimp [a]
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (by decide))
      exact Nat.lt_asymm forbidden separated
    · suffices d < 3^b by omega
      apply Nat.lt_of_not_ge
      intro largeD
      have close : left ≤ right+d := by omega
      have forbidden : 3^a ≤ 4^h := calc
        _ ≤ left := leftLower
        _ ≤ right+d := close
        _ ≤ 2^(h-j)*d+d := Nat.add_le_add_right (Nat.mul_le_mul_left _ largeD) _
        _ = (2^(h-j)+1)*d := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := dBound
      exact Nat.not_le_of_gt largeA forbidden
  obtain ⟨cB, dB⟩ := cB_dB
  have cSmall : c < 3^(min a b) := by
    rcases Nat.le_total a b with order | order
    · simpa [Nat.min_eq_left order] using cA
    · simpa [Nat.min_eq_right order] using cB
  have dSmall : d < 3^(min a b) := by
    rcases Nat.le_total a b with order | order
    · simpa [Nat.min_eq_left order] using dA
    · simpa [Nat.min_eq_right order] using dB
  obtain ⟨sameTime, counts, _⟩ := scale_offset_unique 3 (min a b)
    (h-i) (h-j) a b c d (by decide) (by decide)
    (Nat.min_le_left _ _) (Nat.min_le_right _ _) cSmall dSmall total
  exact ⟨by omega, counts⟩

/-- If a high exponent is at least twice the suffix budget, any
collision with a smaller exponent within that budget has equal suffix
times and equal leading affine powers. -/
theorem bounded_collision_rigidity_at_twice_horizon (r m i j h : Nat)
    (smaller : m≤r) (hi : i≤h) (hj : j≤h) (large : 2*h≤r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i=j ∧ r+oddCount (3^r-1) i = m+oddCount (3^m-1) j := by
  let x := 3^r-1
  let y := 3^m-1
  change iterate x i = iterate y j at collision
  let a := r+oddCount x i
  let b := m+oddCount y j
  obtain ⟨c, hc, bc⟩ := normalized_affine_tight x i h hi
  obtain ⟨d, hd, bd⟩ := normalized_affine_tight y j h hj
  have rx : x+1=3^r := by dsimp [x]; have hp : 0 < (3:Nat)^r := Nat.pow_pos (by decide); omega
  have my : y+1=3^m := by dsimp [y]; have hp : 0 < (3:Nat)^m := Nat.pow_pos (by decide); omega
  rw [rx, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (oddCount x i) r] at hc
  rw [my, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (oddCount y j) m] at hd
  change 2^h*(iterate x i+1) = 2^(h-i)*3^a+c at hc
  change 2^h*(iterate y j+1) = 2^(h-j)*3^b+d at hd
  have peakLower : 3^r ≤ 2^h*(iterate x i+1) := by
    rw [hc]
    have first : 3^r≤3^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
    have next : 3^a ≤ 2^(h-i)*3^a := Nat.le_mul_of_pos_left _
      (Nat.pow_pos (by decide))
    omega
  have peakUpper := normalized_upper y j h hj
  rw [my, ← Nat.pow_add, ← collision] at peakUpper
  have offsetsSmall : 3^h ≤ 3^m := by
    have height : 3^(h+h) ≤ 3^r := Nat.pow_le_pow_right (by decide) (by omega)
    have ls := Nat.le_trans height (Nat.le_trans peakLower peakUpper)
    rw [Nat.pow_add 3 h h, Nat.pow_add 3 h m, Nat.mul_comm (3^h) (3^m)] at ls
    exact Nat.le_of_mul_le_mul_right ls (Nat.pow_pos (by decide))
  have cm : c < 3^m := Nat.lt_of_lt_of_le bc offsetsSmall
  have dm : d < 3^m := Nat.lt_of_lt_of_le bd offsetsSmall
  have total : 2^(h-i)*3^a+c = 2^(h-j)*3^b+d := by rw [← hc, ← hd, collision]
  obtain ⟨time, pow, _⟩ := scale_offset_unique 3 m (h-i) (h-j) a b c d
    (by decide) (by decide) (by dsimp [a]; omega) (by dsimp [b]; omega) cm dm total
  exact ⟨by omega, pow⟩

private theorem lift_aligned_collision (r m i h q : Nat) (hi : i ≤ h)
    (collision : iterate (3^r-1) i = iterate (3^m-1) i)
    (counts : r+oddCount (3^r-1) i = m+oddCount (3^m-1) i) :
    iterate (3^r*(1+2^h*q)-1) i = iterate (3^m*(1+2^h*q)-1) i := by
  have period : (2:Nat)^h = 2^i*2^(h-i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hi]
  have input (e : Nat) :
      3^e*(1+2^h*q)-1 = (3^e-1)+2^i*(3^e*(2^(h-i)*q)) := by
    rw [Nat.mul_add, Nat.mul_one, period]
    have reorder : 3^e*((2^i*2^(h-i))*q) = 2^i*(3^e*(2^(h-i)*q)) := by ac_rfl
    rw [reorder]
    have pos : 0 < (3:Nat)^e := Nat.pow_pos (by decide)
    omega
  have slope :
      3^(oddCount (3^r-1) i)*3^r = 3^(oddCount (3^m-1) i)*3^m := by
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm _ r, Nat.add_comm _ m, counts]
  rw [input r, input m, iterate_add_pow_mul, iterate_add_pow_mul, collision,
    ← Nat.mul_assoc (3^(oddCount (3^r-1) i)) (3^r),
    ← Nat.mul_assoc (3^(oddCount (3^m-1) i)) (3^m), slope]

/-- One actual collision at the twice-horizon scale certifies all common
cofactor lifts congruent to one modulo `2^h`. -/
theorem lift_bounded_collision (r m i j h q : Nat)
    (smaller : m ≤ r) (hi : i ≤ h) (hj : j ≤ h) (large : 2*h ≤ r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    iterate (3^r*(1+2^h*q)-1) i = iterate (3^m*(1+2^h*q)-1) j := by
  obtain ⟨sameTime, counts⟩ :=
    bounded_collision_rigidity_at_twice_horizon r m i j h smaller hi hj large collision
  subst j
  exact lift_aligned_collision r m i h q hi collision counts

/-- The cofactor lifts include every common exponent shift that
preserves the powers of three modulo the suffix modulus. -/
theorem lift_bounded_collision_period (r m i j h k : Nat)
    (smaller : m ≤ r) (hi : i ≤ h) (hj : j ≤ h) (large : 2*h ≤ r)
    (cycle : 3^k % 2^h = 1)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    iterate (3^(r+k)-1) i = iterate (3^(m+k)-1) j := by
  have cofactor := Nat.mod_add_div (3^k) (2^h)
  rw [cycle] at cofactor
  rw [Nat.pow_add 3 r k, Nat.pow_add 3 m k, ← cofactor]
  exact lift_bounded_collision r m i j h _ smaller hi hj large collision

/-- A collision in the longer window also lifts to compatible exponent shifts. -/
theorem lift_bounded_collision_period_above_four_power (r m i j h k : Nat)
    (hi : i ≤ h) (hj : j ≤ h) (large : 4^h < 3^r)
    (cycle : 3^k % 2^h = 1)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    iterate (3^(r+k)-1) i = iterate (3^(m+k)-1) j := by
  obtain ⟨sameTime, counts⟩ :=
    bounded_collision_rigidity_above_four_power r m i j h hi hj large collision
  subst j
  have cofactor := Nat.mod_add_div (3^k) (2^h)
  rw [cycle] at cofactor
  rw [Nat.pow_add 3 r k, Nat.pow_add 3 m k, ← cofactor]
  exact lift_aligned_collision r m i h _ hi collision counts

/-- The earlier scale-form hypothesis implies the twice-horizon bound. -/
theorem bounded_collision_rigidity_of_scale (r m i j h : Nat)
    (smaller : m≤r) (hi : i≤h) (hj : j≤h) (large : 2^h*3^(h+h)≤3^r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i=j ∧ r+oddCount (3^r-1) i = m+oddCount (3^m-1) j := by
  have height : 3^(h+h) ≤ 3^r := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) large
  have expBound := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp height
  exact bounded_collision_rigidity_at_twice_horizon r m i j h smaller hi hj (by omega) collision

/-- The earlier three-times-horizon form of the bound. -/
theorem bounded_collision_rigidity (r m i j h : Nat)
    (smaller : m≤r) (hi : i≤h) (hj : j≤h) (large : 3*h≤r)
    (collision : iterate (3^r-1) i = iterate (3^m-1) j) :
    i=j ∧ r+oddCount (3^r-1) i = m+oddCount (3^m-1) j := by
  exact bounded_collision_rigidity_at_twice_horizon r m i j h smaller hi hj (by omega) collision

/-- Apply the scale bound to the original Mersenne starts, including
their full initial odd runs. -/
theorem mersenne_suffix_times_eq (r m i j h : Nat)
    (smaller : m≤r) (hi : i≤h) (hj : j≤h) (large : 2^h*3^(h+h)≤3^r)
    (collision : iterate (2^r-1) (r+i) = iterate (2^m-1) (m+j)) : i=j := by
  open CollatzRunDescent in
  have peak (k : Nat) : iterate (2^k-1) k = 3^k-1 := by
    simpa using iterate_two_pow_mul_sub_one 1 k (by decide)
  rw [CollatzRunDescent.iterate_add_steps, CollatzRunDescent.iterate_add_steps,
    peak r, peak m] at collision
  exact (bounded_collision_rigidity_of_scale r m i j h smaller hi hj large collision).1

/-- A collision with both suffix clocks at most `h` persists at clock `h`.
By rigidity, the smaller exponent must have exactly `r-m` fewer even
steps there, so a prefix that already exceeds that budget rules it out. -/
theorem no_bounded_collision_of_even_budget (r m i j h probe budget : Nat)
    (smaller : m < r) (hi : i ≤ h) (hj : j ≤ h) (hp : probe ≤ h)
    (large : 3 * h ≤ r)
    (upper : h - oddCount (3 ^ r - 1) h ≤ budget)
    (lower : budget < (r - m) + (probe - oddCount (3 ^ m - 1) probe)) :
    iterate (3 ^ r - 1) i ≠ iterate (3 ^ m - 1) j := by
  intro collision
  have sameTime := (bounded_collision_rigidity r m i j h (by omega) hi hj large collision).1
  rw [← sameTime] at collision
  have extended := congrArg (fun x => iterate x (h-i)) collision
  change iterate (iterate (3 ^ r - 1) i) (h-i) =
    iterate (iterate (3 ^ m - 1) i) (h-i) at extended
  rw [← iterate_add_steps, ← iterate_add_steps, show i+(h-i) = h by omega] at extended
  have balance := (bounded_collision_rigidity r m h h h (by omega)
    (Nat.le_refl _) (Nat.le_refl _) large extended).2
  have lowerPrefix : probe - oddCount (3 ^ m - 1) probe ≤
      h - oddCount (3 ^ m - 1) h := by
    have total := oddCount_add_steps (3 ^ m - 1) probe (h-probe)
    rw [show probe+(h-probe) = h by omega] at total
    have tail := oddCount_le_steps (iterate (3 ^ m - 1) probe) (h-probe)
    omega
  have lowerCount := oddCount_le_steps (3 ^ m - 1) h
  have upperCount := oddCount_le_steps (3 ^ r - 1) h
  omega

end CollatzMersenneRigidity
