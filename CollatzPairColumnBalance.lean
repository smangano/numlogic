import CollatzPairWindows

/-! A constant number of ones per column in aligned windows forces an exact
octal divisor on one orbit. The row list may contain repeated positions. -/

namespace CollatzPairColumnBalance

open CollatzBalancedPairs CollatzPairWindows

/-- Sum the entries at the same relative time in a list of orbit windows. -/
def column (f : Nat → Nat) (starts : List Nat) (t : Nat) :=
  (starts.map (fun i => f (i+t))).sum

private theorem column_link {w e : Nat → Nat} {n : Nat} (h : Window w e n)
    (starts : List Nat) (t : Nat) (room : ∀ i ∈ starts, i+t < n) :
    8*column w starts (t+1) = 9*column w starts t + column e starts t := by
  induction starts with
  | nil => simp [column]
  | cons i rest ih =>
    have first := h.link (i+t) (room i (by simp))
    have later := ih (fun j hj => room j (by simp [hj]))
    simp only [Nat.add_assoc] at first
    simp only [column, List.map_cons, List.sum_cons] at *
    omega

/-- A constant column sum transports the corrected sum exactly from one
end of the window to the other, including the shared integer quotient. -/
theorem column_transfer {w e : Nat → Nat} {n k c : Nat} (h : Window w e n)
    (starts : List Nat) (room : ∀ i ∈ starts, i+k ≤ n)
    (balanced : ∀ t < k, column e starts t = c) :
    ∃ q, column w starts 0+c = 8^k*q ∧ column w starts k+c = 9^k*q := by
  have scale (t : Nat) (ht : t ≤ k) :
      8^t*(column w starts t+c) = 9^t*(column w starts 0+c) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have link := column_link h starts t (fun i hi => by have := room i hi; omega)
      rw [balanced t (by omega)] at link
      have corrected : 8*(column w starts (t+1)+c) = 9*(column w starts t+c) := by omega
      rw [Nat.pow_succ, Nat.mul_assoc, corrected, Nat.mul_left_comm, ih (by omega)]
      rw [Nat.pow_succ']; ac_rfl
  have endpoint := scale k (Nat.le_refl _)
  have dvd : 8^k ∣ column w starts 0+c :=
    ((by decide : Nat.Coprime 8 9).pow k k).dvd_of_dvd_mul_left ⟨_, endpoint.symm⟩
  obtain ⟨q, hq⟩ := dvd
  refine ⟨q, hq, Nat.mul_left_cancel (Nat.pow_pos (n := k) (by decide : 0<8)) ?_⟩
  rw [endpoint, hq]
  ac_rfl

theorem column_divisor {w e : Nat → Nat} {n k c : Nat} (h : Window w e n)
    (starts : List Nat) (room : ∀ i ∈ starts, i+k ≤ n)
    (balanced : ∀ t < k, column e starts t = c) :
    8^k ∣ column w starts 0+c := by
  obtain ⟨q, start, _⟩ := column_transfer h starts room balanced
  exact ⟨q, start⟩

/-- Three windows from the recorded 60-pair word already impose a lower
bound on every physical seed with the same column totals. -/
theorem three_window_seed_bound {w e : Nat → Nat} {n : Nat} (h : Path w e n)
    (room : 50 ≤ n) (balanced : ∀ t < 12, e (18+t)+e (26+t)+e (38+t) = 2) :
    584494450 ≤ w 0 := by
  have dv := column_divisor (w := w) (e := e) (n := n) (k := 12) (c := 2)
    ⟨h.bit, h.link⟩ [18,26,38] (by intro i hi; simp at hi; omega)
    (fun t ht => by simpa [column, Nat.add_assoc] using balanced t ht)
  simp [column] at dv
  have pos : 0 < w 18 + (w 26+w 38) + 2 := by omega
  have bound := Nat.le_of_dvd pos dv
  have a := (h.growth 0 18 (by omega)).2
  have b := (h.growth 0 26 (by omega)).2
  have c := (h.growth 0 38 (by omega)).2
  simp only [Nat.zero_add, Nat.reducePow, Nat.mul_add, Nat.mul_one] at a b c bound
  omega

/-- Numerator of the summed growth factors in denominator 8^M. -/
def growthNumerator (M : Nat) (starts : List Nat) :=
  (starts.map (fun i => 8^(M-i)*9^i)).sum

private theorem sum_growth {w e : Nat → Nat} {n M : Nat} (h : Path w e n)
    (starts : List Nat) (time : M ≤ n) (room : ∀ i ∈ starts, i ≤ M) :
    8^M*(column w starts 0 + starts.length) ≤ growthNumerator M starts*(w 0+1) := by
  induction starts with
  | nil => simp [column, growthNumerator]
  | cons i rest ih =>
    have hi := room i (by simp)
    have localBound := (h.growth 0 i (by omega)).2
    simp only [Nat.zero_add] at localBound
    have raised := Nat.mul_le_mul_left (8^(M-i)) localBound
    have factor : 8^(M-i)*8^i = 8^M := by rw [← Nat.pow_add, Nat.sub_add_cancel hi]
    rw [← Nat.mul_assoc, factor, ← Nat.mul_assoc] at raised
    have more := ih (fun j hj => room j (by simp [hj]))
    simp only [column, growthNumerator, List.map_cons, List.sum_cons,
      List.length_cons, Nat.add_zero] at *
    rw [Nat.add_mul]
    rw [show w i + (List.map (fun i => w i) rest).sum + (rest.length+1) =
      (w i+1) + ((List.map (fun i => w i) rest).sum+rest.length) by omega, Nat.mul_add]
    exact Nat.add_le_add raised more

/-- The integer weights of the 26-column certificate, starting at index zero. -/
def certificateWeights : List Nat :=
  [9,0,8,2,1,2,2,1,5,3,2,6,2,4,3,2,0,8,7,10,4,0,2,2,2,11,4,13,5,6,4,5,3,4,4]

def certificateStarts : List Nat :=
  certificateWeights.zipIdx.flatMap (fun (weight, start) => List.replicate weight start)

set_option maxRecDepth 8192 in
/-- All physical paths sharing the 26 exact weighted column totals satisfy
this bound, regardless of how the certificate was discovered. -/
theorem weighted_seed_bound {w e : Nat → Nat} {n : Nat} (h : Path w e n)
    (room : 60 ≤ n) (balanced : ∀ t < 26, column e certificateStarts t = 98) :
    132524199861298443249 ≤ w 0 := by
  have within : ∀ i ∈ certificateStarts, i ≤ 34 := by decide
  have dv := column_divisor (w := w) (e := e) (n := n) ⟨h.bit, h.link⟩ certificateStarts
    (fun i hi => by have := within i hi; omega) balanced
  have bound := Nat.le_of_dvd (show 0 < column w certificateStarts 0 + 98 by omega) dv
  have grow := sum_growth h certificateStarts (by omega : 34 ≤ n) within
  rw [show certificateStarts.length = 146 by decide,
    show growthNumerator 34 certificateStarts = 11563892047413368180562937015243044 by decide] at grow
  simp only [Nat.reducePow, Nat.mul_add, Nat.mul_one] at bound grow
  omega

end CollatzPairColumnBalance
