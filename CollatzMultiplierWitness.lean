import CollatzMultiplierCore

/-!
# Balanced parity words for any odd multiplier at least three

Append one bit at a time to prescribe the next parity. Appending OE or EO
adds one odd step in either case, and the endpoint reveals the last choice
modulo the multiplier. Its predecessor recovers the earlier endpoint.
-/

namespace CollatzMultiplier

/-- The undetermined high word is multiplied by the odd-step scale. -/
theorem iterate_lift (a x z k : Nat) (ha : a%2=1) :
    iterate a (x+2^k*z) k = iterate a x k + a^(oddCount a x k)*z := by
  induction k generalizing x z with
  | zero => simp [iterate, oddCount]
  | succ k ih =>
    rw [iterate, iterate, oddCount, Nat.pow_succ', Nat.mul_assoc,
      step_add _ _ _ ha, Nat.mul_left_comm _ (2^k), ih, Nat.pow_add]
    split <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem count_lift (a x z k : Nat) (ha : a%2=1) :
    oddCount a (x+2^k*z) k = oddCount a x k := by
  induction k generalizing x z with
  | zero => rfl
  | succ k ih =>
    rw [oddCount, oddCount, Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left,
      step_add _ _ _ ha, Nat.mul_left_comm _ (2^k), ih]

private theorem last_step (a x k : Nat) :
    iterate a x (k+1) = step a (iterate a x k) ∧
    oddCount a x (k+1) = oddCount a x k + (if iterate a x k % 2 = 0 then 0 else 1) := by
  induction k generalizing x with
  | zero => simp [iterate, oddCount]
  | succ k ih =>
    refine ⟨(ih (step a x)).1, ?_⟩
    have h := congrArg ((if x%2=0 then 0 else 1) + ·) (ih (step a x)).2
    simp only [← Nat.add_assoc] at h
    exact h

private theorem odd_eq (a x : Nat) (ha : a%2=1) (hx : x%2=1) :
    2 * step a x = a*x+1 := by
  have mod : a*x%2=1 := by rw [Nat.mul_mod, ha, hx]
  rw [step, if_neg (by omega)]
  omega

private theorem even_eq (a x : Nat) (hx : x%2=0) : 2 * step a x = x := by
  rw [step, if_pos hx]
  omega

/-- Choose one more bit so the next branch is exactly b. A small
endpoint stays smaller than the new odd-step scale. -/
private theorem append (a p k b : Nat) (ha : a%2=1) (big : 3 ≤ a) (hb : b < 2)
    (fit : p < 2^k) (bound : iterate a p k < a^oddCount a p k) :
    ∃ q, q < 2^(k+1) ∧ q%2^k = p ∧ iterate a q k % 2 = b ∧
      oddCount a q (k+1) = oddCount a p k + b ∧
      iterate a q (k+1) < a^oddCount a q (k+1) := by
  let z := if iterate a p k % 2 = b then 0 else 1
  let q := p+2^k*z
  have odd : a^oddCount a p k % 2 = 1 := by rw [Nat.pow_mod, ha]; simp
  have small : q < 2^(k+1) := by
    unfold q z
    rw [Nat.pow_succ]
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
  have lift : iterate a q k = iterate a p k + a^oddCount a p k*z :=
    iterate_lift a p z k ha
  have low : iterate a q k % 2 = b := by
    rw [lift]
    unfold z
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
  have high : iterate a q k < 2*a^oddCount a p k := by
    rw [lift]
    unfold z
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
  have cnt : oddCount a q (k+1) = oddCount a p k + b := by
    rw [(last_step a q k).2, low, count_lift a p z k ha]
    split <;> omega
  refine ⟨q, small, ?_, low, cnt, ?_⟩
  · unfold q
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit]
  · rw [(last_step a q k).1, cnt]
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · have := even_eq a _ low
      rw [Nat.add_zero]
      omega
    · have := odd_eq _ _ ha low
      have h := Nat.mul_le_mul_left a (show iterate a q k + 1 ≤ 2*a^oddCount a p k from high)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm a 2] at h
      rw [Nat.pow_succ']
      omega

private theorem read_lift (a x k d : Nat) (ha : a%2=1) :
    iterate a x k % a^oddCount a (x%2^(k+d)) k =
      iterate a (x%2^(k+d)) k % a^oddCount a (x%2^(k+d)) k ∧
    iterate a x k % 2^d = iterate a (x%2^(k+d)) k % 2^d := by
  have rep : x = x%2^(k+d) + 2^k * (2^d * (x / 2^(k+d))) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mod_add_div]
  have lift := iterate_lift a (x%2^(k+d)) (2^d * (x / 2^(k+d))) k ha
  rw [← rep] at lift
  rw [lift, Nat.add_mul_mod_self_left, Nat.mul_left_comm _ (2^d),
    Nat.add_mul_mod_self_left]
  exact ⟨rfl, rfl⟩

/-- OE contributes a constant 1 and EO contributes 2 in the identity for
four times the endpoint. Reducing the intermediate value modulo the old
scale undoes the two appended digits. -/
private theorem append_pair (a p k i : Nat) (ha : a%2=1) (big : 3 ≤ a)
    (fit : p < 2^k) (bound : iterate a p k < a^oddCount a p k) :
    ∃ q, q < 2^(k+2) ∧ oddCount a q (k+2) = oddCount a p k + 1 ∧
      iterate a q (k+2) < a ^ oddCount a q (k+2) ∧
      4 * iterate a q (k+2) = a * iterate a q k + (1 + i%2) ∧
      iterate a q k % a^oddCount a p k = iterate a p k := by
  obtain ⟨r, fitR, lowR, bitR, countR, boundR⟩ :=
    append a p k (1-i%2) ha big (by omega) fit bound
  obtain ⟨q, fitQ, lowQ, bitQ, countQ, boundQ⟩ :=
    append a r (k+1) (i%2) ha big (by omega) fitR boundR
  have first := (read_lift a q k 1 ha).2
  rw [lowQ, Nat.pow_one, bitR] at first
  rw [(last_step a q k).1] at bitQ
  refine ⟨q, fitQ, by rw [countQ, countR]; omega, boundQ, ?_, ?_⟩
  · rw [(last_step a q (k+1)).1, (last_step a q k).1]
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h
    · have eo := even_eq a _ (bitQ.trans h)
      have oe := odd_eq a _ ha (show iterate a q k % 2 = 1 by omega)
      omega
    · have eo := even_eq a _ (show iterate a q k % 2 = 0 by omega)
      have oe := odd_eq a _ ha (bitQ.trans h)
      have mul := congrArg (a * ·) eo
      simp only [Nat.mul_left_comm a 2] at mul
      omega
  · have recover := (read_lift a q k 0 ha).1
    have low : q%2^k = p := by
      rw [← Nat.mod_mod_of_dvd q (Nat.pow_dvd_pow 2 (show k ≤ k+1 by omega)), lowQ, lowR]
    rwa [Nat.add_zero, low, Nat.mod_eq_of_lt bound] at recover

/-- At width 2m, at least 2^m balanced low words yield distinct
endpoints, all below the common slope a^m. -/
theorem witness (a m : Nat) (ha : a%2=1) (big : 3 ≤ a) :
    ∃ p : Fin (2^m) → Nat,
      (∀ i, p i < 2^(2*m) ∧ oddCount a (p i) (2*m) = m ∧ iterate a (p i) (2*m) < a^m) ∧
      Function.Injective (fun i => iterate a (p i) (2*m)) := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_zero]
    exact ⟨fun _ => 0, fun _ => ⟨Nat.zero_lt_one, rfl, Nat.zero_lt_one⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨p, fit, inj⟩ := ih
    let parent (i : Fin (2^(m+1))) : Fin (2^m) :=
      ⟨i.val / 2, by have h := i.isLt; have := Nat.pow_succ 2 m; omega⟩
    have pair (i : Fin (2^(m+1))) :=
      append_pair a _ _ i.val ha big (fit (parent i)).1 (by
        rw [(fit (parent i)).2.1]
        exact (fit (parent i)).2.2)
    let q := fun i => Classical.choose (pair i)
    have spec (i) := Classical.choose_spec (pair i)
    rw [Nat.mul_succ]
    refine ⟨q, ?_, ?_⟩
    · intro i
      have cnt := (spec i).2.1.trans (congrArg Nat.succ (fit (parent i)).2.1)
      exact ⟨(spec i).1, cnt, Nat.lt_of_lt_of_le (spec i).2.2.1 (Nat.le_of_eq (congrArg (a ^ ·) cnt))⟩
    · intro i j eq
      have ei := (spec i).2.2.2.1
      have ej := (spec j).2.2.2.1
      change iterate a (q i) (2*m+2) = iterate a (q j) (2*m+2) at eq
      unfold q at eq
      have e : a * iterate a (q i) (2*m) + (1+i.val%2) =
          a * iterate a (q j) (2*m) + (1+j.val%2) :=
        ei.symm.trans ((congrArg (4 * ·) eq).trans ej)
      have bit : i.val%2 = j.val%2 := by
        have mod := congrArg (· % a) e
        simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show 1+i.val%2 < a by omega),
          Nat.mod_eq_of_lt (show 1+j.val%2 < a by omega)] at mod
        omega
      have same : iterate a (q i) (2*m) = iterate a (q j) (2*m) :=
        Nat.eq_of_mul_eq_mul_left (show a > 0 by omega) (by omega)
      have r (l) : iterate a (q l) (2*m) % a^m = iterate a (p (parent l)) (2*m) := by
        simpa only [q, (fit (parent l)).2.1] using (spec l).2.2.2.2
      have prev : parent i = parent j := inj ((r i).symm.trans (by rw [same, r j]))
      have half : i.val/2 = j.val/2 := congrArg Fin.val prev
      exact Fin.ext (by omega)

end CollatzMultiplier
