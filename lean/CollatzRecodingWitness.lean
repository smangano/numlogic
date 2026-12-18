import CollatzDigitEnvelope

/-!
# Many endpoints with a common odd count

Append either odd-even or even-odd to a parity prefix. Both choices
add one odd tick. The new endpoint determines the choice modulo three,
then determines the old endpoint modulo the old odd-step scale. The
digit envelope makes that residue exact for the old low word.
-/

namespace BooleanMachine

open CollatzDescent CollatzRunDescent CollatzDigitEnvelope

private theorem append_pair (a k i : Nat) (fit : a < 2^k) :
    ∃ b, b < 2^(k+2) ∧ oddCount b (k+2) = oddCount a k + 1 ∧
      4 * iterate b (k+2) = 3 * iterate b k + (1 + i%2) ∧
      iterate b k % 3^oddCount a k = iterate a k := by
  let word := fun t => if t < k then iterate a t % 2 else
    if t = k then 1 - i%2 else i%2
  have bits : ∀ t, word t < 2 := by
    intro t
    unfold word
    split
    · omega
    · split <;> omega
  obtain ⟨b, hb, trace⟩ := parity_prefix_realized word bits (k+2)
  have low : b % 2^k = a := by
    rw [← Nat.mod_eq_of_lt fit] -- reduce the right side to the same width
    exact parity_prefix_injective b a k (fun t ht => by
      simpa [word, ht] using trace t (by omega))
  have lift : b = a + 2^k * (b / 2^k) := by
    simpa only [low] using (Nat.mod_add_div b (2^k)).symm
  have cnt : oddCount b k = oddCount a k := by
    rw [lift, oddCount_add_pow_mul]
  have recover : iterate b k % 3^oddCount a k = iterate a k := by
    rw [lift, iterate_add_pow_mul, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (digit_envelope a k fit)]
  have first : iterate b k % 2 = 1 - i%2 := by
    simpa [word] using trace k (by omega)
  have second : step (iterate b k) % 2 = i%2 := by
    have h := trace (k+1) (by omega)
    rw [iterate_add_steps] at h
    simpa [word, show ¬ k+1 < k by omega] using h
  refine ⟨b, hb, ?_, ?_, recover⟩
  · rw [oddCount_add_steps, cnt]
    simp only [oddCount_succ, oddCount_zero, first, second]
    split <;> split <;> omega
  · rw [iterate_add_steps, iterate_succ, iterate_succ, iterate_zero]
    unfold step at second ⊢
    split <;> split <;> split at second <;> omega

/-- Among the low words of length `2*m`, there are at least `2^m`
distinguishable endpoints after exactly `m` odd and `m` even ticks. -/
theorem recoding_witness (m : Nat) :
    ∃ p : Fin (2^m) → Nat, (∀ i, p i < 2^(2*m) ∧ oddCount (p i) (2*m) = m) ∧
      Function.Injective (fun i => iterate (p i) (2*m)) := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_zero]
    exact ⟨fun _ => 0, fun _ => ⟨Nat.zero_lt_one, rfl⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨p, fit, inj⟩ := ih
    let parent (i : Fin (2^(m+1))) : Fin (2^m) :=
      ⟨i.val / 2, by have h := i.isLt; have := Nat.pow_succ 2 m; omega⟩
    have pair (i : Fin (2^(m+1))) :=
      append_pair _ _ i.val (fit (parent i)).1
    let q := fun i => Classical.choose (pair i)
    have spec (i) := Classical.choose_spec (pair i)
    rw [Nat.mul_succ]
    refine ⟨q, fun i => ⟨(spec i).1, (spec i).2.1.trans
      (congrArg Nat.succ (fit (parent i)).2)⟩, ?_⟩
    intro i j eq
    have ei := (spec i).2.2.1
    have ej := (spec j).2.2.1
    change iterate (q i) (2*m+2) = iterate (q j) (2*m+2) at eq
    unfold q at eq
    have same : iterate (q i) (2*m) = iterate (q j) (2*m) := by unfold q; omega
    have bit : i.val%2 = j.val%2 := by omega
    have r (l) : iterate (q l) (2*m) % 3^m = iterate (p (parent l)) (2*m) := by
      simpa only [q, (fit (parent l)).2] using (spec l).2.2.2
    have prev : parent i = parent j := inj ((r i).symm.trans (by rw [same, r j]))
    have half : i.val/2 = j.val/2 := congrArg Fin.val prev
    exact Fin.ext (by omega)

end BooleanMachine
