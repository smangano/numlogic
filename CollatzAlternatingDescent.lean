import CollatzPairWindows

/-!
# Downward jumps of ranks for alternating pairs

Each double step at the same phase consists of a label 0 followed by a label 1.
Large finite paths exist for this fixed word, although every positive path ends.
Sampling a long path gives downward jumps of arbitrarily large size inside a
single residue class for every proposed modulus.
-/

namespace CollatzAlternatingDescent

/-- Two actual aligned-pair updates, with labels 0 and 1 in that order. -/
def DoubleStep (x z : Nat) : Prop := ∃ y, 8*y = 9*x ∧ 8*z = 9*y+1

/-- Every finite number of double steps is realizable above any lower bound. -/
theorem arbitrarily_long (length lower : Nat) :
    ∃ v : Nat → Nat, (∀ i, lower ≤ v i) ∧
      ∀ i < length, DoubleStep (v i) (v (i+1)) := by
  let e := fun i : Nat => i % 2
  obtain ⟨r, cr, _⟩ := CollatzPairWindows.normal_form e (2*length) (by
    intro i hi; dsimp [e]; omega)
  let w := fun i => r i + CollatzPairWindows.modulus (2*length) i * lower
  have window : CollatzPairWindows.Window w e (2*length) := cr.toWindow.lift lower
  refine ⟨fun i => w (2*i), ?_, ?_⟩
  · intro i
    have h := Nat.mul_le_mul_right lower (CollatzPairWindows.positive (2*length) (2*i))
    simp only [Nat.one_mul] at h
    dsimp [w]
    omega
  · intro i hi
    have a := window.link (2*i) (by omega)
    have b := window.link (2*i+1) (by omega)
    refine ⟨w (2*i+1), ?_, ?_⟩
    · change 8 * w (2*i+1) = 9 * w (2*i)
      simpa [e] using a
    · change 8 * w (2*(i+1)) = 9 * w (2*i+1)+1
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      simpa [e, Nat.add_mod] using b

private theorem repeat_value (n : Nat) (f : Nat → Nat) (h : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero =>
    have := h 0 (by decide)
    omega
  | succ n ih =>
    by_cases found : ∃ i ≤ n, f i = f (n+1)
    · obtain ⟨i, hi, eq⟩ := found
      exact ⟨i, n+1, by omega, by omega, eq⟩
    · have diff (i : Nat) (hi : i ≤ n) : f i ≠ f (n+1) :=
        fun eq => found ⟨i, hi, eq⟩
      let g := fun i => if f i = n then f (n+1) else f i
      have small (i) (hi : i ≤ n) : g i < n := by
        have := h i (by omega)
        have := h (n+1) (by omega)
        have := diff i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i, j, hij, hj, eq⟩ := ih g small
      refine ⟨i, j, hij, by omega, ?_⟩
      have ni := diff i (by omega)
      have nj := diff j hj
      dsimp [g] at eq
      split at eq <;> split at eq <;> omega

/-- A strict ALT rank has jumps down by more than any fixed gap, at increasing
inputs with equal residues for any prescribed modulus, arbitrarily far out. -/
theorem residue_jumps (f : Nat → Nat)
    (drop : ∀ x z, 8 ≤ x → DoubleStep x z → f z < f x)
    (q lower gap : Nat) (hq : 0 < q) :
    ∃ x y, lower ≤ x ∧ x < y ∧ x % q = y % q ∧ f y + gap < f x := by
  let stride := gap+1
  let length := stride*q
  obtain ⟨v, above, steps⟩ := arbitrarily_long length (lower+8)
  have adjacent (i) (hi : i < length) :
      v i < v (i+1) ∧ f (v (i+1)) < f (v i) := by
    obtain ⟨y, a, b⟩ := steps i hi
    have hx := above i
    exact ⟨by omega, drop _ _ (by omega) ⟨y,a,b⟩⟩
  have compare (i j) (le : i ≤ j) (room : j ≤ length) :
      v i + (j-i) ≤ v j ∧ f (v j) + (j-i) ≤ f (v i) := by
    induction j with
    | zero => simp_all
    | succ j ih =>
      by_cases same : i = j+1
      · simp [same]
      · obtain ⟨inc, dec⟩ := ih (by omega) (by omega)
        obtain ⟨a, b⟩ := adjacent j (by omega)
        omega
  obtain ⟨i,j,lt,le,eq⟩ := repeat_value q (fun k => v (stride*k) % q)
    (fun _ _ => Nat.mod_lt _ hq)
  have sep := Nat.mul_le_mul_left stride lt
  rw [Nat.mul_succ] at sep
  have room := Nat.mul_le_mul_left stride le
  obtain ⟨inc, dec⟩ := compare (stride*i) (stride*j) (by omega) room
  have large : gap < stride := Nat.lt_succ_self _
  refine ⟨v (stride*i), v (stride*j), ?_, ?_, eq, ?_⟩
  · have := above (stride*i); omega
  · omega
  · omega

/-- Even an additive allowance cannot make such a rank eventually
nondecreasing separately on the arithmetic progressions of one modulus. -/
theorem no_bounded_residue_drops (f : Nat → Nat)
    (drop : ∀ x z, 8 ≤ x → DoubleStep x z → f z < f x) :
    ¬ ∃ q lower allowance, 0 < q ∧ ∀ x y, lower ≤ x → x < y →
      x % q = y % q → f x ≤ f y + allowance := by
  rintro ⟨q, lower, allowance, hq, bound⟩
  obtain ⟨x, y, hx, hxy, same, gap⟩ := residue_jumps f drop q lower allowance hq
  exact (Nat.not_le_of_lt gap) (bound _ _ hx hxy same)

end CollatzAlternatingDescent
