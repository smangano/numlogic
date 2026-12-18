import CollatzPairWindows
import CollatzPairScale

/-! Three aligned-pair paths encode the full rounding map by splitting each
rounding digit into its three binary digits.  The decomposition of a starting
residue is unique at every precision and commutes with restriction of width. -/

namespace CollatzPairBitPlanes

open CollatzPairWindows

abbrev Stream := Nat → Nat

def mix (x y z : Nat) := x + 2*y + 4*z

open CollatzPairScale (orbit digit)

/-- A trajectory of the full rounding map, with its octal rounding digits. -/
structure FullWindow (w d : Stream) (n : Nat) : Prop where
  small : ∀ i < n, d i < 8
  link : ∀ i < n, 8*w (i+1) = 9*w i + d i

theorem orbit_window (x n : Nat) : FullWindow (orbit x) (fun i => digit (orbit x i)) n := by
  exact ⟨fun i _ => Nat.lt_succ_of_le (CollatzPairScale.rounding (orbit x i)).2,
    fun i _ => (CollatzPairScale.rounding (orbit x i)).1⟩

theorem mix_windows {w x y a b c : Stream} {n : Nat}
    (h : Window w a n) (j : Window x b n) (k : Window y c n) :
    FullWindow (fun i => mix (w i) (x i) (y i)) (fun i => mix (a i) (b i) (c i)) n := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> unfold mix
  · have := h.bit i hi; have := j.bit i hi; have := k.bit i hi; omega
  · have := h.link i hi; have := j.link i hi; have := k.link i hi; omega

private theorem FullWindow.lift {u e : Stream} {n : Nat} (h : FullWindow u e n) (q : Nat) :
    FullWindow (fun i => u i + modulus n i*q) e n := by
  refine ⟨h.small, fun i hi => ?_⟩
  simp only [Nat.mul_add, ← Nat.mul_assoc, transport hi, h.link i hi]
  omega

private theorem same_digits {u v e f : Stream} {n : Nat}
    (hu : FullWindow u e n) (hv : FullWindow v f n)
    (eq : u 0 % 8^n = v 0 % 8^n) : ∀ i < n, e i = f i := by
  let a := fun i => u i + modulus n i*(v 0 / 8^n)
  let b := fun i => v i + modulus n i*(u 0 / 8^n)
  have ha : FullWindow a e n := hu.lift _
  have hb : FullWindow b f n := hv.lift _
  have same (i : Nat) (hi : i ≤ n) : a i = b i := by
    induction i with
    | zero =>
      have := Nat.mod_add_div (u 0) (8^n)
      have := Nat.mod_add_div (v 0) (8^n)
      simp only [a, b, modulus_zero]
      omega
    | succ i ih =>
      have := ha.link i hi; have := hb.link i hi
      have := ha.small i hi; have := hb.small i hi
      specialize ih (by omega)
      omega
  intro i hi
  have := ha.link i hi; have := hb.link i hi
  have := same i (by omega); have := same (i+1) hi
  omega

private theorem initial_mod {u v e f : Stream} {n : Nat}
    (hu : FullWindow u e n) (hv : FullWindow v f n)
    (eq : ∀ i < n, e i = f i) : u 0 % 8^n = v 0 % 8^n := by
  have divides (a b p q : Stream) (ha : FullWindow a p n) (hb : FullWindow b q n)
      (matchDigits : ∀ i < n, p i = q i) : 8^n ∣ a 0-b 0 := by
    have scale (i : Nat) (hi : i ≤ n) : 8^i*(a i-b i) = 9^i*(a 0-b 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have step : 8*(a (i+1)-b (i+1)) = 9*(a i-b i) := by
          rw [Nat.mul_sub, ha.link i hi, hb.link i hi, matchDigits i hi,
            Nat.add_sub_add_right, Nat.mul_sub]
        rw [Nat.pow_succ, Nat.mul_assoc, step, Nat.mul_left_comm, ih (by omega)]
        rw [Nat.pow_succ']; ac_rfl
    exact ((by decide : Nat.Coprime 8 9).pow n n).dvd_of_dvd_mul_left
      ⟨_, (scale n (Nat.le_refl _)).symm⟩
  have direction (a b : Nat) (le : b ≤ a) (dv : 8^n ∣ a-b) : a%8^n = b%8^n := by
    obtain ⟨r, hr⟩ := dv
    rw [show a = b+8^n*r by omega, Nat.add_mul_mod_self_left]
  by_cases le : v 0 ≤ u 0
  · exact direction _ _ le (divides _ _ _ _ hu hv eq)
  · exact (direction _ _ (by omega) (divides _ _ _ _ hv hu (fun i hi => (eq i hi).symm))).symm

/-- The canonical representative of a digit lane at width n. -/
noncomputable def lane (x n j : Nat) : Stream := Classical.choose
  (normal_form (fun i => digit (orbit x i)/2^j%2) n (fun i _ => by dsimp; omega))

theorem lane_canonical (x n j : Nat) :
    Canonical (lane x n j) (fun i => digit (orbit x i)/2^j%2) n :=
  (Classical.choose_spec (normal_form (fun i => digit (orbit x i)/2^j%2) n (fun i _ => by dsimp; omega))).1

/-- Reduction to any shorter width preserves exactly the decoded lane. -/
theorem lane_restrict (x j m n : Nat) (mn : m ≤ n) :
    lane x n j 0 % 8^m = lane x m j 0 := by
  have h := lane_canonical x n j
  rw [← modulus_zero m]
  exact (lane_canonical x m j).residue
    ⟨fun i hi => h.bit i (by omega), fun i hi => h.link i (by omega)⟩ (Nat.zero_le m)

/-- The three decoded aligned-pair residues give back every starting residue. -/
theorem three_lane_tiling (x n : Nat) :
    mix (lane x n 0 0) (lane x n 1 0) (lane x n 2 0) % 8^n = x % 8^n := by
  apply initial_mod (mix_windows (lane_canonical x n 0).toWindow
    (lane_canonical x n 1).toWindow (lane_canonical x n 2).toWindow) (orbit_window x n)
  intro i hi
  have := (orbit_window x n).small i hi
  simp only [mix, Nat.pow_zero, Nat.div_one, Nat.pow_one, Nat.reducePow] at *
  omega

/-- Every triple of aligned paths with this weighted starting residue agrees
with the three decoded lanes modulo the full width. -/
theorem three_lane_unique {a b c u v w : Stream} {x n : Nat}
    (ha : Window a u n) (hb : Window b v n) (hc : Window c w n)
    (eq : mix (a 0) (b 0) (c 0)%8^n = x%8^n) :
    a 0%8^n = lane x n 0 0 ∧ b 0%8^n = lane x n 1 0 ∧ c 0%8^n = lane x n 2 0 := by
  have digits := same_digits (mix_windows ha hb hc) (orbit_window x n) eq
  have recover (i : Nat) (hi : i < n) :
      u i = digit (orbit x i)%2 ∧ v i = digit (orbit x i)/2%2 ∧
      w i = digit (orbit x i)/4%2 := by
    have := digits i hi
    have := ha.bit i hi; have := hb.bit i hi; have := hc.bit i hi
    simp only [mix] at *; omega
  have each (j : Nat) (r p : Stream) (hr : Window r p n)
      (same : ∀ i < n, p i = digit (orbit x i)/2^j%2) : r 0%8^n = lane x n j 0 := by
    rw [← modulus_zero n]
    apply (lane_canonical x n j).residue (hi := Nat.zero_le n)
    exact ⟨fun i hi => by rw [← same i hi]; exact hr.bit i hi,
      fun i hi => by rw [← same i hi]; exact hr.link i hi⟩
  exact ⟨each 0 _ _ ha (fun i hi => by simpa using (recover i hi).1),
    each 1 _ _ hb (fun i hi => by simpa using (recover i hi).2.1),
    each 2 _ _ hc (fun i hi => by simpa using (recover i hi).2.2)⟩

end CollatzPairBitPlanes
