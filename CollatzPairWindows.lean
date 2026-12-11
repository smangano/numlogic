import CollatzBalancedPairs

/-!
# Finite past and future for the aligned (1,2), (2,1) family

At cut i in an n-pair window the modulus is 9^i · 8^(n-i).
A single quotient works at *every* cut. The normalized representatives
may include the algebraic zero path. The condition w(0) ≥ 3 restores
precisely the physical paths of CollatzBalancedPairs.
-/

namespace CollatzPairWindows

open CollatzBalancedPairs

/-- i pairs of past and n-i pairs of future. -/
def modulus (n i : Nat) := 9^i * 8^(n-i)

/-- The equations before imposing a positive odd Collatz input. -/
structure Window (w e : Nat → Nat) (n : Nat) : Prop where
  bit : ∀ i < n, e i ≤ 1
  link : ∀ i < n, 8 * w (i+1) = 9 * w i + e i

/-- The representative with the free high digits set to zero. -/
structure Canonical (r e : Nat → Nat) (n : Nat) : Prop extends Window r e n where
  small : ∀ i ≤ n, r i < modulus n i

variable {w r e : Nat → Nat} {n i : Nat}

@[simp] theorem modulus_zero (n : Nat) : modulus n 0 = 8^n := by simp [modulus]
@[simp] theorem modulus_end (n : Nat) : modulus n n = 9^n := by simp [modulus]

theorem positive (n i : Nat) : 0 < modulus n i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem transport (hi : i < n) : 8 * modulus n (i+1) = 9 * modulus n i := by
  unfold modulus
  rw [show n-i = n-(i+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
  ac_rfl

theorem more_future (hi : i ≤ n) : modulus (n+1) i = modulus n i * 8 := by
  unfold modulus
  rw [show n+1-i = n-i+1 by omega, Nat.pow_succ, Nat.mul_assoc]

theorem more_past (n i : Nat) : modulus (n+1) (i+1) = modulus n i * 9 := by
  simp only [modulus, Nat.succ_sub_succ_eq_sub, Nat.pow_succ]
  ac_rfl

/-- Transport one common free quotient across the whole window. -/
theorem Window.lift (h : Window r e n) (k : Nat) :
    Window (fun i => r i + modulus n i * k) e n := by
  refine ⟨h.bit, fun i hi => ?_⟩
  simp only [Nat.mul_add, ← Nat.mul_assoc, transport hi, h.link i hi]
  omega

theorem Window.agree (hr : Window r e n) (hw : Window w e n)
    (eq : w 0 = r 0) (j : Nat) (le : j ≤ n) : w j = r j := by
  induction j with
  | zero => exact eq
  | succ j ih =>
    have h := hw.link j le
    rw [ih (by omega), ← hr.link j le] at h
    omega

theorem Window.canonical (h : Window r e n) (small : r 0 < 8^n) : Canonical r e n := by
  refine ⟨h, ?_⟩
  intro j le
  induction j with
  | zero => simpa using small
  | succ j ih =>
    have hh := transport (n := n) (i := j) le
    have := h.link j le
    have := h.bit j le
    specialize ih (by omega)
    omega

private theorem endpoint_mod (x n k : Nat) :
    (x + 9^n * k) % 8 = (x + k) % 8 := by
  have one : 9^n%8 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.add_mod, Nat.mul_mod, one, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]

/-- Exactly one new octal digit admits a prescribed next pair. -/
private theorem next_digit (x d n : Nat) :
    ∃ a < 8, ∀ k, (x + 9^n*k + d)%8 = 0 ↔ k%8 = a := by
  refine ⟨(8-(x+d)%8)%8, by omega, ?_⟩
  intro k
  rw [Nat.add_right_comm, endpoint_mod]
  omega

/-- Every word has a normalized representative. Any realization of the
word differs from that representative by the same quotient at all cuts. -/
theorem normal_form (e : Nat → Nat) (n : Nat) (bits : ∀ i < n, e i ≤ 1) :
    ∃ r, Canonical r e n ∧ ∀ w, Window w e n →
      ∃ k, ∀ i ≤ n, w i = r i + modulus n i * k := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ⟨⟨bits, by simp⟩, ?_⟩, ?_⟩
    · intro i _
      exact positive _ _
    · intro w _
      refine ⟨w 0, ?_⟩
      intro i le
      simp [show i = 0 by omega]
  | succ n ih =>
    obtain ⟨r, cr, all⟩ := ih (fun i hi => bits i (by omega))
    obtain ⟨a, ha, test⟩ := next_digit (r n) (e n) n
    let u := fun i => r i + modulus n i * a
    have hu : Window u e n := cr.toWindow.lift a
    have ready : (u n + e n)%8 = 0 := by
      simpa [u] using (test a).mpr (Nat.mod_eq_of_lt ha)
    let v := fun i => if i ≤ n then u i else (9*u n+e n)/8
    have old (i : Nat) (hi : i ≤ n) : v i = u i := if_pos hi
    have hv : Window v e (n+1) := by
      refine ⟨bits, ?_⟩
      intro i hi
      by_cases lt : i < n
      · rw [old _ lt, old i (by omega)]
        exact hu.link i lt
      · rw [show i = n by omega, old n (Nat.le_refl _)]
        have last : v (n+1) = (9*u n+e n)/8 := if_neg (by omega)
        rw [last]
        omega
    have low : v 0 < 8^(n+1) := by
      rw [old 0 (Nat.zero_le _), Nat.pow_succ]
      have h := cr.small 0 (Nat.zero_le _)
      rw [modulus_zero] at h
      have cmp := Nat.mul_le_mul_left (8^n) ha
      rw [Nat.mul_succ] at cmp
      simp only [u, modulus_zero]
      omega
    refine ⟨v, hv.canonical low, ?_⟩
    intro w hw
    obtain ⟨k, wk⟩ := all w ⟨fun i hi => hw.bit i (by omega),
      fun i hi => hw.link i (by omega)⟩
    have congr : k%8 = a := by
      apply (test k).mp
      have endpt := wk n (Nat.le_refl _)
      rw [modulus_end] at endpt
      have := hw.link n (by omega)
      omega
    refine ⟨k/8, (hv.lift (k/8)).agree hw ?_⟩
    change w 0 = v 0 + modulus (n+1) 0 * (k/8)
    rw [wk 0 (Nat.zero_le _), old 0 (Nat.zero_le _), more_future (Nat.zero_le n)]
    have decomp : k = a + 8*(k/8) := by omega
    change r 0 + modulus n 0 * k = r 0 + modulus n 0 * a + modulus n 0 * 8 * (k/8)
    conv => lhs; rw [decomp, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]


/-- The initial high quotient is unchanged when a pair of future
exponents becomes a pair of past exponents. -/
theorem Window.conserved (h : Window w e n) (hi : i ≤ n) :
    w i / modulus n i = w 0 / 8^n := by
  obtain ⟨v, cv, all⟩ := normal_form e n h.bit
  obtain ⟨k, hk⟩ := all w h
  have div (j : Nat) (le : j ≤ n) : w j / modulus n j = k := by
    rw [hk j le, Nat.add_mul_div_left _ _ (positive _ _),
      Nat.div_eq_of_lt (cv.small j le), Nat.zero_add]
  simpa only [modulus_zero] using (div i hi).trans (div 0 (Nat.zero_le _)).symm

theorem Canonical.decompose (c : Canonical r e n) (h : Window w e n) :
    ∃ k, ∀ i ≤ n, w i = r i + modulus n i * k := by
  obtain ⟨v, _, all⟩ := normal_form e n h.bit
  obtain ⟨a, ha⟩ := all r c.toWindow
  obtain ⟨k, hk⟩ := all w h
  have az : a = 0 := by
    have lo := ha 0 (Nat.zero_le _)
    have hi := c.small 0 (Nat.zero_le _)
    have div := Nat.div_eq_of_lt hi
    rw [lo, Nat.add_mul_div_left _ _ (positive _ _)] at div
    exact (Nat.add_eq_zero_iff.mp div).2
  refine ⟨k, fun j hj => ?_⟩
  rw [hk j hj, ha j hj, az, Nat.mul_zero, Nat.add_zero]

theorem Canonical.residue (c : Canonical r e n) (h : Window w e n) (hi : i ≤ n) :
    w i % modulus n i = r i := by
  obtain ⟨k, hk⟩ := c.decompose h
  rw [hk i hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c.small i hi)]

private theorem zero_window (h : Window w e n) (eq : w 0 = 0) (hi : i ≤ n) :
    w i = 0 := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    have := h.link i hi
    have := h.bit i hi
    specialize ih (by omega)
    omega

/-- A positive state at any cut is physical as soon as at least one
pair has been specified. This includes the cut before the first pair. -/
theorem Window.physical (h : Window w e n) (hn : 0 < n) (hi : i ≤ n)
    (pos : 0 < w i) : Path w e n := by
  refine ⟨?_, h.bit, h.link⟩
  have ne : w 0 ≠ 0 := fun eq => Nat.ne_of_gt pos (zero_window h eq hi)
  have := ((rows _ _).mp ⟨_, h.bit 0 hn, h.link 0 hn⟩).1
  omega

/-- The entire cylinder at a cut is one residue class, with just zero
excluded. No lower bound depending on the word is required. -/
theorem Canonical.cut_iff (c : Canonical r e n) (hn : 0 < n) (hi : i ≤ n) (x : Nat) :
    (∃ w, Path w e n ∧ w i = x) ↔ 0 < x ∧ x % modulus n i = r i := by
  constructor
  · rintro ⟨w, h, rfl⟩
    have := h.rise i hi
    exact ⟨by omega, c.residue ⟨h.bit, h.link⟩ hi⟩
  · rintro ⟨pos, rem⟩
    let k := x / modulus n i
    have eq : r i + modulus n i * k = x := by rw [← rem]; exact Nat.mod_add_div _ _
    exact ⟨_, (c.toWindow.lift k).physical hn hi (by simpa only [eq] using pos), eq⟩

/-- Any finite past and future can coexist on physical integer inputs.
The same representative path gives the exact class at *all* cuts. -/
theorem mixed_windows (e : Nat → Nat) (n : Nat) (hn : 0 < n)
    (bits : ∀ j < n, e j ≤ 1) :
    ∃ r, Canonical r e n ∧ ∀ i ≤ n, ∀ x,
      (∃ w, Path w e n ∧ w i = x) ↔ 0 < x ∧ x % (9^i * 8^(n-i)) = r i := by
  obtain ⟨r, c, _⟩ := normal_form e n bits
  exact ⟨r, c, fun _ hi => c.cut_iff hn hi⟩

/-- The cut value determines every label, both backward and forward.
In particular, different words have disjoint classes at a given cut. -/
theorem Window.read_both {v f : Nat → Nat} (hw : Window w e n) (hv : Window v f n)
    (hi : i ≤ n) (eq : w i = v i) : ∀ j < n, e j = f j := by
  have first : w 0 = v 0 := by
    induction i with
    | zero => exact eq
    | succ i ih =>
      have := hw.link i hi
      have := hv.link i hi
      have := hw.bit i hi
      have := hv.bit i hi
      exact ih (by omega) (by omega)
  have same (j : Nat) (le : j ≤ n) : w j = v j := by
    induction j with
    | zero => exact first
    | succ j ih =>
      have := hw.link j le
      have := hv.link j le
      have := hw.bit j le
      have := hv.bit j le
      specialize ih (by omega)
      omega
  intro j hj
  have := hw.link j hj
  have := hv.link j hj
  have := same j (by omega)
  have := same (j+1) hj
  omega

/-- Appending one future pair chooses one octal digit, common to every
old cut. It is fixed by the old terminal representative and the new bit. -/
theorem Canonical.future (c : Canonical r e n) (cw : Canonical w e (n+1)) :
    ∃ a < 8, (r n + a + e n)%8 = 0 ∧
      ∀ i ≤ n, w i = r i + modulus n i * a := by
  obtain ⟨a, ha⟩ := c.decompose (w := w)
    ⟨fun j hj => cw.bit j (by omega), fun j hj => cw.link j (by omega)⟩
  have endpt := ha n (Nat.le_refl _)
  have bound := cw.small n (by omega)
  rw [more_future (Nat.le_refl _)] at bound
  refine ⟨a, Nat.lt_of_mul_lt_mul_left (a := modulus n n) (by omega), ?_, ha⟩
  have := cw.link n (by omega)
  rw [modulus_end] at endpt
  rw [Nat.add_right_comm, ← endpoint_mod _ n, Nat.add_right_comm]
  omega

/-- Prepending one past pair chooses one base-nine digit, also common
to every old cut. Its test reads the old initial representative. -/
theorem Canonical.past {f : Nat → Nat} (c : Canonical r (fun i => f (i+1)) n)
    (cw : Canonical w f (n+1)) :
    ∃ b < 9, (r 0 + 8^n * b + f 0)%9 = 0 ∧
      ∀ i ≤ n, w (i+1) = r i + modulus n i * b := by
  obtain ⟨b, hb⟩ := c.decompose (w := fun j => w (j+1))
    ⟨fun j hj => cw.bit (j+1) (by omega), fun j hj => cw.link (j+1) (by omega)⟩
  have start := hb 0 (Nat.zero_le _)
  have bound := cw.small (0+1) (by omega)
  rw [more_past] at bound
  refine ⟨b, Nat.lt_of_mul_lt_mul_left (a := modulus n 0) (by omega), ?_, hb⟩
  have := cw.link 0 (by omega)
  rw [modulus_zero] at start
  omega


/-- Refining both ends commutes. Given a central window, take its
future extension f, its past extension p, and the joint extension w.
Their common extra digit q at each old cut is the Chinese remainder
of the separate digits a and b. Thus even the high digits are tied
together by the same rule at all cuts. -/
theorem commuting_square {f p : Nat → Nat}
    (c : Canonical r (fun i => e (i+1)) n)
    (cf : Canonical f (fun i => e (i+1)) (n+1))
    (cp : Canonical p e (n+1)) (cw : Canonical w e (n+2)) :
    ∃ a < 8, ∃ b < 9, ∃ q < 72,
      q%8 = a ∧ q%9 = b ∧ q = a + 8*((a+9-b)%9) ∧
      ∀ i ≤ n, f i = r i + modulus n i * a ∧
        p (i+1) = r i + modulus n i * b ∧
        w (i+1) = r i + modulus n i * q := by
  obtain ⟨a, ha, _, right⟩ := c.future cf
  obtain ⟨b, hb, _, left⟩ := c.past cp
  obtain ⟨d, hd, _, afterRight⟩ := cf.past cw
  obtain ⟨g, hg, _, afterLeft⟩ := cp.future cw
  have rfirst (i : Nat) (hi : i ≤ n) :
      w (i+1) = r i + modulus n i * (a + 8*d) := by
    rw [afterRight i (by omega), right i hi, more_future hi, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.add_assoc]
  have lfirst (i : Nat) (hi : i ≤ n) :
      w (i+1) = r i + modulus n i * (b + 9*g) := by
    rw [afterLeft (i+1) (by omega), left i hi, more_past, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.add_assoc]
  have both : a+8*d = b+9*g :=
    Nat.mul_left_cancel (positive n 0) (Nat.add_left_cancel
      ((rfirst 0 (Nat.zero_le _)).symm.trans (lfirst 0 (Nat.zero_le _))))
  exact ⟨a, ha, b, hb, a+8*d, by omega, by omega, by omega, by omega,
    fun i hi => ⟨right i hi, left i hi, rfirst i hi⟩⟩

end CollatzPairWindows
