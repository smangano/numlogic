import SmallMachineBound
import SmallMachineRegular

/-!
# Copy-flip without the shift

Keep the first output bit of table 1494. The resulting map A has two
clocks. Width decreases by one modulo three at each step on a positive
input. Every m-bit prefix returns after 2^m steps. Since three divides
no power of two, these returns force new high bits to appear.

All results about iteration in this file concern A. The shifted machine
has tick 1494 x = A x / 2.
-/

namespace SmallMachineCopyRaw

open SmallMachineSlow SmallMachineBound
open SmallMachineRegular (width width_pos width_one)

def A (x : Nat) := scan 1494 0 x

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => A (orbit x t)

theorem hf : Flushes 1494 := by decide

theorem orbit_add (x t u : Nat) : orbit x (t+u) = orbit (orbit x t) u := by
  induction u <;> simp_all [orbit]

/-! ## The width clock -/

private theorem one (q : State) :
    (q = 0 ∧ scan 1494 q 1 = 7) ∨ (q ≠ 0 ∧ scan 1494 q 1 = 0) := by
  exact (by decide +kernel : ∀ s : State,
    (s = 0 ∧ scan 1494 s 1 = 7) ∨ (s ≠ 0 ∧ scan 1494 s 1 = 0)) q

/-- Reading a final one from state zero adds two high bits. Otherwise
that one disappears, and the transition into its state emitted a one. -/
theorem scan_width (q : State) (x : Nat) (hx : 0 < x) :
    width (scan 1494 q x) = width x + 2 ∨
      width (scan 1494 q x) + 1 = width x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases h : x = 1
    · subst x
      rcases one q with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> decide +kernel
    let r := next 1494 q (low x)
    let b := out 1494 q (low x)
    have bit : b < 2 := Nat.mod_lt _ (by decide)
    have hp : 0 < x/2 := by omega
    have step := ih (x/2) (by omega) r hp
    rw [scan_step hf, width.eq_1 x, if_neg (by omega)]
    change width (b + 2 * scan 1494 r (x/2)) = _ ∨
      width (b + 2 * scan 1494 r (x/2)) + 1 = _
    have nz : b + 2 * scan 1494 r (x/2) ≠ 0 := by
      intro eq
      have hz : scan 1494 r (x/2) = 0 := by omega
      have hw : width (scan 1494 r (x/2)) = 0 := by
        rw [hz, width, if_pos rfl]
      have h1 := (width_one hp).mp (by omega)
      rw [h1] at hz
      have hr : r = 0 := (by decide : ∀ s d,
        out 1494 s d = 0 → next 1494 s d = 0) q (low x) (show b = 0 by omega)
      rcases one r with ⟨_,e⟩ | ⟨ne,_⟩
      · omega
      · exact ne hr
    rw [width.eq_1 (b + 2 * _),if_neg nz,
      show (b + 2 * scan 1494 r (x/2))/2 = scan 1494 r (x/2) by omega]
    omega

theorem width_rule {x : Nat} (hx : 0 < x) :
    width (A x) = width x + 2 ∨ width (A x) + 1 = width x :=
  scan_width 0 x hx

theorem A_pos {x : Nat} (hx : 0 < x) : 0 < A x := by
  by_cases h : x = 1
  · subst x; decide +kernel
  have := width_pos.mpr hx
  have := width_one hx
  have := width_rule hx
  exact width_pos.mp (by omega)

theorem orbit_pos {x : Nat} (hx : 0 < x) (t : Nat) : 0 < orbit x t := by
  induction t with
  | zero => exact hx
  | succ t ih => exact A_pos ih

theorem width_clock {x : Nat} (hx : 0 < x) (t : Nat) :
    (width (orbit x t) + t) % 3 = width x % 3 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit]
    have := width_rule (orbit_pos hx t)
    omega

theorem return_mod_three {x i j : Nat} (hx : 0 < x) (e : orbit x i = orbit x j) :
    i%3 = j%3 := by
  have a := width_clock hx i
  have b := width_clock hx j
  rw [e] at a
  omega

/-! ## The prefix clock -/

private theorem split_mod (a b x y : Nat) :
    x % (a*b) = y % (a*b) ↔ x%a = y%a ∧ x/a%b = y/a%b := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y,
    ← Nat.mod_mul_right_mod x a b, ← Nat.mod_mul_right_mod y a b]
  constructor
  · intro e; rw [e]; exact ⟨rfl,rfl⟩
  rintro ⟨lo,hi⟩
  have e := Nat.div_add_mod (x%(a*b)) a
  rw [hi,lo] at e
  exact e.symm.trans (Nat.div_add_mod _ _)

theorem scan_prefix (m : Nat) (q : State) (x y : Nat) :
    scan 1494 q x % 2^m = scan 1494 q y % 2^m ↔ x % 2^m = y % 2^m := by
  induction m generalizing q x y with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have injective : ∀ q b d, out 1494 q b = out 1494 q d → b = d := by decide
    have hx : out 1494 q (low x) < 2 := Nat.mod_lt _ (by decide)
    have hy : out 1494 q (low y) < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.pow_succ', split_mod, split_mod 2 _ x, scan_step hf q x, scan_step hf q y,
      show (out 1494 q (low x) + 2 * scan 1494 (next 1494 q (low x)) (x/2))%2 =
        out 1494 q (low x) by omega,
      show (out 1494 q (low y) + 2 * scan 1494 (next 1494 q (low y)) (y/2))%2 =
        out 1494 q (low y) by omega,
      show (out 1494 q (low x) + 2 * scan 1494 (next 1494 q (low x)) (x/2))/2 =
        scan 1494 (next 1494 q (low x)) (x/2) by omega,
      show (out 1494 q (low y) + 2 * scan 1494 (next 1494 q (low y)) (y/2))/2 =
        scan 1494 (next 1494 q (low y)) (y/2) by omega]
    constructor
    · rintro ⟨e,h⟩
      have bit := injective _ _ _ e
      rw [bit] at h
      exact ⟨congrArg Fin.val bit, (ih _ _ _).mp h⟩
    · rintro ⟨e,h⟩
      rw [show low x = low y from Fin.ext e]
      exact ⟨rfl,(ih _ _ _).mpr h⟩

theorem orbit_prefix (m t x y : Nat) :
    orbit x t % 2^m = orbit y t % 2^m ↔ x % 2^m = y % 2^m := by
  induction t with
  | zero => rfl
  | succ t ih => exact (scan_prefix m 0 _ _).trans ih

/-- Two lifts of a given prefix are either both fixed or interchanged.
Thus two successive returns restore one more bit. -/
theorem prefix_return (m x : Nat) : orbit x (2^m) % 2^m = x % 2^m := by
  induction m generalizing x with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    let y := orbit x (2^m)
    let z := orbit y (2^m)
    have same : z % 2^(m+1) = y % 2^(m+1) ↔ y % 2^(m+1) = x % 2^(m+1) :=
      orbit_prefix _ _ y x
    have hxy : y % 2^m = x % 2^m := ih x
    have hyz : z % 2^m = y % 2^m := ih y
    rw [Nat.pow_succ, Nat.mul_two (2^m),orbit_add]
    change z % (2^m+2^m) = x % (2^m+2^m)
    rw [← Nat.mul_two, split_mod]
    rw [Nat.pow_succ,split_mod,split_mod _ _ y x] at same
    exact ⟨hyz.trans hxy, by omega⟩

/-- The two clocks force the state high at a specific time. -/
theorem power_record {x m : Nat} (hx : 0 < x) (small : x < 2^m) :
    2^m ≤ orbit x (2^m) := by
  have not_three : 2^m%3 ≠ 0 := by
    clear small
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      omega
  apply Nat.le_of_not_gt
  intro h
  have e := prefix_return m x
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt small] at e
  exact not_three (return_mod_three (i := 2^m) (j := 0) hx e)

theorem no_repeat {x : Nat} (hx : 0 < x) (i j : Nat) (lt : i < j) :
    orbit x i ≠ orbit x j := by
  intro eq
  have seen (t : Nat) : ∃ u < j, orbit x t = orbit x u := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t < j
      · exact ⟨t,h,rfl⟩
      obtain ⟨u,h1,h2⟩ := ih (i+(t-j)) (by omega)
      refine ⟨u,h1,?_⟩
      rw [← h2, orbit_add, eq, ← orbit_add, Nat.add_sub_of_le (by omega : j ≤ t)]
  obtain ⟨b,hb⟩ := finite_max (orbit x) j
  let m := x+b
  have big : m < 2^m := Nat.lt_two_pow_self
  have high := power_record (m := m) hx (by unfold m at *; omega)
  obtain ⟨u,hu,e⟩ := seen (2^m)
  have := hb u hu
  unfold m at *
  omega

/-- Every finite bank of bits eventually ceases to contain the word. -/
theorem escapes {x : Nat} (hx : 0 < x) (b : Nat) :
    ∃ t, ∀ s, t ≤ s → b < orbit x s := by
  have avoids (k : Nat) : ∃ t, ∀ s, t ≤ s → orbit x s ≠ k := by
    by_cases hit : ∃ i, orbit x i = k
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨i+1, fun s hs => Ne.symm (no_repeat hx i s hs)⟩
    exact ⟨0, fun s _ e => hit ⟨s,e⟩⟩
  induction b with
  | zero =>
    obtain ⟨t,ht⟩ := avoids 0
    exact ⟨t,fun s hs => Nat.pos_of_ne_zero (ht s hs)⟩
  | succ b ih =>
    obtain ⟨t,ht⟩ := avoids (b+1)
    obtain ⟨u,hu⟩ := ih
    refine ⟨max t u,fun s hs => ?_⟩
    have := ht s (by omega)
    have := hu s (by omega)
    omega

private theorem fits (y : Nat) : y < 2 ^ width y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hz : y = 0
    · subst y; exact Nat.two_pow_pos _
    have := ih (y/2) (by omega)
    rw [width,if_neg hz,Nat.pow_succ]
    omega

theorem width_escapes {x : Nat} (hx : 0 < x) (b : Nat) :
    ∃ t, ∀ s, t ≤ s → b < width (orbit x s) := by
  obtain ⟨t,ht⟩ := escapes hx (2^b)
  refine ⟨t, fun s hs => Nat.lt_of_not_ge ?_⟩
  intro h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have := fits (orbit x s)
  have := ht s hs
  omega

/-- There are strict width records arbitrarily late in the orbit. -/
theorem late_record {x : Nat} (hx : 0 < x) (t : Nat) :
    ∃ s, t < s ∧ ∀ i < s, width (orbit x i) < width (orbit x s) := by
  obtain ⟨b,hb⟩ := finite_max (fun i => width (orbit x i)) (t+1)
  obtain ⟨s,hs⟩ := width_escapes hx b
  have record (n : Nat) (hn : b < width (orbit x n)) :
      ∃ u, t < u ∧ ∀ i < u, width (orbit x i) < width (orbit x u) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases earlier : ∃ i < n, b < width (orbit x i)
      · obtain ⟨i,hi,h⟩ := earlier
        exact ih i hi h
      refine ⟨n, Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (hb n (by omega)) hn),
        fun i hi => Nat.lt_of_le_of_lt ?_ hn⟩
      exact Nat.le_of_not_gt (fun h => earlier ⟨i,hi,h⟩)
  exact record s (hs s (Nat.le_refl _))

end SmallMachineCopyRaw
