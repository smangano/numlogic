import SmallMachineGrowth

/-!
# Full-integer probes for copy-or-flip scanners, applied to 20358

This generalizes the single-tick reduction for 1494. In each state the
two output bits must be distinct, and zero inputs must flush the scanner.
These conditions make the prefix and cancellation arguments independent
of any restriction on which state lists can occur at the boundary.

The test reads the complete integer at tick n+j on every j-bit extension
through depth k. Those observations are equivalent to the 2^k complete
stack values at tick n, even when the low n bits contain leading zeros.
-/

namespace SmallMachineProbe
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)

structure CopyFlip (c : Nat) : Prop where
  flushes : Flushes c
  bits : ∀ q b d, out c q b = out c q d → b = d

/-- Agreement on every initial extension of length at most k. -/
def Agree (c n x z k : Nat) : Prop :=
  ∀ j, j ≤ k → ∀ t, t < 2^j →
    run c (x + 2^n*t) (n+j) = run c (z + 2^n*t) (n+j)

def Sufficient (c k : Nat) : Prop :=
  ∀ n x z, x < 2^n → z < 2^n → Agree c n x z k → ∀ d, Agree c n x z d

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

variable {c : Nat} (cfg : CopyFlip c)
include cfg

/-- Copying or complementing a bit preserves the first place of disagreement. -/
theorem scan_prefix (m : Nat) (q : State) (x y : Nat) :
    scan c q x % 2^m = scan c q y % 2^m ↔ x % 2^m = y % 2^m := by
  induction m generalizing q x y with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    have hx : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have hy : out c q (low y) < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.pow_succ', split_mod, split_mod 2 _ x, scan_step cfg.flushes q x, scan_step cfg.flushes q y,
      show (out c q (low x) + 2 * scan c (next c q (low x)) (x/2))%2 =
        out c q (low x) by omega,
      show (out c q (low y) + 2 * scan c (next c q (low y)) (y/2))%2 =
        out c q (low y) by omega,
      show (out c q (low x) + 2 * scan c (next c q (low x)) (x/2))/2 =
        scan c (next c q (low x)) (x/2) by omega,
      show (out c q (low y) + 2 * scan c (next c q (low y)) (y/2))/2 =
        scan c (next c q (low y)) (y/2) by omega]
    constructor
    · rintro ⟨e,h⟩
      have bit := cfg.bits _ _ _ e
      rw [bit] at h
      exact ⟨congrArg Fin.val bit, (ih _ _ _).mp h⟩
    · rintro ⟨e,h⟩
      rw [show low x = low y from Fin.ext e]
      exact ⟨rfl,(ih _ _ _).mpr h⟩

/-- Every stack preserves the exact position of the first differing bit. -/
theorem stack_prefix (u : List State) (m x y : Nat) :
    stack c u x % 2^m = stack c u y % 2^m ↔ x % 2^m = y % 2^m := by
  induction u generalizing x y with
  | nil => rfl
  | cons q qs ih => exact (ih _ _).trans (scan_prefix cfg m q x y)

theorem stack_injective (u : List State) : Function.Injective (stack c u) := by
  intro x y e
  have h : x + y < 2^(x+y) := Nat.lt_two_pow_self
  have eq := (stack_prefix cfg u (x+y) x y).mp (by rw [e])
  rwa [Nat.mod_eq_of_lt (by omega : x < 2^(x+y)),
    Nat.mod_eq_of_lt (by omega : y < 2^(x+y))] at eq

/-- The dropped bits cause no ambiguity within a fixed low-bit class. -/
theorem run_injective_of_mod {k x y : Nat} (lo : x % 2^k = y % 2^k)
    (e : run c x k = run c y k) : x = y := by
  have step (a : Nat) : run c a k = stack c (start c (a % 2^k) k) (a / 2^k) := by
    have h := start_eq cfg.flushes (a % 2^k) (a / 2^k) k
    rwa [Nat.mod_add_div, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.zero_add] at h
  rw [step x, step y, lo] at e
  have hi := stack_injective cfg _ e
  have recx := Nat.mod_add_div x (2^k)
  rwa [lo, hi, Nat.mod_add_div, eq_comm] at recx

omit cfg in
private theorem split_bit (x y m : Nat) :
    x % 2^(m+1) = y % 2^(m+1) ↔
    x % 2^m = y % 2^m ∧ x / 2^m % 2 = y / 2^m % 2 := by
  rw [Nat.pow_succ, split_mod]

/-- The two stacks agree on the shorter input. On a lift of that input
their next output bits either both stay the same or both flip. -/
private theorem lift_prefix {u v : List State} {t m : Nat}
    (e : stack c u (t % 2^m) = stack c v (t % 2^m)) :
    stack c u t % 2^(m+1) = stack c v t % 2^(m+1) := by
  have lo (w : List State) :=
    (stack_prefix cfg w m t (t % 2^m)).mpr (Nat.mod_mod _ _).symm
  have hu := lo u
  have hv := lo v
  have hi := (stack_prefix cfg u (m+1) t (t % 2^m)).trans
    (stack_prefix cfg v (m+1) t (t % 2^m)).symm
  rw [e] at hu hi
  rw [split_bit, split_bit _ (stack c v (t % 2^m)) _] at hi
  rw [split_bit]
  exact ⟨hu.trans hv.symm, by omega⟩

/-- Compare complete outputs at tick n instead of a family of later ticks. -/
theorem agree_iff_stack {n x z k : Nat} (hx : x < 2^n) (hz : z < 2^n) :
    Agree c n x z k ↔
    ∀ t < 2^k, stack c (start c x n) t = stack c (start c z n) t := by
  have cut (a : Nat) (ha : a < 2^n) (j t : Nat) :
      run c (a + 2^n*t) (n+j) = run c (stack c (start c a n) t) j := by
    rw [run_add, start_eq cfg.flushes, Nat.div_eq_of_lt ha, Nat.zero_add]
  constructor
  · induction k with
    | zero =>
      intro h t ht
      have e := h 0 (by decide) t ht
      rw [cut x hx, cut z hz] at e
      exact e
    | succ k ih =>
      intro h t ht
      have lower : Agree c n x z k := fun j hj => h j (by omega)
      have lo := ih lower (t % 2^k) (Nat.mod_lt _ (Nat.two_pow_pos _))
      apply run_injective_of_mod cfg (lift_prefix cfg lo)
      rw [← cut x hx, ← cut z hz]
      exact h _ (by omega) t ht
  · intro h j hj t ht
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [cut x hx, cut z hz, h t (Nat.lt_of_lt_of_le ht bound)]

/-- The exact goal is equality of the two functions. Equality of the
lists of states is a sufficient, possibly stronger condition. -/
theorem sufficient_iff_stack_eq (k : Nat) :
    Sufficient c k ↔ ∀ n x z, x < 2^n → z < 2^n →
      (∀ t < 2^k, stack c (start c x n) t = stack c (start c z n) t) →
      stack c (start c x n) = stack c (start c z n) := by
  constructor
  · intro h n x z hx hz e
    funext t
    have hd := h n x z hx hz ((agree_iff_stack cfg hx hz).mpr e) t
    exact (agree_iff_stack cfg hx hz).mp hd t Nat.lt_two_pow_self
  · intro h n x z hx hz e d
    apply (agree_iff_stack cfg hx hz).mpr
    intro t _
    exact congrFun (h n x z hx hz ((agree_iff_stack cfg hx hz).mp e)) t

end SmallMachineProbe

namespace SmallMachine20358
open SmallMachineSlow SmallMachineGrowth

theorem copyFlip : SmallMachineProbe.CopyFlip 20358 := by
  constructor <;> decide +kernel

/-- Agreement on every initial extension of length at most k. -/
def Agree (n x z k : Nat) : Prop :=
  ∀ j, j ≤ k → ∀ t, t < 2^j →
    run 20358 (x + 2^n*t) (n+j) = run 20358 (z + 2^n*t) (n+j)

def Sufficient (k : Nat) : Prop :=
  ∀ n x z, x < 2^n → z < 2^n → Agree n x z k → ∀ d, Agree n x z d

theorem scan_prefix (m : Nat) (q : State) (x y : Nat) :
    scan 20358 q x % 2^m = scan 20358 q y % 2^m ↔ x % 2^m = y % 2^m :=
  SmallMachineProbe.scan_prefix copyFlip m q x y

theorem stack_prefix (u : List State) (m x y : Nat) :
    stack 20358 u x % 2^m = stack 20358 u y % 2^m ↔ x % 2^m = y % 2^m :=
  SmallMachineProbe.stack_prefix copyFlip u m x y

theorem stack_injective (u : List State) : Function.Injective (stack 20358 u) :=
  SmallMachineProbe.stack_injective copyFlip u

theorem run_injective_of_mod {k x y : Nat} (lo : x % 2^k = y % 2^k)
    (e : run 20358 x k = run 20358 y k) : x = y :=
  SmallMachineProbe.run_injective_of_mod copyFlip lo e

theorem agree_iff_stack {n x z k : Nat} (hx : x < 2^n) (hz : z < 2^n) :
    Agree n x z k ↔
    ∀ t < 2^k, stack 20358 (start 20358 x n) t = stack 20358 (start 20358 z n) t :=
  SmallMachineProbe.agree_iff_stack (k := k) copyFlip hx hz

theorem sufficient_iff_stack_eq (k : Nat) :
    Sufficient k ↔ ∀ n x z, x < 2^n → z < 2^n →
      (∀ t < 2^k, stack 20358 (start 20358 x n) t = stack 20358 (start 20358 z n) t) →
      stack 20358 (start 20358 x n) = stack 20358 (start 20358 z n) :=
  SmallMachineProbe.sufficient_iff_stack_eq copyFlip k

end SmallMachine20358
