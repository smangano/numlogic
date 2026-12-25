import SmallMachineExtension1494
import SmallMachineCopyRaw

/-!
# Move all extension tests for 1494 back to the original cut

The tests append up to k high bits to an initial n-bit row. Agreement
after n+j ticks for every j-bit extension, for all j ≤ k, is equivalent
to equality at tick n for the 2^k inputs to the remaining scanner stacks.
Both comparisons observe complete integers, including the zero tail.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth
open SmallMachinePump (run_add)
open SmallMachineCopyRaw (hf scan_prefix)

/-- Every stack preserves the exact position of the first differing bit. -/
theorem stack_prefix (u : List State) (m x y : Nat) :
    stack 1494 u x % 2^m = stack 1494 u y % 2^m ↔ x % 2^m = y % 2^m := by
  induction u generalizing x y with
  | nil => rfl
  | cons q qs ih => exact (ih _ _).trans (scan_prefix m q x y)

theorem stack_injective (u : List State) : Function.Injective (stack 1494 u) := by
  intro x y e
  have h : x + y < 2^(x+y) := Nat.lt_two_pow_self
  have eq := (stack_prefix u (x+y) x y).mp (by rw [e])
  rwa [Nat.mod_eq_of_lt (by omega : x < 2^(x+y)),
    Nat.mod_eq_of_lt (by omega : y < 2^(x+y))] at eq

/-- The dropped bits cause no ambiguity within a fixed low-bit class. -/
theorem run_injective_of_mod {k x y : Nat} (lo : x % 2^k = y % 2^k)
    (e : run 1494 x k = run 1494 y k) : x = y := by
  have step (a : Nat) : run 1494 a k = stack 1494 (start 1494 (a % 2^k) k) (a / 2^k) := by
    have h := start_eq hf (a % 2^k) (a / 2^k) k
    rwa [Nat.mod_add_div, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.zero_add] at h
  rw [step x, step y, lo] at e
  have hi := stack_injective _ e
  have recx := Nat.mod_add_div x (2^k)
  rwa [lo, hi, Nat.mod_add_div, eq_comm] at recx

private theorem split_bit (x y m : Nat) :
    x % 2^(m+1) = y % 2^(m+1) ↔
    x % 2^m = y % 2^m ∧ x / 2^m % 2 = y / 2^m % 2 := by
  rw [Nat.pow_succ, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y,
    ← Nat.mod_mul_right_mod x (2^m) 2, ← Nat.mod_mul_right_mod y (2^m) 2]
  constructor
  · intro e; exact ⟨by rw [e], by rw [e]⟩
  rintro ⟨lo, hi⟩
  have h := Nat.div_add_mod (x % (2^m*2)) (2^m)
  rw [hi, lo] at h
  exact h.symm.trans (Nat.div_add_mod _ _)

/-- The two stacks agree on the shorter input. On a lift of that input
their next output bits either both stay the same or both flip. -/
private theorem lift_prefix {u v : List State} {t m : Nat}
    (e : stack 1494 u (t % 2^m) = stack 1494 v (t % 2^m)) :
    stack 1494 u t % 2^(m+1) = stack 1494 v t % 2^(m+1) := by
  have lo (w : List State) :=
    (stack_prefix w m t (t % 2^m)).mpr (Nat.mod_mod _ _).symm
  have hu := lo u
  have hv := lo v
  have hi := (stack_prefix u (m+1) t (t % 2^m)).trans
    (stack_prefix v (m+1) t (t % 2^m)).symm
  rw [e] at hu hi
  rw [split_bit, split_bit _ (stack 1494 v (t % 2^m)) _] at hi
  rw [split_bit]
  exact ⟨hu.trans hv.symm, by omega⟩

/-- Compare complete outputs at tick n instead of a family of later ticks. -/
theorem agree_iff_stack {n x z k : Nat} (hx : x < 2^n) (hz : z < 2^n) :
    Agree n x z k ↔
    ∀ t < 2^k, stack 1494 (start 1494 x n) t = stack 1494 (start 1494 z n) t := by
  have cut (a : Nat) (ha : a < 2^n) (j t : Nat) :
      run 1494 (a + 2^n*t) (n+j) = run 1494 (stack 1494 (start 1494 a n) t) j := by
    rw [run_add, start_eq hf, Nat.div_eq_of_lt ha, Nat.zero_add]
  constructor
  · induction k with
    | zero =>
      intro h t ht
      have e := h 0 (by decide) t ht
      rw [cut x hx, cut z hz] at e
      exact e
    | succ k ih =>
      intro h t ht
      have lower : Agree n x z k := fun j hj => h j (by omega)
      have lo := ih lower (t % 2^k) (Nat.mod_lt _ (Nat.two_pow_pos _))
      apply run_injective_of_mod (lift_prefix lo)
      rw [← cut x hx, ← cut z hz]
      exact h _ (by omega) t ht
  · intro h j hj t ht
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [cut x hx, cut z hz, h t (Nat.lt_of_lt_of_le ht bound)]

/-- The exact goal is equality of the two functions. Equality of the
lists of states is a sufficient, possibly stronger condition. -/
theorem sufficient_iff_stack_eq (k : Nat) :
    Sufficient k ↔ ∀ n x z, x < 2^n → z < 2^n →
      (∀ t < 2^k, stack 1494 (start 1494 x n) t = stack 1494 (start 1494 z n) t) →
      stack 1494 (start 1494 x n) = stack 1494 (start 1494 z n) := by
  constructor
  · intro h n x z hx hz e
    funext t
    have hd := h n x z hx hz ((agree_iff_stack hx hz).mpr e) t
    exact (agree_iff_stack hx hz).mp hd t Nat.lt_two_pow_self
  · intro h n x z hx hz e d
    apply (agree_iff_stack hx hz).mpr
    intro t _
    exact congrFun (h n x z hx hz ((agree_iff_stack hx hz).mp e)) t

end SmallMachine1494.Extensions
