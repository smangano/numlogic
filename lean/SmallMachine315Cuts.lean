import SmallMachine315Words

/-!
# Two cuts through the absorption family

The spelling 21 (201)^(n+s) 2012 (1212)^r of Z(n+s+1,4r) leaves
the high word 21 (201)^n after the scanner consumes r copies of 1212,
one 2012 and s copies of 201. All displayed digits are base four.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

/-- The base-four blocks 1212, 2012 and 201, each in low-bit-first order. -/
def uBlock : Word := [0,1, 1,0, 0,1, 1,0]
def vBlock : Word := [0,1, 1,0, 0,0, 0,1]
def wBlock : Word := [1,0, 0,0, 0,1]

/-- The base-four word 21 (201)^n. -/
def topWord : Nat → Nat
  | 0 => 9
  | n+1 => 64 * topWord n + 33

theorem topWord_pos (n : Nat) : 0 < topWord n := by
  cases n <;> simp [topWord]

private theorem core_top (n : Nat) :
    core (n+1) = put vBlock (topWord n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [core, ih, topWord]
    simp only [vBlock, put]
    omega

private theorem top_copies (n s : Nat) :
    topWord (n+s) = put (repeatWord wBlock s) (topWord n) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.add_succ, topWord, ih, repeatWord, put_append]
    simp only [wBlock, put]
    omega

private theorem suffix_copies (r x : Nat) (hx : x % 2 = 0) :
    suffix (4*r) x = put (repeatWord uBlock r) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, suffix, suffix, suffix, suffix, ih, repeatWord, put_append]
    have even : put (repeatWord uBlock r) x % 2 = 0 := by
      cases r with
      | zero => exact hx
      | succ r => simp [repeatWord, uBlock, put]
    rw [even]
    simp only [uBlock, put]
    omega

theorem Z_cut (n s r : Nat) :
    Z (n+s+1) (4*r) =
      put (repeatWord uBlock r ++ vBlock ++ repeatWord wBlock s) (topWord n) := by
  have even : core (n+s+1) % 2 = 0 := by rw [core]; omega
  rw [Z, suffix_copies _ _ even, core_top, top_copies, put_append, put_append]

private theorem core_bounds (h : Nat) :
    2 ^ (6*h+5) ≤ core h ∧ core h < 2 ^ (6*h+6) := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    rw [core, show 6*(h+1)+5 = (6*h+5)+6 by omega,
      show 6*(h+1)+6 = (6*h+6)+6 by omega,
      Nat.pow_add 2 (6*h+5) 6, Nat.pow_add 2 (6*h+6) 6]
    omega

theorem Z_pos (h r : Nat) : 0 < Z h r := by
  cases r with
  | zero => exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (core_bounds h).1
  | succ r => rw [Z, suffix]; omega

theorem Z_width (h : Nat) : (Z h 0).log2 + 1 = 6*h+6 := by
  have eq : (Z h 0).log2 = 6*h+5 :=
    (Nat.log2_eq_iff (Nat.ne_of_gt (Z_pos h 0))).mpr (core_bounds h)
  rw [eq]

end SmallMachine315
