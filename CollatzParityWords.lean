import CollatzCoalescence
import CollatzMersenneRigidity

namespace CollatzParityWords

open CollatzDescent CollatzRunDescent

/-- A matching endpoint and affine slope certify every lift of a pair
of parity words. The exponent difference is the extra odd-step count
needed by the first input to compensate for the second input's slope. -/
theorem certify_lifts (x y d steps q : Nat)
    (endpoint : iterate x steps = iterate y steps)
    (balance : oddCount x steps = oddCount y steps + d) :
    iterate (x + 2 ^ steps * q) steps =
      iterate (y + 2 ^ steps * (3 ^ d * q)) steps := by
  rw [iterate_add_pow_mul, iterate_add_pow_mul, endpoint, balance,
    Nat.pow_add, Nat.mul_assoc]

set_option maxRecDepth 8192 in
/-- The word synthesized after 64 forced halvings, keeping the first
40 bits of the rational reference whose other orbit stays at -1. -/
theorem nested_gap_twenty_seven (q : Nat) :
    let x := 15535027532253098197282537067293161383 + 2 ^ 124 * q
    iterate x 124 = iterate (3 ^ 27 * x + 2) 124 := by
  dsimp only
  have split : 3 ^ 27 * (15535027532253098197282537067293161383 + 2 ^ 124 * q) + 2 =
      118463866879153026638736458218205334218029110657023 + 2 ^ 124 * (3 ^ 27 * q) := by
    rw [Nat.mul_add]
    calc
      _ = (3 ^ 27 * 15535027532253098197282537067293161383 + 2) +
          2 ^ 124 * (3 ^ 27 * q) := by ac_rfl
      _ = _ := by
        rw [show 3 ^ 27 * 15535027532253098197282537067293161383 + 2 =
          118463866879153026638736458218205334218029110657023 by decide]
  rw [split]
  exact certify_lifts _ _ 27 124 q (by decide) (by decide)

/-- A pair of words that sends `(x, 9*x+1)` back to that relation in
reverse order lifts to every input with the same parity prefix. -/
private theorem lift_swapped_pair (x steps b scale q : Nat)
    (leftEndpoint : iterate x steps = 9*b+1)
    (rightEndpoint : iterate (9*x+1) steps = b)
    (leftSlope : 3^oddCount x steps = 81*scale)
    (rightSlope : 3^oddCount (9*x+1) steps = scale) :
    iterate (x+2^steps*q) steps = 9*(b+9*scale*q)+1 ∧
      iterate (9*(x+2^steps*q)+1) steps = b+9*scale*q := by
  have split : 9*(x+2^steps*q)+1 = (9*x+1)+2^steps*(9*q) := by
    rw [Nat.mul_add]
    ac_rfl
  constructor
  · rw [iterate_add_pow_mul, leftEndpoint, leftSlope, Nat.mul_add, show 81 = 9*9 by decide]
    ac_rfl
  · rw [split, iterate_add_pow_mul, rightEndpoint, rightSlope]
    ac_rfl

theorem six_step_contracting_return (q : Nat) :
    let x := 7 + 64*q
    let b := 1 + 9*q
    iterate x 6 = 9*b+1 ∧ iterate (9*x+1) 6 = b ∧ b < x := by
  dsimp only
  obtain ⟨left, right⟩ := lift_swapped_pair 7 6 1 1 q
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨left, right, by omega⟩

theorem eight_step_contracting_return (q : Nat) :
    let x := 123 + 256*q
    let b := 13 + 27*q
    iterate x 8 = 9*b+1 ∧ iterate (9*x+1) 8 = b ∧ b < x := by
  dsimp only
  obtain ⟨left, right⟩ := lift_swapped_pair 123 8 13 3 q
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨left, right, by omega⟩

theorem eleven_step_expanding_return (q : Nat) :
    let x := 767 + 2048*q
    let b := 820 + 2187*q
    iterate x 11 = 9*b+1 ∧ iterate (9*x+1) 11 = b ∧ x < b := by
  dsimp only
  obtain ⟨left, right⟩ := lift_swapped_pair 767 11 820 243 q
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨left, right, by omega⟩

theorem twelve_step_expanding_return (q : Nat) :
    let x := 511 + 4096*q
    let b := 820 + 6561*q
    iterate x 12 = 9*b+1 ∧ iterate (9*x+1) 12 = b ∧ x < b := by
  dsimp only
  obtain ⟨left, right⟩ := lift_swapped_pair 511 12 820 729 q
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨left, right, by omega⟩

/-- The smaller base after the eleven-step return on the class
`767 mod 2048`. -/
def expandingReturn (x : Nat) : Nat := (2187*x+1931)/2048

def followsExpandingReturns (x : Nat) : Nat → Prop
  | 0 => True
  | k+1 => x % 2048 = 767 ∧ followsExpandingReturns (expandingReturn x) k

def expandingReturnBase (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => expandingReturnBase (expandingReturn x) k

private theorem expanding_return_value (x : Nat) (parity : x % 2048 = 767) :
    expandingReturn x = 820 + 2187*(x/2048) := by
  have split := Nat.mod_add_div x 2048
  rw [parity] at split
  unfold expandingReturn
  conv => lhs; rw [← split, Nat.mul_add, Nat.mul_left_comm 2187 2048]
  rw [show 2187 * 767 + 2048 * (2187 * (x / 2048)) + 1931 =
    2048 * (820 + 2187 * (x / 2048)) by rw [Nat.mul_add]; omega]
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem return_residue_iff (x : Nat) :
    x % 2048 = 767 ↔ 2048 ∣ 139*x+1931 := by
  have shift : 139*(x+1281) = (139*x+1931)+2048*86 := calc
    _ = 139*x + 139*1281 := Nat.mul_add ..
    _ = _ := by rw [Nat.add_assoc, show 1931+2048*86 = 139*1281 by decide]
  have residue : x % 2048 = 767 ↔ 2048 ∣ x+1281 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod x 1281 2048,
      show 1281 % 2048 = 1281 by decide]
    have bound := Nat.mod_lt x (by decide : 0 < 2048)
    omega
  rw [residue]
  calc
    2048 ∣ x+1281 ↔ 2048 ∣ 139*(x+1281) :=
      ⟨fun h => Nat.dvd_mul_left_of_dvd h _,
        (by decide : Nat.Coprime 2048 139).dvd_of_dvd_mul_left⟩
    _ ↔ 2048 ∣ 139*x+1931 := by
      rw [shift]
      exact (Nat.dvd_add_iff_left (show 2048 ∣ 2048*86 from ⟨86, rfl⟩)).symm

private theorem expanding_return_distance (x : Nat) (parity : x % 2048 = 767) :
    2048*(139*expandingReturn x+1931) = 2187*(139*x+1931) := by
  have split := Nat.mod_add_div x 2048
  rw [parity] at split
  rw [expanding_return_value x parity]
  conv => rhs; rw [← split]
  simp only [Nat.mul_add]
  omega

/-- Repetition of the expanding block is exactly divisibility of the
distance from its rational fixed point, with the denominator cleared. -/
theorem follows_expanding_returns_iff (x k : Nat) :
    followsExpandingReturns x k ↔ 2048^k ∣ 139*x+1931 := by
  induction k generalizing x with
  | zero => simp [followsExpandingReturns]
  | succ k ih =>
      have baseDvd : 2048 ∣ 2048^(k+1) := by
        rw [Nat.pow_succ]
        exact ⟨2048^k, Nat.mul_comm _ _⟩
      have oneReturn (parity : x % 2048 = 767) :
          2048^k ∣ 139*expandingReturn x+1931 ↔ 2048^(k+1) ∣ 139*x+1931 := by
        have coprime : (2048^(k+1)).Coprime 2187 :=
          Nat.Coprime.pow_left _ (by decide)
        calc
          _ ↔ 2048*2048^k ∣ 2048*(139*expandingReturn x+1931) :=
            (Nat.mul_dvd_mul_iff_left (by decide)).symm
          _ ↔ 2048^(k+1) ∣ 139*x+1931 := by
            rw [expanding_return_distance x parity, Nat.mul_comm 2048 (2048^k), ← Nat.pow_succ]
            exact ⟨coprime.dvd_of_dvd_mul_left, fun h => Nat.dvd_mul_left_of_dvd h _⟩
      constructor
      · rintro ⟨parity, tail⟩
        exact (oneReturn parity).mp ((ih _).mp tail)
      · intro h
        have parity := (return_residue_iff x).mpr (Nat.dvd_trans baseDvd h)
        exact ⟨parity, (ih _).mpr ((oneReturn parity).mpr h)⟩

theorem expanding_returns_are_bounded (x k : Nat)
    (follow : followsExpandingReturns x k) : 2048^k ≤ 139*x+1931 := by
  exact Nat.le_of_dvd (by omega) ((follows_expanding_returns_iff x k).mp follow)

theorem five_step_expanding_exit (q : Nat) :
    let x := 23+32*q
    iterate x 5 = iterate (9*x+1) 5 := by
  dsimp only
  rw [show 9*(23+32*q)+1=208+32*(9*q) by omega]
  exact certify_lifts 23 208 2 5 q (by decide) (by decide)

private theorem five_step_exit_distinct_at_four (q : Nat) :
    iterate (23+32*q) 4 ≠ iterate (9*(23+32*q)+1) 4 := by
  rw [show 9*(23+32*q)+1 = 208+2^4*(18*q) by omega,
    show 23+32*q = 23+2^4*(2*q) by omega, iterate_add_pow_mul, iterate_add_pow_mul,
    show iterate 23 4 = 40 by decide, show iterate 208 4 = 13 by decide,
    show oddCount 23 4 = 3 by decide, show oddCount 208 4 = 0 by decide]
  omega

/-- A long odd run leaves a pair with ratio three and offset two.
The second trajectory starts with three halvings. -/
theorem odd_run_pair (k p : Nat) (positive : 0 < p) :
    let w := 2^(k+3)*p-1
    let a := 3^(k+2)*p
    iterate w (k+3) = 3*a-1 ∧ iterate (9*w+1) (k+3) = a-1 := by
  dsimp only
  constructor
  · rw [iterate_two_pow_mul_sub_one _ _ positive,
      show 3^(k+3)*p = 3*(3^(k+2)*p) by rw [Nat.pow_succ]; ac_rfl]
  · have twoPower : 2^(k+3)*p = 8*(2^k*p) := by
      rw [Nat.pow_add, show 2^3 = 8 by decide]
      ac_rfl
    have productPositive : 0 < 2^k*p := Nat.mul_pos (Nat.pow_pos (by decide)) positive
    have input : 9*(2^(k+3)*p-1)+1 = 2^3*(2^k*(9*p)-1) := calc
      _ = 9*(8*(2^k*p)-1)+1 := by rw [twoPower]
      _ = 8*(9*(2^k*p)-1) := by omega
      _ = _ := by rw [Nat.mul_left_comm 9]
    calc
      _ = iterate (9*(2^(k+3)*p-1)+1) (3+k) := by rw [Nat.add_comm 3 k]
      _ = iterate (iterate (9*(2^(k+3)*p-1)+1) 3) k := iterate_add_steps _ 3 k
      _ = _ := by
        rw [input, iterate_two_pow_mul,
          iterate_two_pow_mul_sub_one _ _ (Nat.mul_pos (by decide : 0 < 9) positive),
          show 3^k*(9*p) = 3^(k+2)*p by rw [Nat.pow_add, Nat.mul_assoc]]

/-- One of the two residues modulo four gives an immediate merger
at the end of the odd run. -/
theorem odd_run_merge (k p : Nat) (positive : 0 < p)
    (residue : (3^(k+2)*p) % 4 = 3) :
    let w := 2^(k+3)*p-1
    iterate w (k+5) = iterate (9*w+1) (k+5) := by
  let w := 2^(k+3)*p-1
  change iterate w (k+5) = iterate (9*w+1) (k+5)
  have endpoints := odd_run_pair k p positive
  rw [show k+5 = (k+3)+2 by omega, iterate_add_steps w (k+3) 2,
    iterate_add_steps (9*w+1) (k+3) 2,
    endpoints.1, endpoints.2]
  exact CollatzCoalescence.merge_two_steps _ residue

/-- The residue five modulo eight in the odd-run quotient gives an
odd base for the offset-two pair. The identity only needs the quotient
to be one modulo four. -/
theorem odd_run_offset_two (k p d : Nat) (positive : 0 < p)
    (quotient : 3^(k+2)*p = 1+4*d) :
    let w := 2^(k+3)*p-1
    iterate w (k+5) = 9*d+2 ∧ iterate (9*w+1) (k+5) = d := by
  let w := 2^(k+3)*p-1
  change iterate w (k+5) = 9*d+2 ∧ iterate (9*w+1) (k+5) = d
  have endpoints := odd_run_pair k p positive
  rw [show k+5 = (k+3)+2 by omega, iterate_add_steps w (k+3) 2,
    iterate_add_steps (9*w+1) (k+3) 2, endpoints.1, endpoints.2, quotient]
  constructor
  · rw [show 3*(1+4*d)-1 = 2*(1+2*(3*d)) by omega,
      iterate_succ, step_two_mul, iterate_succ, step_one_add_two_mul, iterate_zero]
    omega
  · rw [show 1+4*d-1 = 2^2*d by omega, iterate_two_pow_mul]

/-- The other return occurs when the smaller odd-run quotient is one
modulo eight. The old eleven- and twelve-step expanding returns are
instances of this rule, along with the six-step contracting return. -/
theorem odd_run_return (k p v : Nat) (positive : 0 < p)
    (residue : 3^(k+2)*p = 1+8*v) :
    let w := 2^(k+3)*p-1
    iterate w (k+6) = 9*v+1 ∧ iterate (9*w+1) (k+6) = v := by
  let w := 2^(k+3)*p-1
  change iterate w (k+6) = 9*v+1 ∧ iterate (9*w+1) (k+6) = v
  have endpoints := odd_run_pair k p positive
  rw [show k+6 = (k+3)+3 by omega, iterate_add_steps w (k+3) 3,
    iterate_add_steps (9*w+1) (k+3) 3,
    endpoints.1, endpoints.2, residue]
  constructor
  · rw [show 3*(1+8*v)-1 = 2*(1+2*(6*v)) by omega,
      iterate_succ, step_two_mul, iterate_succ, step_one_add_two_mul,
      show 3*(6*v)+2 = 2*(9*v+1) by omega, iterate_succ, step_two_mul, iterate_zero]
  · rw [show 1+8*v-1 = 2^3*v by omega, iterate_two_pow_mul]

/-- Every such return from an odd run of length three through seven
strictly decreases the base of the comparison. -/
theorem odd_run_contracting_return (k p v : Nat) (short : k ≤ 4) (positive : 0 < p)
    (residue : 3^(k+2)*p = 1+8*v) :
    let w := 2^(k+3)*p-1
    iterate w (k+6) = 9*v+1 ∧ iterate (9*w+1) (k+6) = v ∧ v < w := by
  have gap : 3^(k+2)+8 ≤ 2^(k+6) := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
  have scaled := Nat.mul_le_mul_right p gap
  have power : 2^(k+6)*p = 8*(2^(k+3)*p) := by
    rw [show k+6 = (k+3)+3 by omega, Nat.pow_add, show 2^3=8 by decide]
    ac_rfl
  rw [Nat.add_mul, residue, power] at scaled
  have result := odd_run_return k p v positive residue
  exact ⟨result.1, result.2, by omega⟩

theorem seven_step_contracting_return (q : Nat) :
    let x := 47+128*q
    let b := 10+27*q
    iterate x 7 = 9*b+1 ∧ iterate (9*x+1) 7 = b ∧ b < x := by
  have result := odd_run_contracting_return 1 (3+8*q) (10+27*q)
    (by decide) (by omega) (by omega)
  dsimp only at result ⊢
  rw [show 2^(1+3)*(3+8*q)-1 = 47+128*q by omega] at result
  exact result

/-- The induction is controlled by the valuation of `55*x-1`.
Each six-step return consumes one factor of 64, and the
remaining factor 16 times an odd number is the five-step exit. -/
theorem contracting_returns_then_exit (x k p : Nat)
    (shape : 55*x = 1+16*64^k*p) (odd : p % 2 = 1) :
    iterate x (6*k+5) = iterate (9*x+1) (6*k+5) ∧
      iterate x (6*k+4) ≠ iterate (9*x+1) (6*k+4) := by
  induction k generalizing x p with
  | zero =>
      have residue : x % 32 = 23 := by
        have reduced := congrArg (fun n : Nat => n % 32) shape
        change (55*x)%32 = (1+16*p)%32 at reduced
        have split := Nat.mod_add_div x 32
        have pSplit := Nat.mod_add_div p 2
        omega
      have split : x = 23+32*(x/32) := (residue ▸ Nat.mod_add_div x 32).symm
      rw [split]
      exact ⟨five_step_expanding_exit _, five_step_exit_distinct_at_four _⟩
  | succ k ih =>
      have scale : 55*x = 1+64*(16*64^k*p) := by
        rw [shape, Nat.pow_succ]
        ac_rfl
      have residue : x % 64 = 7 := by
        have reduced := congrArg (fun n : Nat => n % 64) scale
        dsimp only at reduced
        rw [Nat.add_mul_mod_self_left] at reduced
        have split := Nat.mod_add_div x 64
        omega
      let q := x/64
      let b := 1+9*q
      have split : x = 7+64*q := (residue ▸ Nat.mod_add_div x 64).symm
      have exactReturn : 64*b = 9*x+1 := by rw [split]; dsimp [b]; omega
      have nextShape : 55*b = 1+16*64^k*(9*p) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 64 by decide)
        calc
          _ = 55*(64*b) := by ac_rfl
          _ = 55*(9*x+1) := by rw [exactReturn]
          _ = 9*(55*x)+55 := by rw [Nat.mul_add, Nat.mul_left_comm 55]
          _ = _ := by
            rw [scale, Nat.mul_add, Nat.mul_one, Nat.add_right_comm,
              show 9+55 = 64 by decide, Nat.mul_add, Nat.mul_one]
            congr 1
            ac_rfl
      have nextOdd : (9*p) % 2 = 1 := by rw [Nat.mul_mod, odd]
      obtain ⟨merge, distinct⟩ := ih b (9*p) nextShape nextOdd
      have blocks := six_step_contracting_return q
      dsimp only at blocks
      rw [← split] at blocks
      change iterate x 6 = 9*b+1 ∧ iterate (9*x+1) 6 = b ∧ b < x at blocks
      refine ⟨?_, ?_⟩
      · rw [show 6*(k+1)+5 = 6+(6*k+5) by omega,
          iterate_add_steps x 6, iterate_add_steps (9*x+1) 6, blocks.1, blocks.2.1, merge]
      · rw [show 6*(k+1)+4 = 6+(6*k+4) by omega,
          iterate_add_steps x 6, iterate_add_steps (9*x+1) 6, blocks.1, blocks.2.1]
        exact Ne.symm distinct

/-- A single congruence gives the induction hypothesis, including the
odd quotient required at the exit. -/
theorem contracting_exit_of_residue (x k : Nat)
    (residue : (55*x) % (32*64^k) = 1+16*64^k) :
    iterate x (6*k+5) = iterate (9*x+1) (6*k+5) ∧
      iterate x (6*k+4) ≠ iterate (9*x+1) (6*k+4) := by
  let q := (55*x)/(32*64^k)
  have split := Nat.mod_add_div (55*x) (32*64^k)
  rw [residue] at split
  apply contracting_returns_then_exit x k (1+2*q) _ (by omega)
  calc
    55*x = (1+16*64^k)+(32*64^k)*q := split.symm
    _ = _ := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc,
        show 32*64^k = (16*64^k)*2 by rw [Nat.mul_right_comm], Nat.mul_assoc]

/-- The pair with ratio three and offset one either merges or returns
to offset two, according to the parity of its smaller entry. -/
theorem ratio_three_pair_step (b : Nat) :
    (b % 2 = 1 → step (3*b+1) = step b) ∧
    (b % 2 = 0 → step (3*b+1) = 9*(b/2)+2 ∧ step b = b/2) := by
  have split := Nat.mod_add_div b 2
  constructor
  · intro odd
    have bForm : b = 1+2*(b/2) := by omega
    have high : 3*b+1 = 2*(3*(b/2)+2) := by omega
    rw [high, step_two_mul]
    exact ((congrArg step bForm).trans (step_one_add_two_mul _)).symm
  · intro even
    have bForm : b = 2*(b/2) := by omega
    have high : 3*b+1 = 1+2*(3*(b/2)) := by omega
    rw [high, step_one_add_two_mul, ← Nat.mul_assoc]
    exact ⟨rfl, (congrArg step bForm).trans (step_two_mul _)⟩

private theorem certify_offset_two_trigger (d b t q : Nat)
    (left : iterate d t = 3*b+1) (right : iterate (9*d+2) t = b)
    (balance : oddCount d t = oddCount (9*d+2) t+3) :
    let a := b+9*3^oddCount (9*d+2) t*q
    iterate (d+2^t*q) t = 3*a+1 ∧ iterate (9*(d+2^t*q)+2) t = a := by
  dsimp only
  have input : 9*(d+2^t*q)+2 = (9*d+2)+2^t*(9*q) := by
    rw [Nat.mul_add]
    ac_rfl
  constructor
  · rw [iterate_add_pow_mul, left, balance, Nat.pow_add, Nat.mul_add,
      show 3^3 = 3*9 by decide]
    ac_rfl
  · rw [input, iterate_add_pow_mul, right]
    ac_rfl

private theorem offset_two_sibling_rules (d b t q : Nat)
    (left : iterate d t = 3*b+1) (right : iterate (9*d+2) t = b)
    (balance : oddCount d t = oddCount (9*d+2) t+3) :
    let x := d+2^t*q
    let a := b+9*3^oddCount (9*d+2) t*q
    (a % 2 = 1 → iterate x (t+1) = iterate (9*x+2) (t+1) ∧
      iterate x t ≠ iterate (9*x+2) t) ∧
    (a % 2 = 0 → iterate x (t+1) = 9*(a/2)+2 ∧ iterate (9*x+2) (t+1) = a/2) := by
  let x := d+2^t*q
  let a := b+9*3^oddCount (9*d+2) t*q
  have ends := certify_offset_two_trigger d b t q left right balance
  have first : iterate x t = 3*a+1 := ends.1
  have second : iterate (9*x+2) t = a := ends.2
  change (a % 2 = 1 → iterate x (t+1) = iterate (9*x+2) (t+1) ∧
      iterate x t ≠ iterate (9*x+2) t) ∧
    (a % 2 = 0 → iterate x (t+1) = 9*(a/2)+2 ∧ iterate (9*x+2) (t+1) = a/2)
  rw [iterate_add_steps x t 1, iterate_add_steps (9*x+2) t 1, first, second]
  simp only [iterate_succ, iterate_zero]
  exact ⟨fun odd => ⟨(ratio_three_pair_step a).1 odd, by omega⟩, (ratio_three_pair_step a).2⟩

private theorem offset_two_siblings_six (q : Nat) :
    let x := 59+64*q
    let a := 25+27*q
    (a%2 = 1 → iterate x 7 = iterate (9*x+2) 7 ∧ iterate x 6 ≠ iterate (9*x+2) 6) ∧
    (a%2 = 0 → iterate x 7 = 9*(a/2)+2 ∧ iterate (9*x+2) 7 = a/2) := by
  have rules := offset_two_sibling_rules 59 25 6 q (by decide) (by decide) (by decide)
  simpa only [show oddCount (9*59+2) 6 = 1 by decide] using rules

private theorem offset_two_siblings_seven (q : Nat) :
    let x := 91+128*q
    let a := 58+81*q
    (a%2 = 1 → iterate x 8 = iterate (9*x+2) 8 ∧ iterate x 7 ≠ iterate (9*x+2) 7) ∧
    (a%2 = 0 → iterate x 8 = 9*(a/2)+2 ∧ iterate (9*x+2) 8 = a/2) := by
  have rules := offset_two_sibling_rules 91 58 7 q (by decide) (by decide) (by decide)
  simpa only [show oddCount (9*91+2) 7 = 2 by decide] using rules

theorem seven_step_offset_two_merger (q : Nat) :
    let x := 59+128*q
    iterate x 7 = iterate (9*x+2) 7 ∧ iterate x 6 ≠ iterate (9*x+2) 6 := by
  have result := (offset_two_siblings_six (2*q)).1 (by omega)
  rwa [show 59+64*(2*q) = 59+128*q by omega] at result

theorem seven_step_offset_two_return (q : Nat) :
    let x := 123+128*q
    let y := 26+27*q
    iterate x 7 = 9*y+2 ∧ iterate (9*x+2) 7 = y ∧ y < x := by
  have result := (offset_two_siblings_six (1+2*q)).2 (by omega)
  rw [show 59+64*(1+2*q) = 123+128*q by omega,
    show (25+27*(1+2*q))/2 = 26+27*q by omega] at result
  exact ⟨result.1, result.2, by omega⟩

theorem eight_step_offset_two_merger (q : Nat) :
    let x := 219+256*q
    iterate x 8 = iterate (9*x+2) 8 ∧ iterate x 7 ≠ iterate (9*x+2) 7 := by
  have result := (offset_two_siblings_seven (1+2*q)).1 (by omega)
  rwa [show 91+128*(1+2*q) = 219+256*q by omega] at result

theorem eight_step_offset_two_return (q : Nat) :
    let x := 91+256*q
    let y := 29+81*q
    iterate x 8 = 9*y+2 ∧ iterate (9*x+2) 8 = y ∧ y < x := by
  have result := (offset_two_siblings_seven (2*q)).2 (by omega)
  rw [show 91+128*(2*q) = 91+256*q by omega,
    show (58+81*(2*q))/2 = 29+81*q by omega] at result
  exact ⟨result.1, result.2, by omega⟩

private theorem odd_quotient_of_residue (value c u : Nat)
    (residue : value%(2*u) = c+u) :
    ∃ p, value = c+u*p ∧ p%2 = 1 := by
  let q := value/(2*u)
  have split := Nat.mod_add_div value (2*u)
  rw [residue] at split
  change c+u+(2*u)*q = value at split
  refine ⟨1+2*q, ?_, by omega⟩
  rw [← split, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
  congr 1
  ac_rfl

/-- For a pair of sibling residues, the affine contracting return
removes one power of the modulus from its distance to the fixed point.
The last bit selects the merger instead of another return. -/
private theorem offset_two_valuation_induction (s c a m : Nat) (nonzero : 0 < s)
    (sum : a+m = 2^s) (odd : m%2 = 1)
    (next : ∀ x, (a*x)%(2^s) = c%(2^s) →
      ∃ y, 2^s*y = m*x+c ∧ iterate x s = 9*y+2 ∧ iterate (9*x+2) s = y)
    (exit : ∀ x, (a*x)%(2^s) = (c+2^(s-1))%(2^s) →
      iterate x s = iterate (9*x+2) s ∧ iterate x (s-1) ≠ iterate (9*x+2) (s-1))
    (x k : Nat) (residue : (a*x)%((2^s)^(k+1)) = c+2^(s-1)*(2^s)^k) :
    iterate x (s*k+s) = iterate (9*x+2) (s*k+s) ∧
      iterate x (s*k+(s-1)) ≠ iterate (9*x+2) (s*k+(s-1)) := by
  have half : 2*2^(s-1) = 2^s := by
    calc
      _ = 2^((s-1)+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = _ := congrArg (2^·) (Nat.sub_add_cancel (by omega))
  have modForm : 2*(2^(s-1)*(2^s)^k) = (2^s)^(k+1) := by
    rw [← Nat.mul_assoc, half, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨p, shape, pOdd⟩ := odd_quotient_of_residue (a*x) c (2^(s-1)*(2^s)^k)
    (by rwa [modForm])
  clear residue modForm
  induction k generalizing x p with
  | zero =>
      have pForm : p = 1+2*(p/2) := (pOdd ▸ Nat.mod_add_div p 2).symm
      have base : a*x = (c+2^(s-1))+2^s*(p/2) := calc
        _ = c+2^(s-1)*p := by simpa only [Nat.pow_zero, Nat.mul_one] using shape
        _ = c+2^(s-1)*(1+2*(p/2)) := congrArg (c+2^(s-1)*·) pForm
        _ = _ := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
          Nat.mul_comm (2^(s-1)) 2, half, Nat.add_assoc]
      have finish := exit x (by rw [base, Nat.add_mul_mod_self_left])
      simpa only [Nat.mul_zero, Nat.zero_add] using finish
  | succ k ih =>
      have scale : a*x = c+2^s*(2^(s-1)*(2^s)^k*p) := by
        rw [shape, Nat.pow_succ]
        ac_rfl
      obtain ⟨y, affine, left, right⟩ := next x (by rw [scale, Nat.add_mul_mod_self_left])
      have nextShape : a*y = c+2^(s-1)*(2^s)^k*(m*p) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
        calc
          _ = a*(2^s*y) := by ac_rfl
          _ = a*(m*x+c) := by rw [affine]
          _ = m*(a*x)+a*c := by rw [Nat.mul_add, Nat.mul_left_comm a m]
          _ = (a+m)*c+m*(2^s*(2^(s-1)*(2^s)^k*p)) := by
            rw [scale, Nat.mul_add, Nat.add_mul]
            ac_rfl
          _ = 2^s*(c+2^(s-1)*(2^s)^k*(m*p)) := by
            rw [sum, Nat.mul_add]
            ac_rfl
      have nextOdd : (m*p)%2 = 1 := by rw [Nat.mul_mod, odd, pOdd]
      obtain ⟨merge, distinct⟩ := ih y (m*p) nextShape nextOdd
      refine ⟨?_, ?_⟩
      · rw [show s*(k+1)+s = s+(s*k+s) by rw [Nat.mul_add, Nat.mul_one]; ac_rfl,
          iterate_add_steps x s, iterate_add_steps (9*x+2) s, left, right, merge]
      · rw [show s*(k+1)+(s-1) = s+(s*k+(s-1)) by rw [Nat.mul_add, Nat.mul_one]; ac_rfl,
          iterate_add_steps x s, iterate_add_steps (9*x+2) s, left, right]
        exact Ne.symm distinct

/-- Exactly `k` shrinking seven-step returns precede the exit on this
residue. The two endpoints are still distinct one step before merging. -/
theorem offset_two_seven_return_induction (x k : Nat)
    (residue : (101*x)%(128^(k+1)) = 7+64*128^k) :
    iterate x (7*k+7) = iterate (9*x+2) (7*k+7) ∧
      iterate x (7*k+6) ≠ iterate (9*x+2) (7*k+6) := by
  apply offset_two_valuation_induction 7 7 101 27 (by decide) (by decide) (by decide) _ _ x k residue
  · intro x h
    change (101*x)%128 = 7 at h
    have split : x = 123+128*(x/128) := by
      have rem := Nat.mod_add_div x 128
      omega
    have result := seven_step_offset_two_return (x/128)
    refine ⟨26+27*(x/128), ?_, ?_, ?_⟩
    · change 128*(26+27*(x/128)) = 27*x+7
      omega
    · exact (congrArg (iterate · 7) split).trans result.1
    · rw [congrArg (fun n => iterate (9*n+2) 7) split]
      exact result.2.1
  · intro x h
    change (101*x)%128 = 71 at h
    have split : x = 59+128*(x/128) := by
      have rem := Nat.mod_add_div x 128
      omega
    exact (congrArg (fun n =>
      iterate n 7 = iterate (9*n+2) 7 ∧ iterate n 6 ≠ iterate (9*n+2) 6) split).mpr
      (seven_step_offset_two_merger (x/128))

theorem offset_two_eight_return_induction (x k : Nat)
    (residue : (175*x)%(256^(k+1)) = 53+128*256^k) :
    iterate x (8*k+8) = iterate (9*x+2) (8*k+8) ∧
      iterate x (8*k+7) ≠ iterate (9*x+2) (8*k+7) := by
  apply offset_two_valuation_induction 8 53 175 81 (by decide) (by decide) (by decide) _ _ x k residue
  · intro x h
    change (175*x)%256 = 53 at h
    have split : x = 91+256*(x/256) := by
      have rem := Nat.mod_add_div x 256
      omega
    have result := eight_step_offset_two_return (x/256)
    refine ⟨29+81*(x/256), ?_, ?_, ?_⟩
    · change 256*(29+81*(x/256)) = 81*x+53
      omega
    · exact (congrArg (iterate · 8) split).trans result.1
    · rw [congrArg (fun n => iterate (9*n+2) 8) split]
      exact result.2.1
  · intro x h
    change (175*x)%256 = 181 at h
    have split : x = 219+256*(x/256) := by
      have rem := Nat.mod_add_div x 256
      omega
    exact (congrArg (fun n =>
      iterate n 8 = iterate (9*n+2) 8 ∧ iterate n 7 ≠ iterate (9*n+2) 7) split).mpr
      (eight_step_offset_two_merger (x/256))

private theorem compose_swapped_returns (w b v i j offset : Nat)
    (first : iterate w i = 9*b+1 ∧ iterate (9*w+1) i = b)
    (second : iterate b j = 9*v+offset ∧ iterate (9*b+1) j = v) :
    iterate w (i+j) = v ∧ iterate (9*w+1) (i+j) = 9*v+offset := by
  rw [iterate_add_steps w i j, iterate_add_steps (9*w+1) i j, first.1, first.2]
  exact ⟨second.2, second.1⟩

/-- These two prefixes are refinements of the earlier smaller-ancestor
classes. The seven-step return takes the expanded base below the
original base and restores the original orientation. -/
theorem eleven_step_contracting_prelude (q : Nat) :
    let w := 166655+2^18*q
    let v := 37540+59049*q
    iterate w 18 = v ∧ iterate (9*w+1) 18 = 9*v+1 ∧ v < w := by
  have first := eleven_step_expanding_return (81+128*q)
  have second := seven_step_contracting_return (1390+2187*q)
  dsimp only at first second ⊢
  rw [show 767+2048*(81+128*q) = 166655+2^18*q by omega,
    show 820+2187*(81+128*q) = 47+128*(1390+2187*q) by omega] at first
  rw [show 10+27*(1390+2187*q) = 37540+59049*q by omega] at second
  have joined := compose_swapped_returns _ _ _ 11 7 1 ⟨first.1, first.2.1⟩ ⟨second.1, second.2.1⟩
  exact ⟨joined.1, joined.2, by omega⟩

theorem twelve_step_contracting_prelude (q : Nat) :
    let w := 111103+2^19*q
    let v := 37540+177147*q
    iterate w 19 = v ∧ iterate (9*w+1) 19 = 9*v+1 ∧ v < w := by
  have first := twelve_step_expanding_return (27+128*q)
  have second := seven_step_contracting_return (1390+6561*q)
  dsimp only at first second ⊢
  rw [show 511+4096*(27+128*q) = 111103+2^19*q by omega,
    show 820+6561*(27+128*q) = 47+128*(1390+6561*q) by omega] at first
  rw [show 10+27*(1390+6561*q) = 37540+177147*q by omega] at second
  have joined := compose_swapped_returns _ _ _ 12 7 1 ⟨first.1, first.2.1⟩ ⟨second.1, second.2.1⟩
  exact ⟨joined.1, joined.2, by omega⟩

private theorem six_step_offset_two_prelude (q : Nat) :
    let w := 111+128*q
    let d := 47+54*q
    iterate w 6 = 9*d+2 ∧ iterate (9*w+1) 6 = d := by
  have result := odd_run_offset_two 1 (7+8*q) (47+54*q) (by omega) (by omega)
  dsimp only at result ⊢
  rwa [show 2^(1+3)*(7+8*q)-1 = 111+128*q by omega] at result

/-- The other residue of the four-step odd run leads to offset two.
The complete prefix uses the original expanding branch and then
decreases the base. -/
theorem eleven_step_offset_two_prelude (q : Nat) :
    let w := 35583+2^18*q
    let d := 16031+118098*q
    iterate w 17 = d ∧ iterate (9*w+1) 17 = 9*d+2 ∧ d < w := by
  have first := eleven_step_expanding_return (17+128*q)
  have second := six_step_offset_two_prelude (296+2187*q)
  dsimp only at first second ⊢
  rw [show 767+2048*(17+128*q) = 35583+2^18*q by omega,
    show 820+2187*(17+128*q) = 111+128*(296+2187*q) by omega] at first
  rw [show 47+54*(296+2187*q) = 16031+118098*q by omega] at second
  have joined := compose_swapped_returns _ _ _ 11 6 2 ⟨first.1, first.2.1⟩ second
  exact ⟨joined.1, joined.2, by omega⟩

theorem twelve_step_offset_two_prelude (q : Nat) :
    let w := 373247+2^19*q
    let d := 252227+354294*q
    iterate w 18 = d ∧ iterate (9*w+1) 18 = 9*d+2 ∧ d < w := by
  have first := twelve_step_expanding_return (91+128*q)
  have second := six_step_offset_two_prelude (4670+6561*q)
  dsimp only at first second ⊢
  rw [show 511+4096*(91+128*q) = 373247+2^19*q by omega,
    show 820+6561*(91+128*q) = 111+128*(4670+6561*q) by omega] at first
  rw [show 47+54*(4670+6561*q) = 252227+354294*q by omega] at second
  have joined := compose_swapped_returns _ _ _ 12 6 2 ⟨first.1, first.2.1⟩ second
  exact ⟨joined.1, joined.2, by omega⟩

/-- If the base lands on the exit class after `k` expanding returns,
the pair merges `11*k+5` steps from its original orientation. -/
theorem expanding_returns_then_exit (x k : Nat)
    (follow : followsExpandingReturns x k)
    (exit : expandingReturnBase x k % 32 = 23) :
    iterate x (11*k+5) = iterate (9*x+1) (11*k+5) := by
  induction k generalizing x with
  | zero =>
      change x % 32 = 23 at exit
      have split := Nat.mod_add_div x 32
      rw [exit] at split
      rw [← split]
      exact five_step_expanding_exit _
  | succ k ih =>
      obtain ⟨parity, tail⟩ := follow
      change expandingReturnBase (expandingReturn x) k % 32 = 23 at exit
      have split := Nat.mod_add_div x 2048
      rw [parity] at split
      have blocks := eleven_step_expanding_return (x/2048)
      dsimp only at blocks
      rw [split, ← expanding_return_value x parity] at blocks
      rw [show 11*(k+1)+5 = 11+(11*k+5) by omega,
        iterate_add_steps x 11, iterate_add_steps (9*x+1) 11, blocks.1, blocks.2.1]
      exact (ih _ tail exit).symm

private theorem repeated_return_distance (x k : Nat) (follow : followsExpandingReturns x k) :
    2048^k*(139*expandingReturnBase x k+1931) = 2187^k*(139*x+1931) := by
  induction k generalizing x with
  | zero => simp [expandingReturnBase]
  | succ k ih =>
      obtain ⟨parity, tail⟩ := follow
      rw [expandingReturnBase]
      calc
        _ = 2048*(2048^k*(139*expandingReturnBase (expandingReturn x) k+1931)) := by
          rw [Nat.pow_succ]; ac_rfl
        _ = 2048*(2187^k*(139*expandingReturn x+1931)) := by rw [ih _ tail]
        _ = 2187^k*(2048*(139*expandingReturn x+1931)) := by ac_rfl
        _ = _ := by rw [expanding_return_distance x parity, Nat.pow_succ, Nat.mul_assoc]

/-- A single congruence on the input certifies the repeated return word
and its final five-step exit. -/
theorem expanding_exit_of_residue (x k : Nat)
    (residue : (2187^k*(139*x+1931)) % (32*2048^k) = 8*2048^k) :
    followsExpandingReturns x k ∧ expandingReturnBase x k % 32 = 23 := by
  let q := (2187^k*(139*x+1931))/(32*2048^k)
  have split := Nat.mod_add_div (2187^k*(139*x+1931)) (32*2048^k)
  rw [residue] at split
  change 8*2048^k + (32*2048^k)*q = 2187^k*(139*x+1931) at split
  have factor : 2187^k*(139*x+1931) = 2048^k*(8+32*q) := by
    rw [← split, Nat.mul_add]
    ac_rfl
  have coprime : (2048^k).Coprime (2187^k) :=
    Nat.Coprime.pow_left k (Nat.Coprime.pow_right k (by decide))
  have follow := (follows_expanding_returns_iff x k).mpr
    (coprime.dvd_of_dvd_mul_left ⟨8+32*q, factor⟩)
  refine ⟨follow, ?_⟩
  have total := (repeated_return_distance x k follow).trans factor
  have exit := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) total
  omega

/-- On the indicated exit from the odd run, a pair with offset one
has the same future, with the coordinates reversed, as a pair with
offset eight and a smaller base. -/
theorem quarter_pair_rewrite (z k p : Nat)
    (odd : z % 2 = 1) (positive : 0 < p)
    (run : 3*(z+1) = 2^(k+1)*p) (exit : 3^k*p % 4 = 3) :
    let x := 4*z+3
    iterate x (k+5) = iterate (9*z+8) (k+3) ∧
      iterate (9*x+1) (k+5) = iterate z (k+3) ∧ 9*z+8 < 9*x+1 := by
  dsimp only
  let v := z/2
  have zForm : z = 1+2*v := by
    dsimp [v]
    have division := Nat.mod_add_div z 2
    omega
  have scale : 3*(z+1)=2*(2^k*p) := by
    rw [Nat.pow_succ] at run
    rw [run]
    ac_rfl
  have factor : 3*v+3 = 2^k*p := by
    rw [zForm] at scale
    omega
  have first : iterate z 1 = 2^k*p-1 := by
    rw [zForm, iterate_succ, step_one_add_two_mul, iterate_zero]
    omega
  have other : iterate (9*z+7) 1 = 2^k*(3*p)-1 := by
    have form : 9*z+7 = 2*(9*v+8) := by rw [zForm]; omega
    rw [form, iterate_succ, step_two_mul, iterate_zero, ← Nat.mul_assoc,
      Nat.mul_comm (2^k) 3, Nat.mul_assoc, ← factor]
    omega
  have tLeft : iterate z (1+k) = 3^k*p-1 := by
    rw [iterate_add_steps, first, iterate_two_pow_mul_sub_one _ _ positive]
  have tRight : iterate (9*z+7) (1+k) = 3*(3^k*p)-1 := by
    rw [iterate_add_steps, other,
      iterate_two_pow_mul_sub_one _ _ (Nat.mul_pos (by decide) positive), Nat.mul_left_comm]
  have align : iterate (9*z+7) (k+3) = iterate z (k+3) := by
    rw [show k+3 = (1+k)+2 by omega, iterate_add_steps (9*z+7), iterate_add_steps z,
      tRight, tLeft]
    exact CollatzCoalescence.merge_two_steps _ exit
  have high : iterate (4*z+3) 2 = 9*z+8 := by
    rw [show 4*z+3 = 2^2*(z+1)-1 by omega,
      iterate_two_pow_mul_sub_one _ _ (by omega)]
    omega
  have low : iterate (9*(4*z+3)+1) 2 = 9*z+7 := by
    rw [show 9*(4*z+3)+1 = 2^2*(9*z+7) by omega, iterate_two_pow_mul]
  refine ⟨?_, ?_, by omega⟩
  · rw [show k+5=2+(k+3) by omega, iterate_add_steps, high]
  · rw [show k+5=2+(k+3) by omega, iterate_add_steps, low, align]

theorem eleven_step_quarter_comparison (q : Nat) :
    let x := 767+2048*q
    let z := 191+512*q
    iterate x 10 = iterate (9*z+8) 8 ∧
      iterate (9*x+1) 10 = iterate z 8 ∧ 9*z+8 < 9*x+1 := by
  dsimp only
  have factors := quarter_pair_rewrite (191+512*q) 5 (9+24*q)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at factors
  rw [show 4*(191+512*q)+3 = 767+2048*q by omega] at factors
  exact factors

theorem twelve_step_quarter_comparison (q : Nat) :
    let x := 511+4096*q
    let z := 127+1024*q
    iterate x 11 = iterate (9*z+8) 9 ∧
      iterate (9*x+1) 11 = iterate z 9 ∧ 9*z+8 < 9*x+1 := by
  dsimp only
  have factors := quarter_pair_rewrite (127+1024*q) 6 (3+24*q)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at factors
  rw [show 4*(127+1024*q)+3 = 511+4096*q by omega] at factors
  exact factors

/-- The words OOE and EOO contract both coordinates of the offset-eight
pair when read backward on this ternary class. -/
theorem offset_eight_to_eleven_comparison (q : Nat) :
    let z := 4+9*q
    let u := 3+8*q
    iterate u 3 = z ∧ iterate (9*u+11) 3 = 9*z+8 ∧
      u < z ∧ 9*u+11 < 9*z+8 := by
  dsimp only
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [show 3+8*q = 3+2^3*q by rfl, iterate_add_pow_mul,
      show iterate 3 3 = 4 by decide, show oddCount 3 3 = 2 by decide]
  · rw [show 9*(3+8*q)+11 = 38+2^3*(9*q) by omega,
      iterate_add_pow_mul, show iterate 38 3 = 44 by decide,
      show oddCount 38 3 = 2 by decide]
    omega

/-- An odd shortcut step is always two modulo three. Consequently
every ancestor of a multiple of three follows only even steps. -/
theorem ancestor_of_multiple_of_three (x u t : Nat) (multiple : u % 3 = 0)
    (ends : iterate x t = u) : x = 2^t*u := by
  induction t generalizing x with
  | zero => simpa using ends
  | succ t ih =>
      rw [iterate_succ] at ends
      have image := ih (step x) ends
      have imageMod : step x % 3 = 0 := by
        rw [image, Nat.mul_mod, multiple, Nat.mul_zero, Nat.zero_mod]
      have split := Nat.mod_add_div x 2
      have even : x = 2*(x/2) := by
        by_cases parity : x % 2 = 0
        · omega
        · have odd : x = 1+2*(x/2) := by omega
          have oddImage := (congrArg step odd).trans (step_one_add_two_mul (x/2))
          omega
      have next := (congrArg step even).trans (step_two_mul (x/2))
      calc
        x = 2*(x/2) := even
        _ = 2*step x := congrArg (2*·) next.symm
        _ = 2^(t+1)*u := by rw [image, Nat.pow_succ]; ac_rfl

/-- The upper coordinate in either expanding class has an ancestor
below the original lower coordinate at independent clocks. -/
theorem expanding_upper_smaller_ancestor (q : Nat) :
    let w := 7+8*q
    let b := 3+4*q
    iterate (9*w+1) 3 = iterate b 2 ∧ b < w := by
  dsimp only
  refine ⟨?_, by omega⟩
  rw [show 9*(7+8*q)+1 = 2^3*(8+9*q) by omega, iterate_two_pow_mul,
    show 3+4*q = 2^2*(q+1)-1 by omega,
    iterate_two_pow_mul_sub_one _ _ (by omega : 0 < q+1)]
  omega

/-- After the eleven-step return, the subfamily whose returned base is
seven modulo eight has a smaller odd-run ancestor. -/
theorem eleven_step_smaller_ancestor (q : Nat) :
    let w := 2815+16384*q
    let a := 1503+8748*q
    iterate w 14 = iterate a 2 ∧ a < w := by
  dsimp only
  have returned := (eleven_step_expanding_return (1+8*q)).1
  have ancestor := (expanding_upper_smaller_ancestor (375+2187*q)).1
  refine ⟨?_, by omega⟩
  rw [show 2815+16384*q = 767+2048*(1+8*q) by omega,
    show 14 = 11+3 by decide, iterate_add_steps, returned,
    show 820+2187*(1+8*q) = 7+8*(375+2187*q) by omega,
    ancestor, show 3+4*(375+2187*q) = 1503+8748*q by omega]

/-- The same odd-run ancestor rule after the twelve-step return. -/
theorem twelve_step_smaller_ancestor (q : Nat) :
    let w := 12799+32768*q
    let a := 10251+26244*q
    iterate w 15 = iterate a 2 ∧ a < w := by
  dsimp only
  have returned := (twelve_step_expanding_return (3+8*q)).1
  have ancestor := (expanding_upper_smaller_ancestor (2562+6561*q)).1
  refine ⟨?_, by omega⟩
  rw [show 12799+32768*q = 511+4096*(3+8*q) by omega,
    show 15 = 12+3 by decide, iterate_add_steps, returned,
    show 820+6561*(3+8*q) = 7+8*(2562+6561*q) by omega,
    ancestor, show 3+4*(2562+6561*q) = 10251+26244*q by omega]

/-- Aligning two pairs, even at different times and in reversed order,
preserves the existence of an equal-clock merger within either pair. -/
theorem merger_iff_of_swapped_comparison (x y a b i j : Nat)
    (left : iterate x i = iterate b j) (right : iterate y i = iterate a j) :
    (∃ t, iterate x t = iterate y t) ↔ (∃ t, iterate a t = iterate b t) := by
  have commute (n s t : Nat) : iterate (iterate n s) t = iterate (iterate n t) s := by
    rw [← iterate_add_steps, ← iterate_add_steps, Nat.add_comm s t]
  constructor
  · rintro ⟨t, same⟩
    refine ⟨j+t, ?_⟩
    rw [iterate_add_steps a, iterate_add_steps b, ← right, ← left,
      commute y i t, commute x i t, same]
  · rintro ⟨t, same⟩
    refine ⟨i+t, ?_⟩
    rw [iterate_add_steps x, iterate_add_steps y, left, right,
      commute b j t, commute a j t, same]

/-- Replacing each start by another point with a common future
preserves the comparison, with independent clocks for the two sides. -/
theorem common_future_iff_of_comparisons (x y a b i j k l : Nat)
    (left : iterate x i = iterate a j) (right : iterate y k = iterate b l) :
    (∃ t u, iterate x t = iterate y u) ↔ (∃ t u, iterate a t = iterate b u) := by
  have commute (n s t : Nat) : iterate (iterate n s) t = iterate (iterate n t) s := by
    rw [← iterate_add_steps, ← iterate_add_steps, Nat.add_comm s t]
  constructor
  · rintro ⟨t, u, same⟩
    refine ⟨j+(t+k), l+(u+i), ?_⟩
    rw [iterate_add_steps a, iterate_add_steps b, ← left, ← right,
      commute x i (t+k), commute y k (u+i), ← iterate_add_steps x,
      ← iterate_add_steps y, show (t+k)+i = t+(i+k) by omega,
      show (u+i)+k = u+(i+k) by omega, iterate_add_steps x, iterate_add_steps y, same]
  · rintro ⟨t, u, same⟩
    refine ⟨i+(t+l), k+(u+j), ?_⟩
    rw [iterate_add_steps x, iterate_add_steps y, left, right,
      commute a j (t+l), commute b l (u+j), ← iterate_add_steps a,
      ← iterate_add_steps b, show (t+l)+j = t+(j+l) by omega,
      show (u+j)+l = u+(j+l) by omega, iterate_add_steps a, iterate_add_steps b, same]

theorem common_future_iff_of_swapped_comparison (x y a b i j : Nat)
    (left : iterate x i = iterate b j) (right : iterate y i = iterate a j) :
    (∃ t u, iterate x t = iterate y u) ↔ (∃ t u, iterate a t = iterate b u) := by
  rw [common_future_iff_of_comparisons x y b a i j i j left right]
  constructor <;> rintro ⟨t, u, same⟩ <;> exact ⟨u, t, same.symm⟩

/-- An odd offset-two base from an odd run of length at least seven
has enough ternary divisibility to shrink both coordinates, using
different clocks. -/
theorem offset_two_decrease_of_ternary_factor (d p : Nat)
    (factor : 4*d+1 = 729*p) (odd : d%2 = 1) :
    ∃ a b, a < d ∧ b < d ∧ iterate a 1 = d ∧ iterate b 9 = 9*d+2 := by
  have rem : p%8 = 5 := by
    have low : (4*d+1)%8 = 5 := by
      clear factor p
      have dOdd : d = 1+2*(d/2) := (odd ▸ Nat.mod_add_div d 2).symm
      have scale : 4*d+1 = 5+8*(d/2) := by omega
      rw [scale, Nat.add_mul_mod_self_left]
    have reduced := congrArg (· % 8) factor
    dsimp only at reduced
    rw [low, Nat.mul_mod 729 p 8, show 729%8 = 1 by decide, Nat.one_mul, Nat.mod_mod] at reduced
    exact reduced.symm
  obtain ⟨q, pForm⟩ : ∃ q, p = 5+8*q :=
    ⟨p/8, (rem ▸ Nat.mod_add_div p 8).symm⟩
  have dForm : d = 911+1458*q := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    apply Nat.add_right_cancel (m := 1)
    calc
      _ = 729*(5+8*q) := by rw [← pForm]; exact factor
      _ = _ := by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_right_comm]
  clear rem pForm factor odd p
  refine ⟨607+972*q, 639+1024*q, by omega, by omega, ?_, ?_⟩
  · rw [dForm, show 607+972*q = 607+2^1*(486*q) by omega, iterate_add_pow_mul,
      show iterate 607 1 = 911 by decide, show oddCount 607 1 = 1 by decide]
    omega
  · rw [dForm, show 639+1024*q = 639+2^9*(2*q) by omega, iterate_add_pow_mul,
      show iterate 639 9 = 8201 by decide, show oddCount 639 9 = 8 by decide]
    omega

theorem long_odd_run_offset_two_comparison (k p d : Nat) (long : 4 ≤ k)
    (quotient : 3^(k+2)*p = 1+4*d) (odd : d%2 = 1) :
    ∃ a b, a < d ∧ b < d ∧
      ((∃ t u, iterate d t = iterate (9*d+2) u) ↔
        (∃ t u, iterate a t = iterate b u)) := by
  have divisible : 4*d+1 = 729*(3^(k-4)*p) := by
    calc
      _ = 3^(k+2)*p := (Nat.add_comm _ _).trans quotient.symm
      _ = _ := by rw [show k+2 = 6+(k-4) by omega, Nat.pow_add, Nat.mul_assoc]
  obtain ⟨a, b, smallA, smallB, left, right⟩ :=
    offset_two_decrease_of_ternary_factor d (3^(k-4)*p) divisible odd
  exact ⟨a, b, smallA, smallB,
    common_future_iff_of_comparisons _ _ _ _ 0 1 0 9 left.symm right.symm⟩

/-- A smaller ancestor of the lower coordinate on this binary class
gives a whole comparison with both starts below the old lower one. -/
theorem expanding_comparison_below_base (q a t : Nat)
    (join : iterate (7+8*q) t = iterate a 2) (small : a < 7+8*q) :
    let w := 7+8*q
    let b := 3+4*q
    a < w ∧ b < w ∧
      ((∃ s v, iterate w s = iterate (9*w+1) v) ↔
        (∃ s v, iterate a s = iterate b v)) := by
  have upper := expanding_upper_smaller_ancestor q
  exact ⟨small, upper.2, common_future_iff_of_comparisons _ _ _ _ t 2 3 2 join upper.1⟩

/-- An identity with fixed clocks on a whole arithmetic progression
forces the clock gap to equal the power of two in the input slopes. -/
theorem affine_progression_clock_gap (a d c k t u : Nat) (positive : 0 < d)
    (same : ∀ q, iterate (a+d*q) t = iterate (2^k*(a+d*q)+c) u) :
    u = t+k ∧ oddCount a t = oddCount (2^k*a+c) u := by
  have base : iterate a t = iterate (2^k*a+c) u := by simpa using same 0
  have shifted := same (2^(t+u))
  have left : a+d*2^(t+u) = a+2^t*(d*2^u) := by rw [Nat.pow_add]; ac_rfl
  have right : 2^k*(a+d*2^(t+u))+c = 2^k*a+c+2^u*(2^k*d*2^t) := by
    rw [Nat.pow_add, Nat.mul_add]
    ac_rfl
  rw [right, left, iterate_add_pow_mul, iterate_add_pow_mul, base] at shifted
  have scales : 3^oddCount a t*(d*2^u) =
      3^oddCount (2^k*a+c) u*(2^k*d*2^t) := by omega
  have factors : (2^u*3^oddCount a t)*d = (2^(t+k)*3^oddCount (2^k*a+c) u)*d := by
    rw [Nat.pow_add]
    calc
      _ = 3^oddCount a t*(d*2^u) := by ac_rfl
      _ = 3^oddCount (2^k*a+c) u*(2^k*d*2^t) := scales
      _ = _ := by ac_rfl
  have product := Nat.eq_of_mul_eq_mul_right positive factors
  have uniqueness := CollatzMersenneRigidity.scale_offset_unique
    3 0 u (t+k) (oddCount a t) (oddCount (2^k*a+c) u) 0 0
    (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (by simpa using product)
  exact ⟨uniqueness.1, uniqueness.2.1⟩

/-- Two shortcut trajectories that reach opposite phases of the
terminal cycle at a common time could never have met on equal clocks. -/
theorem never_equal_clock_of_opposite_phases (x y h : Nat)
    (left : iterate x h = 1) (right : iterate y h = 2) (t : Nat) :
    iterate x t ≠ iterate y t := by
  intro same
  by_cases early : t ≤ h
  · have extended := congrArg (fun n => iterate n (h-t)) same
    change iterate (iterate x t) (h-t) = iterate (iterate y t) (h-t) at extended
    rw [← iterate_add_steps, ← iterate_add_steps, show t+(h-t)=h by omega,
      left, right] at extended
    omega
  · have cycle : ∀ k, iterate 1 k ≠ iterate 2 k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          rw [iterate_succ, iterate_succ, show step 1 = 2 by decide, show step 2 = 1 by decide]
          exact Ne.symm ih
    rw [show t = h+(t-h) by omega, iterate_add_steps x h, iterate_add_steps y h,
      left, right] at same
    exact cycle _ same

set_option maxRecDepth 8192 in
/-- The binary return residue and the nested ternary divisibility alone
cannot force an equal-clock merger. This is a witness for the congruences,
not a claim that the base comes from an actual Mersenne exponent. -/
theorem quarter_domain_insufficient_for_sync :
    let w := 468685567
    w % 2048 = 767 ∧ (1+2^15*w) % 3^11 = 0 ∧
      ∀ t, iterate w t ≠ iterate (9*w+1) t := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  intro t same
  exact never_equal_clock_of_opposite_phases (9*468685567+1) 468685567 148
    (by decide) (by decide) t same.symm

set_option maxRecDepth 8192 in
/-- Allowing two fixed clocks cannot give a uniform identity on any
progression of quarter inputs that contains this phase witness. -/
theorem quarter_witness_blocks_fixed_clocks (a d q₀ t u : Nat)
    (positive : 0 < d) (contains : a+d*q₀ = 117171391) :
    ¬ (∀ q, iterate (a+d*q) t = iterate (4*(a+d*q)+3) u) := by
  intro same
  have gap := (affine_progression_clock_gap a d 3 2 t u positive same).1
  have witness := same q₀
  rw [contains, gap, Nat.add_comm t 2, iterate_add_steps,
    show iterate (4*117171391+3) 2 = 1054542527 by decide] at witness
  exact never_equal_clock_of_opposite_phases 1054542527 117171391 145
    (by decide) (by decide) t witness.symm

end CollatzParityWords
