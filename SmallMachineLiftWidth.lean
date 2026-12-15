import SmallMachineLift

/-! # A width obstruction

Every odd input increases binary length by at most one, including
above the switch. Every positive even input loses one bit. Therefore
a periodic word with fewer than half its inputs odd can never lift.
-/

namespace SmallMachineLift
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineSwitch

variable {x q k p : Nat} {A : Nat → Nat}

private theorem value_cap (s : State) {n : Nat} (small : x < 2^n) :
    value true s x < 4*2^n := by
  induction n generalizing x s with
  | zero =>
    have : x = 0 := by simp at small; omega
    rw [this]
    revert s
    decide +kernel
  | succ n ih =>
    let b := low x
    have e : 2*(x/2)+b.val = x := by change 2*(x/2)+x%2 = x; omega
    rw [Nat.pow_succ] at small ⊢
    have cap := ih (dest true s b) (x := x/2) (by omega)
    have eq := arithmetic true s b (x/2)
    rw [e] at eq
    have hbit : emit s b < 2 := Nat.mod_lt _ (by decide)
    omega

private theorem carry_cap (pos : 0 < q) (x : Nat) :
    3*(x%q)+1 < q*(carry q x).val+q := by
  have := Nat.mod_lt x pos
  unfold carry
  dsimp only
  split
  · change 3*(x%q)+1 < q*0+q; omega
  split
  · change 3*(x%q)+1 < q*1+q; omega
  · change 3*(x%q)+1 < q*2+q; omega

theorem odd_cap {n : Nat} (odd : x%2 = 1) (small : x < 2^n) :
    step (2^k) x < 2^(n+1) := by
  by_cases low : x < 2^k
  · have sh := shortcut (x/2)
    rw [show 2*(x/2)+1 = x by omega] at sh
    rw [below low, sh, Nat.pow_succ]; omega
  have kn : k ≤ n := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ k by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le kn
  let q := 2^k
  have pos : 0 < q := Nat.two_pow_pos _
  rw [Nat.pow_add] at small
  have high : x/q < 2^j := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact small)
  have cap := Nat.mul_le_mul_left q (value_cap (carry q x) high)
  rw [Nat.mul_succ, value, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm q 3,
    Nat.mul_left_comm q 2, Nat.mul_left_comm q 4] at cap
  have := carry_cap pos x
  have := Nat.mod_add_div x q
  rw [odd_step _ odd, Nat.pow_succ, Nat.pow_add]
  change (3*x+1)/2 + q * mask true (carry q x) (x/q) < q*2^j*2
  omega

theorem length_step (k : Nat) (pos : 0 < x) :
    0 < step (2^k) x ∧ (step (2^k) x).log2 + 1 ≤ x.log2 + 2*(x%2) := by
  have lim : x < 2^(x.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [even_step _ h, h]
    have lt : x/2 < 2^x.log2 := by rw [Nat.pow_succ] at lim; omega
    have := (Nat.log2_lt (by omega)).mpr lt
    omega
  · have hy : 0 < step (2^k) x := by rw [odd_step _ h]; omega
    have := (Nat.log2_lt (Nat.ne_of_gt hy)).mpr (odd_cap h lim)
    omega

/-- Number of odd symbols in the length-p parity word. -/
def oddCount (A : Nat → Nat) : Nat → Nat
  | 0 => 0
  | p+1 => oddCount A p + A p % 2

theorem half_odd (hit : Realized (2^k) p A) : p ≤ 2*oddCount A p := by
  obtain ⟨x,pos,loop,same⟩ := hit
  let y (i : Nat) := Nat.repeat (step (2^k)) i x
  have acc (i : Nat) (hi : i ≤ p) :
      0 < y i ∧ (y i).log2 + i ≤ x.log2 + 2*oddCount A i := by
    induction i with
    | zero => exact ⟨pos, by simp [y, Nat.repeat, oddCount]⟩
    | succ i ih =>
      obtain ⟨positive, bound⟩ := ih (by omega)
      obtain ⟨pnext, next⟩ := length_step k positive
      have he : y i % 2 = A i % 2 := same i hi
      change (y (i+1)).log2 + 1 ≤ (y i).log2 + 2*(y i%2) at next
      rw [oddCount]
      exact ⟨pnext, by omega⟩
  have endcap := (acc p (by omega)).2
  rw [show y p = x from loop] at endcap
  omega

/-- All corrections are nonnegative. The unit contribution at every
odd step forces the uncorrected multiplier to be strictly below one. -/
theorem contraction (hp : 0 < p) (hit : Realized (2^k) p A) :
    3^oddCount A p < 2^p := by
  have positive : 0 < oddCount A p := by have := half_odd hit; omega
  obtain ⟨x,pos,loop,same⟩ := hit
  let y (i : Nat) := Nat.repeat (step (2^k)) i x
  have acc (i : Nat) (hi : i ≤ p) :
      3^oddCount A i * x + oddCount A i ≤ 2^i * y i := by
    induction i with
    | zero => simp [y,Nat.repeat,oddCount]
    | succ i ih =>
      have bound := ih (by omega)
      have he : y i % 2 = A i % 2 := same i hi
      rw [oddCount, ← he, Nat.pow_succ, Nat.mul_assoc]
      change _ ≤ 2^i * (2*step (2^k) (y i))
      rcases Nat.mod_two_eq_zero_or_one (y i) with h|h
      · rw [even_step _ h, show 2*(y i/2) = y i by omega, h, Nat.add_zero]
        exact bound
      · have growth : 3*y i+1 ≤ 2*step (2^k) (y i) := by
          rw [odd_step _ h]; omega
        have ge := Nat.mul_le_mul_left (2^i) growth
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at ge
        rw [h, Nat.pow_succ', Nat.mul_assoc 3]
        have := Nat.two_pow_pos i
        omega
  have endcap := acc p (by omega)
  rw [show y p = x from loop] at endcap
  exact Nat.lt_of_mul_lt_mul_right (a := x) (by omega)

/-- The rational cycle of 1/5 has one odd and two even inputs. -/
def fifthNum (i : Nat) := [1,4,2,1].getD i 0

theorem fifth_cycle : RationalCycle 5 3 fifthNum := by
  constructor <;> decide +kernel

theorem fifth_never (k : Nat) : ¬ Realized (2^k) 3 fifthNum := by
  intro hit
  exact (by decide : ¬ 3 ≤ 2*oddCount fifthNum 3) (half_odd hit)

end SmallMachineLift
