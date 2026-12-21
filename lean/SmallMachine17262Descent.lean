import SmallMachine17262Arithmetic

/-!
# Pricing the positions of zeros

Charge each zero according to its position, starting at position k.
A leading 1 is free and padding is never charged. For an even nonzero
word we prove a stronger bound: the saving is at least the price at k.
This pays for a possible new zero at k+1 in the odd-pair recurrence.
-/

namespace SmallMachine17262
open SmallMachineSlow SmallMachineRegular

def cost (p : Nat → Nat) (k x : Nat) : Nat :=
  if x = 0 then 0
  else (if x%2 = 0 then p k else 0) + cost p (k+1) (x/2)
termination_by x
decreasing_by omega

private theorem bit_cost (p : Nat → Nat) (k u a : Nat) (hu : 0 < u) (ha : a ≤ 1) :
    cost p k (2*u+a) = (if a = 0 then p k else 0) + cost p (k+1) u := by
  rw [cost, if_neg (by omega), show (2*u+a)%2 = a by omega,
    show (2*u+a)/2 = u by omega]

private theorem pair_cost (p : Nat → Nat) (k u d : Nat) (hu : 0 < u)
    (hd : d = 1 ∨ d = 3) :
    cost p k (4*u+d) = (if d = 1 then p (k+1) else 0) + cost p (k+2) u := by
  rw [cost, if_neg (by omega), if_neg (by omega), Nat.zero_add, cost,
    if_neg (by omega), show (4*u+d)/2/2 = u by omega, Nat.add_assoc k 1 1]
  split <;> split <;> omega

private theorem short (p : Nat → Nat) (k d : Nat) (hd : d = 1 ∨ d = 3) :
    cost p k d = 0 := by
  rcases hd with rfl|rfl <;> simp [cost]

/-- For any positive, strictly increasing position prices, cost is
preserved exactly on EvenOnes. The last conjunct strengthens the induction. -/
theorem descent (p : Nat → Nat) (hp : ∀ i, 0 < p i) (inc : ∀ i, p i < p (i+1))
    (x k : Nat) :
    (EvenOnes x → cost p k (tick 17262 x) = cost p k x) ∧
    (¬EvenOnes x → cost p k (tick 17262 x) < cost p k x) ∧
    (0 < x → x%2 = 0 → cost p k (tick 17262 x) + p k ≤ cost p k x) := by
  induction x using Nat.strongRecOn generalizing k with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      simp [zero, empty]
    by_cases he : x%2 = 0
    · have bad : ¬ EvenOnes x := by rw [evenOnes_iff (by omega)]; omega
      have saved : cost p k (tick 17262 x) + p k ≤ cost p k x := by
        let u := x/2
        have hu : 0 < u := by omega
        obtain ⟨same,less,extra⟩ := ih u (by omega) (k+1)
        have weak : cost p (k+1) (tick 17262 u) ≤ cost p (k+1) u := by
          by_cases h : EvenOnes u
          · exact Nat.le_of_eq (same h)
          exact Nat.le_of_lt (less h)
        have low := bit_cost p k u 0 hu (by decide)
        rw [Nat.add_zero, if_pos rfl] at low
        rw [show x = 2*u by omega, even, low, bit_cost _ _ _ _ (positive u hu) (by omega)]
        split
        · rename_i h
          have := extra hu h
          have := inc k
          omega
        · omega
      exact ⟨fun h => (bad h).elim, fun _ => by have := hp k; omega, fun _ _ => saved⟩
    let u := x/4
    let d := x%4
    have hd : d = 1 ∨ d = 3 := by omega
    have small : u < x := by omega
    rw [show x = 4*u+d by omega, odd _ _ hd, odd_pair hd]
    have lo : (4*u+d)%2 ≠ 0 := by omega
    refine ⟨?_, ?_, fun _ e => (lo e).elim⟩
    · intro good
      by_cases hu : u = 0
      · rw [hu, zero, if_pos (by decide), Nat.mul_zero, Nat.zero_add,
          short _ _ _ (by omega), Nat.zero_add, short _ _ _ hd]
      have bit := ((evenOnes_iff (by omega)).mp good).1
      rw [if_neg (by omega), pair_cost _ _ _ _ (positive u (by omega)) hd,
        pair_cost _ _ _ _ (by omega) hd, (ih u small (k+2)).1 good]
    · intro bad
      have hu : 0 < u := by
        apply Nat.pos_of_ne_zero
        intro h
        rw [h] at bad
        exact bad empty
      obtain ⟨_,less,extra⟩ := ih u small (k+2)
      have lowCost := pair_cost p k u d hu hd
      rw [lowCost]
      split
      · rename_i h
        rw [pair_cost _ _ _ _ (positive u hu) (by omega)]
        have := extra hu h
        have : p (k+1) < p (k+2) := inc (k+1)
        split <;> split <;> omega
      · rw [pair_cost _ _ _ _ (positive u hu) hd]
        exact Nat.add_lt_add_left (less bad) _

/-- Sum of i+1 for each zero at bit i of the ordinary word. -/
def potential (x : Nat) : Nat := cost Nat.succ 0 x

theorem potential_eq {x : Nat} (hx : EvenOnes x) :
    potential (tick 17262 x) = potential x :=
  (descent Nat.succ (fun _ => by omega) (fun _ => by omega) x 0).1 hx

theorem potential_drop {x : Nat} (hx : ¬ EvenOnes x) :
    potential (tick 17262 x) < potential x :=
  (descent Nat.succ (fun _ => by omega) (fun _ => by omega) x 0).2.1 hx

/-- The highest input bit is 1, so it contributes nothing. -/
private theorem triangular (x k : Nat) (hx : 0 < x) :
    2 * cost Nat.succ k x ≤ (width x - 1) * (2*k + width x) := by
  induction x using Nat.strongRecOn generalizing k with
  | ind x ih =>
    by_cases h : x = 1
    · subst x
      rw [short _ _ _ (Or.inl rfl), Nat.mul_zero]
      omega
    have hu : 0 < x/2 := by omega
    have hw := width_pos.mpr hu
    have prev := ih (x/2) (by omega) (k+1) hu
    rw [cost, if_neg (Nat.ne_of_gt hx), width, if_neg (Nat.ne_of_gt hx)]
    have id : (width (x/2) - 1) * (2*(k+1) + width (x/2)) + 2*(k+1) =
        width (x/2) * (2*k + (width (x/2)+1)) := by
      rw [show 2*(k+1)+width (x/2) = 2*k+(width (x/2)+1)+1 by omega,
        Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have := Nat.mul_le_mul_right (2*k+(width (x/2)+1)+1) hw
      rw [Nat.one_mul, Nat.mul_add, Nat.mul_one] at this
      omega
    rw [Nat.add_sub_cancel]
    split <;> omega

theorem potential_width (x : Nat) :
    potential x ≤ width x * (width x - 1) / 2 := by
  by_cases hx : x = 0
  · subst x; decide +kernel
  have h := triangular x 0 (by omega)
  rw [Nat.mul_zero, Nat.zero_add, Nat.mul_comm (width x - 1)] at h
  unfold potential
  omega

/-- Complement within the shortest word. Padding bits are excluded. -/
def mask (x : Nat) : Nat := 2^width x - 1 - x

private theorem fits (x : Nat) : x < 2^width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [width]
    split
    · subst x; decide
    · rw [Nat.pow_succ]
      have := ih (x/2) (by omega)
      omega

private theorem mask_step (x : Nat) (hx : x ≠ 0) :
    mask x = (if x%2 = 0 then 1 else 0) + 2 * mask (x/2) := by
  have := fits (x/2)
  unfold mask
  rw [width, if_neg hx, Nat.pow_succ]
  split <;> omega

private theorem scaled (x k : Nat) :
    cost (fun i => 2^i) k x = 2^k * mask x := by
  induction x using Nat.strongRecOn generalizing k with
  | ind x ih =>
    by_cases h : x = 0
    · subst x
      rw [cost, if_pos rfl, show mask 0 = 0 by decide +kernel, Nat.mul_zero]
    rw [cost, if_neg h, ih (x/2) (by omega), mask_step x h, Nat.mul_add,
      Nat.pow_succ, Nat.mul_assoc]
    split <;> simp

theorem mask_eq_cost (x : Nat) : mask x = cost (fun i => 2^i) 0 x := by
  rw [scaled, Nat.pow_zero, Nat.one_mul]

theorem mask_drop {x : Nat} (hx : ¬ EvenOnes x) :
    mask (tick 17262 x) < mask x := by
  rw [mask_eq_cost, mask_eq_cost]
  exact (descent (fun i => 2^i) Nat.two_pow_pos
    (fun _ => Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) x 0).2.1 hx

end SmallMachine17262
