import SmallMachineGuard

/-!
# Free choices at regular intervals

At a free pair entrance either control is legal. A greedy control can
keep the next entrance free, and forced controls cannot persist for
four consecutive entrances. Thus three repairs after a data control
always suffice to restore freedom at the same fixed spacing.
-/

namespace SmallMachineSpacing
open SmallMachineGuard SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q x a : Nat}

def pair (Q x a : Nat) := nextLow Q (nextLow Q x a) 0

def repair (Q x : Nat) : Nat :=
  if delta Q x then 1 else if delta Q (pair Q x 0) then 1 else 0

def heal (Q x : Nat) := pair Q x (repair Q x)

theorem repair_bit (Q x : Nat) : repair Q x < 2 := by
  unfold repair
  split
  · decide
  split <;> decide

theorem repair_guard (Q x : Nat) : repair Q x ≠ 0 ∨ delta Q x = false := by
  cases h : delta Q x <;> simp [repair,h]

theorem pair_lt (lt : x<Q) : pair Q x a < Q := Nat.mod_lt _ (by omega)

theorem heal_lt (lt : x<Q) : heal Q x < Q := pair_lt lt

private theorem odd_eval (ho : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at h
  omega

/-- One of two middle residues spaced Q/2 apart has a free successor.
If the lower residue would force a control, the upper one wraps. -/
private theorem half_shift {m : Nat} (hq : Q%4=0) (lt : m<Q/2) :
    delta Q (nextLow Q m 0) = false ∨ delta Q (nextLow Q (m+Q/2) 0) = false := by
  simp only [nextLow,Nat.mul_zero,Nat.add_zero]
  rcases Nat.mod_two_eq_zero_or_one m with e|o
  · left
    rw [rule,if_pos e,Nat.mod_eq_of_lt (by omega)]
    simp only [delta,decide_eq_false_iff_not]
    omega
  rw [odd_eval o,Nat.mod_eq_of_lt (by omega),odd_eval (show (m+Q/2)%2=1 by omega)]
  by_cases force : 2*Q ≤ 3*((3*m+1)/2)+1
  · right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp only [delta,decide_eq_false_iff_not]
    omega
  left
  simp [delta,force]

theorem free_successor (hq : Q%4=0) (lt : x<Q) :
    delta Q (pair Q x 0) = false ∨ delta Q (pair Q x 1) = false := by
  have shift : nextLow Q x 1 = (nextLow Q x 0 + Q/2)%Q := by
    simp only [nextLow,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.mod_add_mod]
  have bound : nextLow Q x 0 < Q := Nat.mod_lt _ (by omega)
  unfold pair
  rw [shift]
  by_cases low : nextLow Q x 0 < Q/2
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact half_shift hq low
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have h := half_shift hq (m := nextLow Q x 0+Q/2-Q) (by omega)
  rw [show nextLow Q x 0+Q/2-Q+Q/2=nextLow Q x 0 by omega] at h
  exact h.symm

theorem preserve (hq : Q%4=0) (lt : x<Q) (free : delta Q x=false) :
    delta Q (heal Q x)=false := by
  have h := free_successor hq lt
  cases d : delta Q (pair Q x 0) <;> simp [heal,repair,free,d] at h ⊢
  exact h

theorem reset (hq : Q%4=0) (lt : x<Q) :
    delta Q (heal Q (heal Q (heal Q x)))=false := by
  have ly := heal_lt lt
  have lz := heal_lt ly
  have lw := heal_lt lz
  rcases no_four (by omega) lt ly lz lw
    (repair_bit Q x) (repair_bit Q (heal Q x)) (repair_bit Q (heal Q (heal Q x)))
    (repair_guard _ _) (repair_guard _ _) (repair_guard _ _) rfl rfl rfl with h|h|h|h
  · exact preserve hq lz (preserve hq ly (preserve hq lt h))
  · exact preserve hq lz (preserve hq ly h)
  · exact preserve hq lz h
  · exact h


end SmallMachineSpacing
