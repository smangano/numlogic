import SmallMachine1494MaxPrices

/-!
Run with lake env lean experiments/Replay1494MaxPrices.lean after lake build.
The replay uses integer numerators with denominator three.
-/

open SmallMachine1494QPrice SmallMachine1494Psi SmallMachineSlow
open SmallMachineGrowth SmallMachine1494Top

-- The largest source in the pooled replay has length 100.
example (w : List State) (p : Period w) (len : w.length ≤ 100) :
    maxTwo 103 (orbit w 21) + 3 ≤ maxTwo 103 w ∧
    maxThree 103 (orbit w 21) + 3 ≤ maxThree 103 w :=
  both_drop p (by omega)

-- Each scaled charge lies in the solver's box of radius 50.
example (i : Item) :
    ∀ f ∈ [byLength 145 (-2), byLength 103 (-1), byLength 0 0],
      -150 ≤ f i ∧ f i ≤ 150 := by
  intro f member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> cases h : i.2 <;> simp [byLength, h]

example :
    ∃ w, start 1494 (13576*2^89) (width (13576*2^89)) ++ [0] = 0 :: w ∧
      Period w ∧ w.length = 103 ∧
      maxTwo 103 w = 0 ∧ maxTwo 103 (orbit w 21) = 0 ∧
      maxThree 103 w = 0 ∧ maxThree 103 (orbit w 21) = 0 :=
  cutoff_failure 103 (by decide)

#print axioms real_period
#print axioms real_follows
#print axioms price_byLength
#print axioms max_bounds
#print axioms two_drop_iff
#print axioms three_drop_iff
#print axioms both_drop
#print axioms finite_fit
#print axioms cutoff_failure
#print axioms no_length_price
