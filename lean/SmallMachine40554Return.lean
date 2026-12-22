import SmallMachine40554

/-!
# Short returns on 40554

Observe only W(a,c) with even a and odd c. If the low run has six
ones available, shift the zero by six. At the three shorter lengths,
compute through the actual deletion and flush. Only the exit at two
increases the total number of ones. A correction on nine residue
pairs exactly offsets that increase.
-/

namespace SmallMachine40554
open SmallMachineSlow SmallMachine13820

theorem six {a c : Nat} (ha : a%2 = 0) (hc : c%2 = 1) :
    run 40554 (W (a+6) c) 6 = W a (c+6) := by
  change tick 40554 (tick 40554 (tick 40554 (tick 40554 (tick 40554
    (tick 40554 (W (a+6) c)))))) = _
  rw [w_even_odd (by omega) hc, d_odd_odd (by omega) _ (by decide),
      d_even (by omega) (by omega), d_odd_even (by omega) _ (by decide),
      w_even_even (by omega) (by omega), w_odd (by omega)]

/-- The exceptional five ticks are 2 → 5 → 6 → 3 → 1 → 2. -/
theorem singleton : run 40554 (W 0 1) 5 = W 0 1 := by decide +kernel

theorem exit_zero {c : Nat} (hc : (c+3)%2 = 1) :
    run 40554 (W 0 (c+3)) 4 = W c 3 := by
  change tick 40554 (tick 40554 (tick 40554 (tick 40554 (W 0 (c+3))))) = _
  rw [w_end_odd hc, w_odd hc, w_even_even (by omega) (by decide), w_odd (by omega)]

theorem exit_two {c : Nat} (hc : c%2 = 1) :
    run 40554 (W 2 c) 4 = W (c+1) 3 := by
  change tick 40554 (tick 40554 (tick 40554 (tick 40554 (W 2 c)))) = _
  rw [w_even_odd (by decide) hc, d_odd_odd (by decide) _ (by decide),
      d_end (by omega), w_odd (by omega)]

theorem exit_four {c : Nat} (hc : c%2 = 1) :
    run 40554 (W 4 c) 7 = W (c+3) 1 := by
  change tick 40554 (tick 40554 (tick 40554 (tick 40554 (tick 40554
    (tick 40554 (tick 40554 (W 4 c))))))) = _
  rw [w_even_odd (by decide) hc, d_odd_odd (by decide) _ (by decide),
      d_even (by decide) (by omega), d_odd_even (by decide) _ (by decide),
      w_end_even (by omega), m_even (by omega), m_odd (by omega)]

/-- Rows are (a+c) mod 6 = 1,3,5. Columns are a mod 6 = 0,2,4. -/
def correction (l r : Nat) : Nat :=
  match l, r with
  | 1, 2 => 1
  | 3, 2 | 3, 4 => 2
  | 5, 0 | 5, 2 => 1
  | _, _ => 0

def potential (a c : Nat) := a+c + 2 * correction ((a+c)%6) (a%6)

/-- Check the three exit equations on just the residues of the free run.
For the first exit this run is c in W(0,c+3), so it is even. -/
private theorem exit_prices (c : Nat) :
    (c%2 = 0 → potential c 3 = potential 0 (c+3)) ∧
    (c%2 = 1 → potential (c+1) 3 = potential 2 c ∧
               potential (c+3) 1 = potential 4 c) := by
  have tab : ∀ i : Fin 6,
      (i.val%2 = 0 → potential i.val 3 = potential 0 (i.val+3)) ∧
      (i.val%2 = 1 → potential (i.val+1) 3 = potential 2 i.val ∧
                     potential (i.val+3) 1 = potential 4 i.val) := by decide +kernel
  have h := tab ⟨c%6, Nat.mod_lt _ (by decide)⟩
  simp only [potential, Nat.zero_add, Nat.add_assoc, Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.mod_mod, show c%6%2 = c%2 by omega] at h ⊢
  omega

/-- The invariant is asserted at the two visits only. The intervening
words may have a different number of ones or two zeros. -/
theorem jump {a c : Nat} (ha : a%2 = 0) (hc : c%2 = 1) :
    ∃ t b d, 0 < t ∧ t ≤ 7 ∧ b%2 = 0 ∧ d%2 = 1 ∧
      run 40554 (W a c) t = W b d ∧ potential b d = potential a c := by
  have cases : a = 0 ∨ a = 2 ∨ a = 4 ∨ 6 ≤ a := by omega
  rcases cases with rfl | rfl | rfl | h
  · by_cases h : c = 1
    · subst c; exact ⟨5,0,1,by decide,by decide,rfl,rfl,singleton,rfl⟩
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ c by omega)
    rw [show c = d+3 by omega] at hc ⊢
    exact ⟨4,d,3,by decide,by decide,by omega,rfl,exit_zero hc,(exit_prices d).1 (by omega)⟩
  · exact ⟨4,c+1,3,by decide,by decide,by omega,rfl,exit_two hc,((exit_prices c).2 hc).1⟩
  · exact ⟨7,c+3,1,by decide,by decide,by omega,rfl,exit_four hc,((exit_prices c).2 hc).2⟩
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h
    rw [show a = b+6 by omega] at ha ⊢
    refine ⟨6,b,c+6,by decide,by decide,by omega,by omega,six (by omega) hc,?_⟩
    unfold potential
    rw [show b+6+c = b+(c+6) by omega, show (b+6)%6 = b%6 by omega]

end SmallMachine40554
