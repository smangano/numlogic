import BooleanExhaustion

/-!
# All future parity words at a prescribed odd count

The clock starts at the exact tick at which the last input wire
has been read. No additional delay is required. The input may vary.
-/
namespace BooleanMachine

open CollatzDescent

private theorem two_unit (h : Nat) : 2^h % 3 ≠ 0 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

/-- Two consecutive representatives in the upper half suffice. -/
private theorem choose_lift {r d m : Nat} (hr : r < d) (hd : d%3 ≠ 0) (big : 4*d < m) :
    ∃ u, m < 2*(r+d*u) ∧ r+d*u < m ∧ (r+d*u)%3 ≠ 0 := by
  let a := m/2-r
  let q := a/d+1
  have f := Nat.mod_add_div a d
  have g := Nat.mod_lt a (by omega : 0 < d)
  have l : m < 2*(r+d*q) ∧ r+d*q ≤ m/2+d := by
    unfold q
    rw [Nat.mul_succ]
    unfold a at *
    omega
  by_cases c : (r+d*q)%3 = 0
  · refine ⟨q+1,?_⟩
    rw [Nat.mul_succ d q, ← Nat.add_assoc r (d*q) d]
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.add_mod,c,Nat.zero_add,Nat.mod_mod]
    exact hd
  · exact ⟨q, l.1, by omega, c⟩

theorem exhaustion_words (s h : Nat) (space : 4*2^h < 3^s)
    (word : Nat → Nat) (bits : ∀ i, word i < 2) :
    ∃ n x, 2^n ≤ x ∧ x < 2^(n+1) ∧ oddCount x (n+1) = s ∧
      ∀ i < h, iterate (iterate x (n+1)) i % 2 = word i := by
  obtain ⟨r,hr,parities⟩ := parity_prefix_realized word bits h
  obtain ⟨u,hi,lo,unit⟩ := choose_lift hr (two_unit h) space
  obtain ⟨n,x,a,b,c,e⟩ := exact_exhaustion s _ hi lo unit
  refine ⟨n,x,a,b,c,?_⟩
  intro i lt
  rw [e,prefix_parity_preserved _ _ _ _ lt,parities i lt]

end BooleanMachine
