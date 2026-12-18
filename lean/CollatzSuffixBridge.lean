import CollatzRunDescent

/-!
# Balanced meetings across different odd counts in a low-bit block

A comparison of 2z with 2z+1 pays for one extra odd tick on the
second path. A comparison of 3z with 3z+2 removes the additive
offset. All links use the same horizon, so chaining costs no time.
The statements are deterministic implications. The estimates on
how often their premises hold are separate.
-/

namespace CollatzSuffixBridge

open CollatzDescent CollatzRunDescent

/-- Endpoint and total odd count, including k earlier odd ticks. -/
def stamp (z k L : Nat) : Nat × Nat := (iterate z L, k + oddCount z L)

/-- Both the endpoint and the odd count agree after L shortcuts. -/
def Balanced (x y L : Nat) : Prop :=
  iterate x L = iterate y L ∧ oddCount x L = oddCount y L

theorem stamp_eq {x y L : Nat} (h : Balanced x y L) (k : Nat) :
    stamp x k L = stamp y k L := by
  simp only [stamp, h.1, h.2]

/-- Bridge one step in the exponent without changing the horizon L. -/
theorem step_bridge {z L : Nat} (k : Nat)
    (near : Balanced (2*z) (2*z+1) (L+1))
    (shift : Balanced (3*z) (3*z+2) L) :
    stamp z k L = stamp (3*z) (k+1) L := by
  have h := stamp_eq near k
  rw [Nat.add_comm (2*z) 1] at h
  have odd : (1 + 2*z) % 2 ≠ 0 := by omega
  simp only [stamp, iterate_succ, oddCount_succ, step_two_mul, step_one_add_two_mul,
    Nat.mul_mod_right, if_neg odd, ← Nat.add_assoc] at h
  exact h.trans (stamp_eq shift (k+1)).symm

def Link (z L : Nat) : Prop :=
  Balanced (2*z) (2*z+1) (L+1) ∧ Balanced (3*z) (3*z+2) L

/-- Align arbitrary prefix weights using one link per intervening power. -/
theorem chain_bridge {q k k' L : Nat} (le : k ≤ k')
    (links : ∀ j, k ≤ j → j < k' → Link (3^j*q) L) :
    stamp (3^k*q) k L = stamp (3^k'*q) k' L := by
  induction le with
  | refl => rfl
  | @step j hj ih =>
    obtain ⟨near,shift⟩ := links j hj (Nat.lt_succ_self j)
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (ih (fun i lo hi => links i lo (by omega))).trans (step_bridge j near shift)

/-- After s low bits, discard the offset only on a balanced meeting. -/
theorem strip_offset {q s r L : Nat}
    (hit : Balanced (iterate r s + 3^oddCount r s*q) (3^oddCount r s*q) L) :
    (iterate (r+2^s*q) (s+L), oddCount (r+2^s*q) (s+L)) =
      stamp (3^oddCount r s*q) (oddCount r s) L := by
  rw [iterate_add_steps,oddCount_add_steps,iterate_add_pow_mul,oddCount_add_pow_mul]
  exact stamp_eq hit _

/-- Two suffixes on one high part q. Their initial odd counts can be
different. Swap the suffixes if necessary to place the smaller count first. -/
theorem suffix_bridge {q s r r' L : Nat} (le : oddCount r s ≤ oddCount r' s)
    (left : Balanced (iterate r s + 3^oddCount r s*q) (3^oddCount r s*q) L)
    (right : Balanced (iterate r' s + 3^oddCount r' s*q) (3^oddCount r' s*q) L)
    (links : ∀ j, oddCount r s ≤ j → j < oddCount r' s → Link (3^j*q) L) :
    Balanced (r+2^s*q) (r'+2^s*q) (s+L) := by
  have same := ((strip_offset left).trans (chain_bridge le links)).trans (strip_offset right).symm
  exact Prod.mk.inj same

private theorem weight_one (t : Nat) : oddCount 1 t = (t+1)/2 := by
  match t with
  | 0 => decide
  | 1 => decide
  | t+2 =>
    rw [Nat.add_comm t 2, oddCount_add_steps]
    change 1 + oddCount 1 t = _
    have ih := weight_one t
    omega

/-- The first odd member of a length-2^s block (s ≥ 1) always has
central odd count in the part consumed by the first s shortcuts. -/
theorem first_odd_weight (q s : Nat) :
    oddCount (1+2^s*q) s = (s+1)/2 := by
  rw [oddCount_add_pow_mul, weight_one]

end CollatzSuffixBridge
