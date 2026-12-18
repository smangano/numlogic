import CollatzCoalescence

/-!
# Four consecutive exact-nine representatives with a common future

These are actual seeds. The same 69-shortcut merger persists under every
common translation by a multiple of 2^69, preserving the ordinary clock.
-/

namespace CollatzDensityQuartet

open CollatzDescent CollatzRunDescent CollatzCoalescence

def seed (j : Nat) := 511 + 1024 * (2112 + j)

set_option maxRecDepth 4096 in
/-- The four paths meet at 551 after 105 ordinary steps. -/
theorem meet : ∀ j : Fin 4,
    iterate (seed j) 69 = 551 ∧ oddCount (seed j) 69 = 36 := by decide

set_option maxRecDepth 4096 in
/-- The first arrival is at shortcut 99 with 49 odd departures, or 148
ordinary steps. The bounded tests also exclude an earlier arrival. -/
theorem first_hit : ∀ j : Fin 4,
    iterate (seed j) 99 = 1 ∧ oddCount (seed j) 99 = 49 ∧
    ∀ h : Fin 99, iterate (seed j) h ≠ 1 := by decide +kernel

/-- At every higher-bit extension, all four actual paths still agree at
the same ordinary time. The index shift in the row is 2^59 times q. -/
theorem lifted_meet (j : Fin 4) (q : Nat) :
    iterate (seed j + 2^69*q) 69 = 551 + 3^36*q ∧
    oddCount (seed j + 2^69*q) 69 = 36 := by
  rw [iterate_add_pow_mul, oddCount_add_pow_mul, (meet j).1, (meet j).2]
  exact ⟨rfl, rfl⟩

/-- All four members of each lifted row block have the same eventual fate. -/
theorem same_fate (i j : Fin 4) (q : Nat) :
    ReachesCycle (seed i + 2^69*q) ↔ ReachesCycle (seed j + 2^69*q) := by
  have eq := (lifted_meet i q).1.trans (lifted_meet j q).1.symm
  exact ⟨reaches_cycle_of_merge _ _ 69 69 eq.symm,
    reaches_cycle_of_merge _ _ 69 69 eq⟩

end CollatzDensityQuartet
