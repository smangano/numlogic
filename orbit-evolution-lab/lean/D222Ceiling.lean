import OELPrice
import D217Window

/-!
D2.22 replaces a bound for one start, uniformly in time. Expose the intermediate
bounds in OELPrice.Valid.cycles and D217Window.Valid.cycles separately. Neither
a repeat nor the removed scanner-specific proof is needed to derive a bound.
-/
namespace D222
open SmallMachineSlow SmallMachineBound OELPrice

/-- A separate price ceiling for each residue class of times suffices. -/
theorem price_ceiling {c g : Nat} {r : Reader} {tab : List Node}
    (h : OELPrice.Valid c g r tab) (x : Nat) : ∃ b, ∀ t, run c x t ≤ b := by
  obtain ⟨b, hb⟩ := finite_max (fun i => price r 0 (run c x i)) g
  refine ⟨2^b, fun t => ?_⟩
  have hw := Nat.le_trans (h.width_bound x t) (hb _ (Nat.mod_lt _ h.2.1))
  exact Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) hw)

/-- A closed width window keeps every iterate below a bound on the first g. -/
theorem window_ceiling {c g cap : Nat} {tab : List (List State)}
    (h : D217Window.Valid c g cap tab) (hf : Flushes c) (x : Nat) :
    ∃ b, ∀ t, run c x t ≤ b := by
  obtain ⟨m, hm⟩ := finite_max (run c x) g
  suffices ∀ i, run c x i < 2^(m+g) from ⟨_, fun i => Nat.le_of_lt (this i)⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < g
    · exact Nat.lt_of_le_of_lt (Nat.le_trans (hm i small) (Nat.le_add_right m g))
        Nat.lt_two_pow_self
    have prev := ih (i-g) (by have := h.1; omega)
    have bound := h.window hf _ m prev
    rw [← SmallMachinePump.run_add, Nat.sub_add_cancel (by omega)] at bound
    exact Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h.2.1 m))

end D222
