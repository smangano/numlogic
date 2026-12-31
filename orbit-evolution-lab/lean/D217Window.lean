import SmallMachineGrowth
import SmallMachineBound

/-!
A list-based version of SmallMachine14247Window.width_bound for any
flushing scanner. These short windows can enumerate the initial prefixes
directly. The final step uses the finite initial bound as in
SmallMachineWidthAudit.W.cycles. No machine-specific proof is imported.
-/
namespace D217Window
open SmallMachineSlow SmallMachineGrowth SmallMachineBound

/-- Every discarded prefix starts in the table. Both inputs keep the
stack in the table, and the output on the remaining zeros fits in cap bits. -/
def Valid (c g cap : Nat) (tab : List (List State)) : Prop :=
  0 < g ∧ cap ≤ g ∧
  (∀ p ∈ List.range (2^g), start c p g ∈ tab) ∧
  ∀ qs ∈ tab, stack c qs 0 < 2^cap ∧
    (feed c qs 0).1 ∈ tab ∧ (feed c qs 1).1 ∈ tab

instance (c g cap : Nat) (tab : List (List State)) : Decidable (Valid c g cap tab) := by
  unfold Valid
  infer_instance

variable {c g cap : Nat} {tab : List (List State)}

private theorem stack_bound (h : Valid c g cap tab) (hf : Flushes c)
    (n z : Nat) (hz : z < 2^n) (qs : List State) (hq : qs ∈ tab) :
    stack c qs z < 2^(n+cap) := by
  induction n generalizing z qs with
  | zero =>
    have eq : z = 0 := by simpa using hz
    rw [eq, Nat.zero_add]
    exact (h.2.2.2 qs hq).1
  | succ n ih =>
    obtain ⟨_, zero, one⟩ := h.2.2.2 qs hq
    have step : (feed c qs (z%2)).1 ∈ tab := by
      rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with e | e
      · rw [e]; exact zero
      · rw [e]; exact one
    rw [Nat.pow_succ] at hz
    have half := ih (z/2) (by omega) _ step
    have bit := feed_bit c qs (z%2) (by omega)
    rw [stack_step hf, show n+1+cap = n+cap+1 by omega, Nat.pow_succ]
    omega

theorem Valid.window (h : Valid c g cap tab) (hf : Flushes c)
    (x n : Nat) (hx : x < 2^(n+g)) : run c x g < 2^(n+cap) := by
  have hp := Nat.mod_lt x (Nat.two_pow_pos g)
  have eq := start_eq hf (x % 2^g) (x / 2^g) g
  rw [Nat.mod_add_div, Nat.div_eq_of_lt hp, Nat.zero_add] at eq
  rw [eq]
  exact stack_bound h hf n _ (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_comm g n]))
    _ (h.2.2.1 _ (List.mem_range.mpr hp))

-- Standalone conclusion. Composition uses only the preceding window bound.
/-- The first g values bound the starting points of all residue classes. -/
theorem Valid.cycles (h : Valid c g cap tab) (hf : Flushes c) : Cycles c := by
  refine ⟨hf, fun x => repeat_of_bounded ?_⟩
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

end D217Window
