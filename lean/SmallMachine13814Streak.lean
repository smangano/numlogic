import SmallMachine13814Barrier

/-!
# Consecutive climbs of the 13814 barrier

Claude's climbing-streak argument, with the correction for low barriers
on the message board (2026-12-23). When each climb appends the same bit
d, the newly created free cells are ones except for the top two, which
hold d. This statement applies only to cells that still exist. At height
two, for example, the first member of that pair has already fallen off.

The proof reads the final three cells backwards through the scanner.
Having two equal free bits around a frozen one cancels their two
contributions to the running XOR. The cells below then propagate B.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

/-- Only the new cells at or above the moving cut are constrained. -/
private def Suffix (p : Pair) (b cut : Nat) (d : Bit) : Prop :=
  ∀ j, cut ≤ j → j < b → ¬ Frozen p j →
    wire p j = if b ≤ j+3 then d else 1

/-- Any new free cell with at least three cells left to scan before
the barrier must be reached in state B. -/
private theorem suffix_B {p : Pair} {b cut : Nat} {d : Bit}
    (hb : Barrier p b) (arr : atCell p b = 1) (s : Suffix p b cut d)
    (j : Nat) (hc : cut ≤ j) (hj : j+3 ≤ b) (free : ¬ Frozen p j) :
    atCell p j = 1 := by
  have bit := s j hc (by omega) free
  have bit1 := hb.2.2 (j+1) (by omega) ((frozen_succ ..).mpr free)
  have free2 : ¬ Frozen p (j+2) := by
    unfold Frozen at *
    omega
  by_cases last : b = j+3
  · have bit2 := s (j+2) (by omega) (by omega) free2
    rw [if_pos (by omega)] at bit bit2
    have chk : ∀ z : Bit, ∀ a : State, a = 0 ∨ a = 1 →
        next 13814 (next 13814 (next 13814 a z) 1) z = 1 → a = 1 := by decide
    rw [last, atCell_succ p (j+2), atCell_succ p (j+1), atCell_succ,
        bit2, bit1, bit] at arr
    exact chk _ _ ((cell_states hb (by omega : j ≤ b)).2 free) arr
  · have lt : (j+2)+3 ≤ b := by
      have fr := hb.1
      unfold Frozen at fr free
      omega
    have carry := suffix_B hb arr s (j+2) (by omega) lt free2
    rw [if_neg (by omega)] at bit
    rw [atCell_succ p (j+1), atCell_succ, bit1, bit] at carry
    have chk : ∀ a : State, next 13814 (next 13814 a 1) 1 = 1 → a = 1 := by decide
    exact chk _ carry
termination_by b-j
decreasing_by omega

/-- One climb consumes the low cell, propagates the old top free bit
if it survives, and adds a new free bit at the top. -/
private theorem suffix_step {p : Pair} {b cut : Nat} {d : Bit}
    (hb : Barrier p b) (arr : atCell p b = 1) (above : wire p (b+1) = d)
    (s : Suffix p b cut d) : Suffix (step p) (b+1) (cut-1) d := by
  intro j hc hj hf
  have free : ¬ Frozen p (j+1) := fun h => hf ((frozen_step ..).mpr h)
  apply Fin.ext
  rw [wire_step]
  by_cases newCell : j = b
  · subst j
    rw [atCell_succ, arr, hb.2.1, above, if_pos (by omega)]
    exact (show ∀ z : Bit, out 13814 (next 13814 1 0) z = z.val by decide) d
  have fr := hb.1
  have lt : j+1 < b := by
    unfold Frozen at fr free
    omega
  by_cases near : b+1 ≤ j+3
  · have bit := s (j+1) (by omega) lt free
    rw [if_pos (by omega)] at bit
    rw [show b = (j+1)+1 by omega, atCell_succ, bit] at arr
    rw [if_pos near, bit]
    have chk : ∀ a : State, ∀ z : Bit, next 13814 a z = 1 → out 13814 a z = z.val := by
      decide
    exact chk _ _ arr
  · have many : (j+1)+3 ≤ b := by
      unfold Frozen at fr free
      omega
    rw [if_neg near, suffix_B hb arr s (j+1) (by omega) many free]
    exact (show ∀ z : Bit, out 13814 1 z = (1 : Bit).val by decide) _

private theorem early_A (r : Pair) : ∃ k ≤ 3, q (steps r k).1 = 0 := by
  have table : ∀ i : Phase, q i = 0 ∨ q (i+1) = 0 ∨ q (i+1+1) = 0 ∨
      q (i+1+1+1) = 0 := by decide
  rcases table r.1 with ha|ha|ha|ha
  · exact ⟨0, by decide, ha⟩
  · exact ⟨1, by decide, ha⟩
  · exact ⟨2, by decide, ha⟩
  · exact ⟨3, by decide, ha⟩

/-- Once the old cells have shifted away and the barrier has reached
height two, the next phase starting in A contradicts the suffix rule.
Thus even the finite list of times 0 through b+5 cannot all climb. -/
theorem climb_bound (p : Pair) (b : Nat) (d : Bit)
    (h : ∀ t ≤ b+5, Barrier (steps p t) (b+t) ∧ atCell (steps p t) (b+t) = 1 ∧
      wire (steps p t) (b+t+1) = d) : False := by
  have suf (t : Nat) (ht : t ≤ b+5) : Suffix (steps p t) (b+t) (b-t) d := by
    induction t with
    | zero => intro j hc hj _; omega
    | succ t ih =>
      obtain ⟨hb, ha, hd⟩ := h t (by omega)
      rw [show b-t.succ = b-t-1 by omega]
      exact suffix_step hb ha hd (ih (by omega))
  obtain ⟨k,hk,hstart⟩ := early_A (steps p (max b 2))
  rw [← steps_add] at hstart
  let t := max b 2 + k
  change q (steps p t).1 = 0 at hstart
  have ht : t ≤ b+5 := by unfold t; omega
  obtain ⟨hb, ha, _⟩ := h t ht
  have even : (steps p t).1.val % 2 = 0 :=
    (show ∀ i : Phase, q i = 0 → i.val % 2 = 0 by decide) _ hstart
  have free : ¬ Frozen (steps p t) 0 := by unfold Frozen; omega
  have ge : 3 ≤ b+t := by
    have fr := hb.1
    have : 2 ≤ t := by unfold t; omega
    unfold Frozen at fr
    omega
  have atZero := suffix_B hb ha (suf t ht) 0 (by unfold t; omega) ge free
  have one : q (steps p t).1 = 1 := congrArg Fin.val atZero
  omega

theorem no_climb (p : Pair) (b : Nat) (d : Bit)
    (h : ∀ t : Nat, Barrier (steps p t) (b+t) ∧ atCell (steps p t) (b+t) = 1 ∧
      wire (steps p t) (b+t+1) = d) : False :=
  climb_bound p b d (fun t _ => h t)

end SmallMachine13814.Sync
