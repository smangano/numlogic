import SmallMachineDivergence

/-!
# The six uncategorized tables

Each column below uses one transition table with three different starting
states. The C-start in the first column projects onto the B-start after
deleting the lowest bit. These are reductions, not proofs of divergence.
-/

namespace SmallMachineRemainder
open SmallMachineSlow SmallMachineDivergence

/-- A relabeling may change which state starts the scan. -/
def SameRows (c d : Nat) (f : State → State) : Prop :=
  Flushes c ∧ Flushes d ∧ (∀ q, flush c q = flush d (f q)) ∧
  ∀ (q : State) (b : Bit), out c q b = out d (f q) b ∧
    f (next c q b) = next d (f q) b

instance (c d : Nat) (f : State → State) : Decidable (SameRows c d f) := by
  unfold SameRows
  infer_instance

theorem SameRows.scan_eq {c d : Nat} {f : State → State} (h : SameRows c d f)
    (q : State) (x : Nat) : scan c q x = scan d (f q) x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; rw [scan_zero,scan_zero,h.2.2.1]
    have e := h.2.2.2 q (low x)
    rw [scan_step h.1, scan_step h.2.1, ih _ (by omega), e.1, e.2]

def swapAB (q : State) : State := if q = 0 then 1 else if q = 1 then 0 else 2
def swapAC (q : State) : State := if q = 0 then 2 else if q = 2 then 0 else 1

theorem phases :
    SameRows 1611 20358 swapAB ∧ SameRows 28707 20358 swapAC ∧
    SameRows 23643 11286 swapAB ∧ SameRows 28724 11286 swapAC := by decide

theorem projection (x : Nat) : tick 28707 x / 2 = tick 1611 (x/2) := by
  have eq : ∀ b, next 28707 0 b = 1 := by decide
  rw [tick_step phases.2.1.1, eq, phases.2.1.scan_eq]
  unfold tick
  rw [phases.1.scan_eq]
  rfl

theorem same_orbit (x t : Nat) : run 28707 x t / 2 = run 1611 (x/2) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, projection, ih, run]

theorem same_escape (x : Nat) : Escapes 28707 x ↔ Escapes 1611 (x/2) := by
  constructor
  · intro h b
    obtain ⟨t,ht⟩ := h (2*b+1)
    refine ⟨t,fun s hs => ?_⟩
    rw [← same_orbit]
    have := ht s hs
    omega
  · intro h b
    obtain ⟨t,ht⟩ := h b
    refine ⟨t,fun s hs => ?_⟩
    have := ht s hs
    rw [← same_orbit] at this
    omega

theorem equivalent : Diverges 28707 ↔ Diverges 1611 := by
  constructor
  · rintro ⟨_,x,h⟩
    exact ⟨phases.1.1, x/2, (same_escape x).mp h⟩
  · rintro ⟨_,x,h⟩
    refine ⟨phases.2.1.1,2*x,(same_escape _).mpr ?_⟩
    rwa [show 2*x/2 = x by omega]

/-- The three scans whose C state always returns to B never shrink in width. -/
theorem width_floor (c : Nat) (hc : c = 20358 ∨ c = 1611 ∨ c = 28707)
    (x k : Nat) (hx : 2^k ≤ x) : 2^k ≤ tick c x := by
  have cert : Flushes c ∧ ∀ q, 0 < flush c (next c q 1) := by
    rcases hc with rfl|rfl|rfl <;> decide
  have strong (z : Nat) (q : State) (w : Nat) (hz : 2^w ≤ z) :
      2^(w+1) ≤ scan c q z := by
    induction z using Nat.strongRecOn generalizing w q with
    | ind z ih =>
      rw [scan_step cert.1]
      by_cases small : z = 1
      · subst z
        have hw : w = 0 := by have := Nat.lt_two_pow_self (n := w); omega
        subst w
        have ht := cert.2 q
        rw [show low 1 = 1 by decide, show (1 : Nat)/2 = 0 by decide,scan_zero]
        omega
      have pos := Nat.two_pow_pos w
      have h : 2^(w-1) ≤ z/2 := by
        cases w with
        | zero => simp; omega
        | succ i => rw [Nat.pow_succ] at hz; simp; omega
      have step := ih (z/2) (by omega) (next c q (low z)) (w-1) h
      have mono := Nat.pow_le_pow_right (n := 2) (by decide) (show w ≤ w-1+1 by omega)
      rw [Nat.pow_succ]
      omega
  have := strong x 0 k hx
  rw [Nat.pow_succ] at this
  unfold tick
  omega

end SmallMachineRemainder
