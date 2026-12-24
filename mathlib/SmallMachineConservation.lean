import SmallMachineConservationCycles
import SmallMachine14247Census

/-!
# Applying S1 and S2 to the seven remaining three-state representatives

The abstract scanner uses the unmodified SmallMachineSlow.scan and
tick functions. Membership refers to the checked census after 14247.
-/
namespace SmallMachineConservation
open SmallMachineSlow SmallMachineFamilies
open SmallMachine14247Census (remainingTargets)
noncomputable section

/-- Interpret a code with a consistent zero tail and distinct emissions
in each row as a scanner. -/
def ofCode (a : ℕ) (hz : Flushes a) (hp : permutationRows a) : Scanner State where
  start := 0
  step := SmallMachineSlow.next a
  emit q b := ⟨out a q b, Nat.mod_lt _ (by decide)⟩
  scan := scan a
  rule q b x := by
    rw [scan_step hz, show low (2*x+b.val) = b by
      apply Fin.ext; change (2*x+b.val)%2 = b.val; omega, show (2*x+b.val)/2 = x by omega]
    exact Nat.add_comm _ _
  keeps q e := hp q (congrArg Fin.val e)

theorem ofCode_tick (a : ℕ) (hz : Flushes a) (hp : permutationRows a) (x : ℕ) :
    (ofCode a hz hp).tick x = tick a x := rfl

theorem target_rows : ∀ a ∈ remainingTargets, Flushes a ∧ permutationRows a := by
  decide +kernel

def target (a : ℕ) (ha : a ∈ remainingTargets) : Scanner State :=
  ofCode a (target_rows a ha).1 (target_rows a ha).2

theorem target_flush (a : ℕ) (ha : a ∈ remainingTargets) :
    (target a ha).FlushBound 2 := by
  intro q
  change scan a q 0 < 2^2
  rw [scan_zero, flush]
  have small (r : State) : out a r 0 < 2 := Nat.mod_lt _ (by decide)
  have := small q
  have := small (SmallMachineSlow.next a q 0)
  omega

variable {R : Type}

/-- S1 on the seven actual ticks, with the two-cell flush bound. -/
theorem S1_seven (a : ℕ) (ha : a ∈ remainingTargets)
    (P : Reader R) {W : ℝ} (h : P.Bounded W) (n : ℕ) :
    |avg (n+1) (fun x => P.value x - P.value (tick a x))| ≤ 7*W := by
  have t := S1 (target a ha) P (target_flush a ha) h n
  rw [show ((2:ℕ):ℝ)+5 = 7 by norm_num] at t
  exact t

/-- S2 on every remaining representative for a one-tick inequality in
either direction. The conclusion is about cycles of the product graph. -/
theorem S2_seven [Finite R] (a : ℕ) (ha : a ∈ remainingTargets) (P : Reader R)
    (mono : (∀ x, P.value (tick a x) ≤ P.value x) ∨ (∀ x, P.value x ≤ P.value (tick a x)))
    (p : Vertex State R) (hr : Reachable (target a ha) P p) (hc : ClosedAt (target a ha) P p)
    (w : List Bit) (hw : (product (target a ha) P).walk p w = p) :
    (product (target a ha) P).total p w = 0 := by
  rcases mono with down | up
  · exact S2 _ _ down _ hr hc _ hw
  · exact S2_rising _ _ up _ hr hc _ hw

end
end SmallMachineConservation
