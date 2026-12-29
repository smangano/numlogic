import SmallMachine1494Prefix
import SmallMachine1494TopPrices

/-!
# Three finite ladder steps of 1494 that return to the same observation

This concerns strict descent on every eligible finite segment, not a
property that is required only at the actual last visit to each width.
The example is taken from the previously studied width-57 climb in
qwidth-1494.log. Both ends of the comparison lie on the same orbit.
-/

namespace SmallMachine1494Ladder
open SmallMachineSlow SmallMachine1494Top SmallMachineGrowth
open SmallMachine1494Psi (strip)

/-- One bit of growth, a possibly empty balanced excursion never below the
new level, and another growth tick immediately available at the endpoint.
The last tick is checked but is not included in the segment. -/
def Segment (x y d : Nat) : Prop :=
  0 < d ∧ run 1494 x d = y ∧
  width (tick 1494 x) = width x + 1 ∧ width y = width x + 1 ∧
  (∀ i : Fin d, width y ≤ width (run 1494 x (i.val + 1))) ∧
  width (tick 1494 y) = width y + 1

instance (x y d : Nat) : Decidable (Segment x y d) := by unfold Segment; infer_instance

def Rung (x y : Nat) : Prop := ∃ d, Segment x y d

/-- The leading k bits, using the entire row when it is shorter. -/
def top (k x : Nat) := x / 2^(width x - k)

/-- The complete column at each row's own width, in chronological order. -/
def column (x : Nat) := start 1494 x (width x) ++ [0]

/-- Include both the raw and the leading-A-trimmed convention. -/
def front (trim : Bool) (k x : Nat) :=
  (if trim then strip (column x) else column x).take k

def seed : Nat := 0x1e6da0363a6e6ec
def a : Nat := 800228283114174169
def b : Nat := 1634549318659628005
def c : Nat := 3197798051409363630
def d : Nat := 6401831509453869289

set_option maxHeartbeats 3000000 in
theorem provenance : run 1494 seed 33 = a := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem segments : Segment a b 10 ∧ Segment b c 4 ∧ Segment c d 4 := by
  decide +kernel

theorem levels : [width a, width b, width c, width d] = [60, 61, 62, 63] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem agreement :
    top 20 a = top 20 d ∧ top 21 a ≠ top 21 d ∧
    (column a).take 39 = (column d).take 39 ∧
    (column a).take 40 ≠ (column d).take 40 ∧
    strip (column a) = column a ∧ strip (column d) = column d := by
  decide +kernel

private theorem truncate {k x : Nat} (hk : k ≤ 20) (hx : 20 ≤ width x) :
    top k x = top 20 x / 2^(20 - k) := by
  unfold top
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show width x - 20 + (20 - k) = width x - k by omega]

theorem same_top {k : Nat} (hk : k ≤ 20) : top k a = top k d := by
  rw [truncate hk (by decide +kernel : 20 ≤ width a),
      truncate hk (by decide +kernel : 20 ≤ width d), agreement.1]

theorem same_front (trim : Bool) {l : Nat} (hl : l ≤ 39) :
    front trim l a = front trim l d := by
  obtain ⟨_, _, eq, _, ha, hd⟩ := agreement
  have small := congrArg (List.take l) eq
  simp only [List.take_take, Nat.min_eq_left hl] at small
  simp only [front, ha, hd, ite_self, small]

/-- Three comparisons compose on this single concrete path. -/
theorem falls {α : Type} (r : α → α → Prop)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (R : Nat → α) (step : ∀ x y, Rung x y → r (R y) (R x)) : r (R d) (R a) := by
  obtain ⟨ab, bc, cd⟩ := segments
  exact trans (step c d ⟨4,cd⟩) (trans (step b c ⟨4,bc⟩) (step a b ⟨10,ab⟩))

/-- Any strictly decreasing score separates the two displayed rows. -/
theorem separates {α : Type} (r : α → α → Prop)
    (irr : ∀ z, ¬r z z) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (R : Nat → α) (step : ∀ x y, Rung x y → r (R y) (R x)) : R a ≠ R d := by
  have h := falls r trans R step
  intro eq
  rw [eq] at h
  exact irr _ h

/-- The two observations can be combined by any function. Taking one
length to be zero also excludes scores using the other input alone. -/
theorem no_joint_rank {k l : Nat} (hk : k ≤ 20) (hl : l ≤ 39) (trim : Bool)
    (score : Nat → List State → Nat) :
    ¬ ∀ x y, Rung x y →
      score (top k y) (front trim l y) < score (top k x) (front trim l x) := by
  intro step
  apply separates (· < ·) Nat.lt_irrefl Nat.lt_trans
    (fun x => score (top k x) (front trim l x)) step
  rw [same_top hk, same_front trim hl]

/-- Even supplying width fails if the score cannot decrease when only
width increases. This includes width plus any nonnegative reserve. -/
theorem no_monotone_width_rank {k l : Nat} (hk : k ≤ 20) (hl : l ≤ 39) (trim : Bool)
    (score : Nat → Nat → List State → Nat)
    (mono : ∀ i j u v, i ≤ j → score i u v ≤ score j u v) :
    ¬ ∀ x y, Rung x y →
      score (width y) (top k y) (front trim l y) <
      score (width x) (top k x) (front trim l x) := by
  intro step
  have h := falls (· < ·) Nat.lt_trans
    (fun x => score (width x) (top k x) (front trim l x)) step
  dsimp only at h
  rw [same_top hk, same_front trim hl] at h
  exact Nat.not_le_of_gt h (mono _ _ _ _ (by decide +kernel))

open SmallMachine1494TopPrices (width_scale tick_scale)

/-- The earlier low-bit example. The next two moves are G, so the
intervening balanced excursion can be empty. -/
theorem zeros (n : Nat) :
    Rung (2^(n+2) * 1) (2^(n+1) * 7) := by
  have first : tick 1494 (2^(n+2) * 1) = 2^(n+1) * 7 := by
    rw [tick_scale, show scan 1494 0 1 = 7 by decide +kernel]
  have second : tick 1494 (2^(n+1) * 7) = 2^n * 29 := by
    rw [tick_scale, show scan 1494 0 7 = 29 by decide +kernel]
  have inc : width (2^(n+1) * 7) = width (2^(n+2) * 1) + 1 := by
    rw [width_scale (by decide : 0 < 7), width_scale (by decide : 0 < 1),
      show width 7 = 3 by decide +kernel, show width 1 = 1 by decide +kernel]
  refine ⟨1, by decide, first, by rw [first, inc], inc, ?_, ?_⟩
  · intro i
    rw [show i.val = 0 by omega, Nat.zero_add, run, run, first]
    exact Nat.le_refl _
  · rw [second, width_scale (by decide : 0 < 29), width_scale (by decide : 0 < 7),
      show width 29 = 5 by decide +kernel, show width 7 = 3 by decide +kernel]

/-- A fixed suffix alone fails at every finite length. -/
theorem no_low_rank (k : Nat) (score : Nat → Nat) :
    ¬ ∀ x y, Rung x y → score (y % 2^k) < score (x % 2^k) := by
  intro step
  have h := step _ _ (zeros k)
  have zero (m x : Nat) : 2^(k+m) * x % 2^k = 0 := by
    rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_mod_right]
  rw [zero, zero] at h
  exact Nat.lt_irrefl _ h

#print axioms provenance
#print axioms segments
#print axioms agreement
#print axioms no_joint_rank
#print axioms no_monotone_width_rank
#print axioms no_low_rank
end SmallMachine1494Ladder
