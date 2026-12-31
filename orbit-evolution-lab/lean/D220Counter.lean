import SmallMachineSlow
import D218Fold

/-!
# Counter bounds on a scanner tail

A product state records the scanner state, the counter reading its output
and a second copy reading its input. A certificate selects a closed subset
of these twelve states and bounds the excess output score at each state.
It gives a local inequality for arbitrary tails, without any orbit claim.
-/

namespace D220
open SmallMachineSlow

structure Counter where
  step : Bit → Bit → Bit
  pay : Bit → Bit → Nat
  stop : Bit → Nat

/-- Read the canonical digits from low to high. At zero pay only the terminal charge. -/
def score (d : Counter) (k : Bit) (x : Nat) : Nat :=
  D218.fold (fun b tail i => d.pay i (low b) + tail (d.step i (low b))) d.stop x k

theorem score_zero (d : Counter) (k : Bit) : score d k 0 = d.stop k := by
  unfold score
  rw [D218.foldZero]

theorem score_step (d : Counter) (k : Bit) (x : Nat) (pos : 0 < x) :
    score d k x = d.pay k (low x) + score d (d.step k (low x)) (x/2) := by
  have low_eq : low (x % 2) = low x := by
    apply Fin.ext
    simp [low]
  unfold score
  rw [D218.foldStep _ _ _ pos]
  simp only [low_eq]

theorem score_bit (d : Counter) (k : Bit) (b : Bit) (x : Nat)
    (pos : 0 < 2*x+b.val) :
    score d k (2*x+b.val) = d.pay k b + score d (d.step k b) x := by
  have lo : low (2*x+b.val) = b := by
    apply Fin.ext
    change (2*x+b.val) % 2 = b.val
    omega
  rw [score_step d k _ pos, lo, show (2*x+b.val)/2 = x by omega]

/-- Read exactly n low digits, with no terminal charge. The remaining
counter state and the accrued charge are independent of the upper tail. -/
def scorePrefix (d : Counter) : Bit → Nat → Nat → Bit × Nat
  | k, 0, _ => (k, 0)
  | k, n+1, r =>
    let tail := scorePrefix d (d.step k (low r)) n (r/2)
    (tail.1, d.pay k (low r) + tail.2)

/-- A positive tail ensures all n low digits occur in the canonical word.
The empty tail must be checked separately, because leading zeros are absent. -/
theorem score_pack (d : Counter) (k : Bit) (n r : Nat) (j : Bit) (fee z : Nat)
    (hz : 0 < z) (check : r < 2^n ∧ scorePrefix d k n r = (j, fee)) :
    score d k (2^n*z + r) = score d j z + fee := by
  induction n generalizing k r fee with
  | zero =>
    obtain ⟨hr, h⟩ := check
    have h0 : r = 0 := by simpa using hr
    simp only [scorePrefix, Prod.mk.injEq] at h
    simp [h0, h.1, ← h.2]
  | succ n ih =>
    obtain ⟨hr, h⟩ := check
    rw [Nat.pow_succ] at hr
    simp only [scorePrefix, Prod.mk.injEq] at h
    have tail := ih (d.step k (low r)) (r/2)
      (scorePrefix d (d.step k (low r)) n (r/2)).2
      ⟨by omega, Prod.ext h.1 rfl⟩
    rw [Nat.pow_succ, Nat.mul_right_comm]
    have decomp : 2^n*z*2 + r = 2*(2^n*z + r/2) + (low r).val := by
      change 2^n*z*2 + r = 2*(2^n*z + r/2) + r%2
      omega
    have pos := Nat.mul_pos (Nat.two_pow_pos n) hz
    rw [decomp, score_bit _ _ _ _ (by omega), tail, ← h.2]
    omega

abbrev Reach := State → Bit → Bit → Bool
abbrev Potential := State → Bit → Bit → Nat

private def emitted (c : Nat) (q : State) (b : Bit) : Bit :=
  ⟨out c q b, Nat.mod_lt _ (by decide)⟩

/-- The first condition permits overcharging a zero output padded by a high
zero. The second checks the actual terminal output of the scanner. -/
def Valid (c : Nat) (d : Counter) (r : Reach) (p : Potential) : Prop :=
  (∀ i : Bit, d.stop i ≤ d.pay i 0 + d.stop (d.step i 0)) ∧
  ∀ (q : State) (i j : Bit), r q i j = true →
    score d i (flush c q) ≤ d.stop j + p q i j ∧
    ∀ b : Bit,
      let a := emitted c q b
      let u := next c q b
      let v := d.step i a
      let w := d.step j b
      r u v w = true ∧ d.pay i a + p u v w ≤ d.pay j b + p q i j

instance (c : Nat) (d : Counter) (r : Reach) (p : Potential) :
    Decidable (Valid c d r p) := by
  unfold Valid
  infer_instance

private theorem padded_bit {d : Counter}
    (pad : ∀ i : Bit, d.stop i ≤ d.pay i 0 + d.stop (d.step i 0))
    (i a : Bit) (x : Nat) :
    score d i (2*x+a.val) ≤ d.pay i a + score d (d.step i a) x := by
  by_cases pos : 0 < 2*x+a.val
  · exact Nat.le_of_eq (score_bit d i a x pos)
  have ha : a = 0 := by apply Fin.ext; change a.val = 0; omega
  have hx : x = 0 := by omega
  subst x a
  change score d i 0 ≤ d.pay i 0 + score d (d.step i 0) 0
  rw [score_zero, score_zero]
  exact pad i

theorem score_scan {c : Nat} {d : Counter} {r : Reach} {p : Potential}
    (hf : Flushes c) (hv : Valid c d r p) (q : State) (i j : Bit) (x : Nat)
    (hr : r q i j = true) :
    score d i (scan c q x) ≤ score d j x + p q i j := by
  induction x using Nat.strongRecOn generalizing q i j with
  | ind x ih =>
    obtain ⟨base, steps⟩ := hv.2 q i j hr
    by_cases hz : x = 0
    · subst x
      rw [scan_zero, score_zero]
      exact base
    obtain ⟨closed, edge⟩ := steps (low x)
    have tail := ih (x/2) (by omega) _ _ _ closed
    rw [scan_step hf, Nat.add_comm (out c q (low x)), score_step d j x (by omega)]
    apply Nat.le_trans (padded_bit hv.1 i (emitted c q (low x)) _)
    omega

end D220
