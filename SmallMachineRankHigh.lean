import SmallMachineRankDelay
import SmallMachineRankTrailing

/-!
# High-bit-first comparison with the most significant bits aligned

The shorter word is padded at the low end. Here a run of trailing ones
can be pumped without any approximation theorem. In both shortcut
Collatz and U, enough low ones force a segment of odd ticks that
increases width and leaves further low ones to pump, even with
bounded delays between rank decreases.
-/

namespace SmallMachineRank
open SmallMachineRegular SmallMachineU SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic

def RegularHigh (R : Rel) : Prop :=
  ∃ q, ∃ D : DFA Bool q, ∀ x y, 0 < x → 0 < y →
    (D.final (scan D D.init (bits x).reverse (bits y).reverse) ↔ R x y)

namespace High

/-- H times a power of two minus one ends in w ones. -/
theorem span {H : Nat} (h : 0 < H) (w : Nat) :
    width (H*2^w-1) = width (H-1) + w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have := Nat.mul_pos h (Nat.two_pow_pos w)
    rw [Nat.pow_succ,← Nat.mul_assoc,width,if_neg (by omega),
        show (H*2^w*2-1)/2 = H*2^w-1 by omega,ih,Nat.add_assoc]

theorem run {H w t : Nat} (h : 0 < H) (le : t ≤ w) :
    Nat.repeat (rule false) t (H*2^w-1) = 3^t*H*2^(w-t)-1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,show H*(2^t*2^a) = 2^t*(H*2^a) by ac_rfl,
      shortcut_block _ _ (Nat.mul_pos h (Nat.two_pow_pos a)),Nat.add_sub_cancel_left,
      Nat.mul_assoc]

/-- Every two odd ticks gain at least one binary place in aggregate. -/
theorem rise {H w d : Nat} (h : 0 < H) (le : 2*d ≤ w) :
    width (H*2^w-1) + d ≤ width (Nat.repeat (rule false) (2*d) (H*2^w-1)) := by
  rw [run h le,span (Nat.mul_pos (Nat.pow_pos (by decide)) h),span h]
  have scale : 2^(3*d) ≤ 3^(2*d) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have m := width_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_right H scale) 1)
  rw [Nat.mul_comm _ H,span h] at m
  omega

/-- The shared requirements along an initial run of odd ticks. -/
structure Growth (F : Nat → Nat) : Prop where
  unit : UnitChange F
  suffix : ∀ {H w t : Nat}, 0 < H → t ≤ w →
    ∃ B : Nat, 0 < B ∧ Nat.repeat F t (H*2^w-1) = B*2^(w-t)-1
  gain : ∀ {H w d : Nat}, 0 < H → 2*d ≤ w →
    width (H*2^w-1) + d ≤ width (Nat.repeat F (2*d) (H*2^w-1))

theorem collatz_growth : Growth (rule false) := by
  refine ⟨collatz_unit,?_,rise⟩
  intro H w t h le
  exact ⟨3^t*H,Nat.mul_pos (Nat.pow_pos (by decide)) h,run h le⟩

private theorem odd_run {H : Nat} (h : 0 < H) (w : Nat) :
    ∀ i < w, orbit (H*2^w-1) i % 2 = 1 := by
  apply (first_odd_iff _ _).mpr
  exact ⟨H,by rw [Nat.sub_add_cancel (Nat.mul_pos h (Nat.two_pow_pos w)),Nat.mul_comm]⟩

private theorem u_iter (x t : Nat) : Nat.repeat U t x = orbit x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.repeat,ih]; rfl

theorem u_growth : Growth U := by
  refine ⟨u_unit,?_,?_⟩
  · intro H w t h le
    rw [u_iter]
    have div : 2^(w-t) ∣ orbit (H*2^w-1) t + 1 := by
      apply (first_odd_iff _ _).mp
      intro i hi
      rw [← orbit_add]
      exact odd_run h w _ (by omega)
    obtain ⟨B,e⟩ := div
    rw [Nat.mul_comm _ B] at e
    exact ⟨B,by cases B <;> simp_all,by omega⟩
  · intro H w d h le
    have exact_gain (t : Nat) (ht : t ≤ w) :
        width (orbit (H*2^w-1) t) = width (H*2^w-1) + t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [orbit,width_odd (odd_run h w t ht),ih (by omega),Nat.add_assoc]
    rw [u_iter,exact_gain _ le]
    omega

/-- Spend 2d low ones on the initial rise, reserving r for the
possible overshoot and q for a pumpable suffix. -/
def budget (q r : Nat) : Nat := 2*(q+r+2)+r+q

theorem passage {F : Nat → Nat} {R : Rel} {H w r : Nat} (growth : Growth F) (tr : Trans R)
    {L : Nat} (delay : DelayedAbove F R r L) (q : Nat) (h : 0 < H)
    (hw : budget q r + width L ≤ w) :
    ∃ B b : Nat, 0 < B ∧ q ≤ b ∧ width (H*2^w-1) + q ≤ width (B*2^b-1) ∧
      R (H*2^w-1) (B*2^b-1) := by
  let d := q+r+2
  change 2*d+r+q+width L ≤ w at hw
  have hd : d = q+r+2 := rfl
  have gain := growth.gain (w:=w) (d:=d) h (by omega)
  have len := span h w
  obtain ⟨k,hk,less⟩ := segment_above growth.unit tr delay
    (x:=H*2^w-1) (t:=2*d) (by omega) (by omega)
  have tail := width_floor growth.unit (Nat.repeat F (2*d) (H*2^w-1)) k
  rw [← repeat_add] at tail
  obtain ⟨B,hB,after⟩ := growth.suffix (w:=w) (t:=2*d+k) h (by omega)
  rw [after] at tail less
  exact ⟨B,w-(2*d+k),hB,by omega,by omega,less⟩

end High

/-- Every seed with sufficiently many trailing ones has a lower seed
with the same property. Thus a high-first comparator with the top bits
aligned cannot certify even a bounded wait for a strict decrease. -/
theorem High.Growth.impossible {F : Nat → Nat} {R : Rel} {r L : Nat} (growth : High.Growth F)
    (reg : RegularHigh R) (tr : Trans R) (wf : WellFounded (Edge R))
    (delay : DelayedAbove F R r L) : False := by
  obtain ⟨q,D,correct⟩ := reg
  have enough : 0 < High.budget q r := by unfold High.budget; omega
  have impossible (x : Nat) :
      ∀ H w : Nat, 0 < H → High.budget q r + width L ≤ w → x = H*2^w-1 → False := by
    induction x using wf.induction with
    | h x ih =>
      rintro H w h hw rfl
      have pos := High.span h w
      have hx : 0 < H*2^w-1 := width_pos.mp (by omega)
      obtain ⟨B,b,hB,hb,gap,less⟩ := High.passage growth tr delay q h hw
      have hy : 0 < B*2^b-1 := width_pos.mp (by omega)
      obtain ⟨W,hw',acc⟩ := pump_trailing D hB hb gap
        ((correct _ _ hx hy).mpr less) (High.budget q r + width L)
      have hz : 0 < B*2^W-1 := width_pos.mp (by rw [High.span hB]; omega)
      exact ih _ ⟨hx,hz,(correct _ _ hx hz).mp acc⟩ B W hB hw' rfl
  exact impossible _ 1 (High.budget q r + width L) (by decide) (Nat.le_refl _) rfl

theorem no_high_delayed {R : Rel} {r : Nat} (reg : RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : Delayed (rule false) R r) : False :=
  High.collatz_growth.impossible (L:=1) reg tr wf delay

theorem no_high_ranking {R : Rel} (reg : RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (drop : Drops (rule false) R) : False :=
  no_high_delayed reg tr wf (delayed_one drop)

theorem no_high_u_delayed {R : Rel} {r : Nat} (reg : RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : Delayed U R r) : False :=
  High.u_growth.impossible (L:=1) reg tr wf delay

theorem no_high_u_ranking {R : Rel} (reg : RegularHigh R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (drop : Drops U R) : False :=
  no_high_u_delayed reg tr wf (delayed_one drop)

end SmallMachineRank
