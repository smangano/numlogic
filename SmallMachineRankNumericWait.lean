import SmallMachineRankNumeric
import SmallMachineRankHigh

/-!
# Two explicit waits for the numerical comparator

The guard examples give seeds with long trailing runs of ones. For
ordinary numerical order we can check their waits using only the
initial odd steps and the maximum width loss in one subsequent tick.
This argument never evaluates either large orbit.
-/
namespace SmallMachineRank.Low.Numeric
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic

/-- During the initial w odd ticks the factor 3^t is at least 2^t.
After 2d of those ticks the width has grown by at least d. Even if
every further step loses a bit, the width stays above the initial
width for another d−1 ticks. -/
theorem run_wait {H w t : Nat} (pos : 0 < H) (time : t < 3*(w/2)) :
    H*2^w-1 ≤ Nat.repeat (rule false) t (H*2^w-1) := by
  by_cases early : t ≤ w
  · rw [High.run pos early]
    apply Nat.sub_le_sub_right
    have scale := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) t
    calc
      H*2^w = 2^t*H*2^(w-t) := by
        rw [Nat.mul_comm (2^t) H,Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le early]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right H scale)
  have rise := High.rise pos (show 2*(w/2) ≤ w by omega)
  have tail := width_floor collatz_unit
    (Nat.repeat (rule false) (2*(w/2)) (H*2^w-1)) (t-2*(w/2))
  rw [← repeat_add,Nat.add_sub_of_le (by omega : 2*(w/2) ≤ t)] at tail
  apply Nat.le_of_not_lt
  intro smaller
  have := width_mono (Nat.le_of_lt smaller)
  omega

/-- The shifted seed for H = 2^k + 3. -/
def shifted (k V : Nat) : Nat := (3*(2^k+3))*2^(V-2)-1

theorem shifted_width {k V : Nat} (hk : 4 ≤ k) (hv : 2 ≤ V) :
    width (shifted k V) = k+V := by
  have small : 8 < 2^k :=
    Nat.lt_of_lt_of_le (by decide : 8 < 2^4) (Nat.pow_le_pow_right (by decide) hk)
  rw [shifted,High.span (by omega : 0 < 3*(2^k+3)),
      show 3*(2^k+3)-1 = 3*2^k+8 by omega,
      width_plus (by decide : 0 < 3) small,show width 3 = 2 by decide +kernel]
  omega

/-- Every tick is compared against the same seed. The two inequalities
on the parameters control the cutoff and the duration separately. -/
theorem shifted_wait {k V r : Nat} (hk : 4 ≤ k) (hv : 2 ≤ V)
    (big : 256 < k+V) (time : r < 3*((V-2)/2)) :
    width (shifted k V) = k+V ∧ ∀ t, t ≤ r →
      2^256-1 < Nat.repeat (rule false) t (shifted k V) ∧
      ¬D.Accepts (bits (shifted k V)) (Nat.repeat (rule false) t (shifted k V)) := by
  have len := shifted_width hk hv
  have cutoff : width (2^256-1) = 256 := by
    simpa only [Nat.one_mul,Nat.sub_self,show width 0 = 0 by decide +kernel,Nat.zero_add]
      using High.span (by decide : 0 < 1) 256
  have above : 2^256-1 < shifted k V := by
    apply Nat.lt_of_not_ge
    intro le
    have small := width_mono le
    rw [cutoff,len] at small
    exact Nat.not_le_of_lt big small
  refine ⟨len,?_⟩
  intro t ht
  have safe : shifted k V ≤ Nat.repeat (rule false) t (shifted k V) :=
    run_wait (H:=3*(2^k+3)) (w:=V-2) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      (Nat.lt_of_le_of_lt ht time)
  rw [accepts]
  exact ⟨Nat.lt_of_lt_of_le above safe,Nat.not_lt_of_ge safe⟩

theorem wait_4096 :
    width (shifted 769 4096) = 4865 ∧ ∀ t, t ≤ 4954 →
      2^256-1 < Nat.repeat (rule false) t (shifted 769 4096) ∧
      ¬D.Accepts (bits (shifted 769 4096)) (Nat.repeat (rule false) t (shifted 769 4096)) :=
  shifted_wait (k:=769) (V:=4096) (r:=4954) (by decide) (by decide) (by decide) (by decide)

theorem wait_131072 :
    width (shifted 17409 131072) = 148481 ∧ ∀ t, t ≤ 172926 →
      2^256-1 < Nat.repeat (rule false) t (shifted 17409 131072) ∧
      ¬D.Accepts (bits (shifted 17409 131072)) (Nat.repeat (rule false) t (shifted 17409 131072)) :=
  shifted_wait (k:=17409) (V:=131072) (r:=172926) (by decide) (by decide) (by decide) (by decide)

end SmallMachineRank.Low.Numeric
