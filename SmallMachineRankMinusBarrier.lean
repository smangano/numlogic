import SmallMachineRankMinusRise
import SmallMachineRankZeros

/-!
# Low-aligned synchronous rankings for positive 3x−1

A long zero run on the original input can overlap the other word.
Instead, wait for a new zero run at the top of an iterate, beyond
the entire input. Its spare columns absorb any bounded overshoot.
-/

namespace SmallMachineRank.Minus
open SmallMachineRegular SmallMachineU.EnvelopeLower

/-- After k extra ticks the positive offset can at most double per
tick while the high part moves down by k places. Keep both margins. -/
theorem overshoot {q r x w b k : Nat} (hk : k < r) (hb : 0 < b)
    (small : b * 2^(q+2*r) < 2^w) (wide : width x + (q+2*r) ≤ w) :
    ∃ j v c : Nat, 0 < c ∧ width x + q ≤ v ∧ c * 2^q < 2^v ∧
      mag (2^w+b) k = 3^j * 2^v+c := by
  refine ⟨odds b k,w-k,mag b k,mag_pos hb _,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=2^k)
    calc
      _ ≤ b * 2^k * 2^q * 2^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mag_bound b k))
      _ = b * 2^(k+q+k) := by
        rw [Nat.mul_assoc b,Nat.mul_assoc b,← Nat.pow_add,← Nat.pow_add]
      _ ≤ b * 2^(q+2*r) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ < 2^(w-k)*2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : k ≤ w)]; exact small
  · simpa only [Nat.one_mul,Nat.mul_one] using
      lift (H:=1) (W:=w) hb (by omega : k ≤ w)

/-- Transitivity supplies a real comparison at or just beyond the
excursion. Extending a zero loop then gives a lower positive seed
admitting another excursion. Only this last comparison is synthetic. -/
theorem rise_successor {R : Rel} {q r B : Nat} (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (tr : Trans R) (delay : DelayedAbove shadow R r B) {x : Nat}
    (h : Rise (q+2*(r+width B)) x) :
    ∃ z, Edge R z x ∧ Rise (q+2*(r+width B)) z := by
  obtain ⟨hx,t,w,b,ht,hb,eq,small,wide,late⟩ := h
  have big : t + r + width B < width (mag x t) := by
    rw [eq]
    have tiny : b < 2^w :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) small
    have size := width_plus (H:=1) (by decide) tiny
    rw [Nat.one_mul] at size
    omega
  obtain ⟨k,hk,lower⟩ := segment_above unit tr delay ht big
  rw [repeat_add] at lower
  change R x (mag (mag x t) k) at lower
  rw [eq] at lower
  obtain ⟨j,v,c,hc,gap,run,shape⟩ := overshoot (r:=r+width B) (k:=k) (by omega) hb small wide
  rw [shape] at lower
  obtain ⟨N,again⟩ := eventual_rise j c (q+2*(r+width B)) hc
  obtain ⟨W,large,accepted⟩ := pump_zeros D (Nat.pow_pos (by decide : 0 < 3)) run gap
    ((ok _ _ hx (Nat.add_pos_right _ hc)).mpr lower) N
  have next := again W large
  exact ⟨_,⟨hx,next.1,(ok _ _ hx next.1).mp accepted⟩,next⟩

/-- Even ignoring every state up to an arbitrary cutoff B, bounded
adaptive waits cannot work for a low-aligned well-founded order. -/
theorem no_regular_above {R : Rel} {r B : Nat} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : DelayedAbove shadow R r B) : False := by
  obtain ⟨q,D,ok⟩ := reg
  have impossible (x : Nat) : ¬Rise (q+2*(r+width B)) x := by
    induction x using wf.induction with
    | h x ih =>
      intro actual
      obtain ⟨z,below,again⟩ := rise_successor D ok tr delay actual
      exact ih z below again
  obtain ⟨N,start⟩ := eventual_rise 0 1 (q+2*(r+width B)) (by decide)
  exact impossible _ (start N (Nat.le_refl _))

end SmallMachineRank.Minus
