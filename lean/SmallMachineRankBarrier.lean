import SmallMachineRankOnes
import SmallMachineRankRise

/-!
# No synchronous transitive ranking for shortcut Collatz

Even if the next decrease can be chosen adaptively anywhere in the
next r ticks, the comparison cannot be well founded. A comparison may
ignore any seed reaching 1 in fewer than r ticks. The proof makes no
assumption about what happens to an actual infinite orbit.
-/
namespace SmallMachineRank
open SmallMachineRegular SmallMachineU SmallMachineU.EnvelopeLower
open SmallMachineFiveArithmetic

private theorem half_width {b w Q : Nat} (wide : 0 < w) (margin : 0 < Q)
    (h : b * 2^Q ≤ 2^w) : w ≤ width (2^w-b) + 1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wide)
  have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ Q from margin)
  have half := Nat.le_trans (Nat.mul_le_mul_left b two) h
  rw [Nat.pow_one,Nat.pow_succ] at half
  have lower := width_mono (show 2^v-1 ≤ 2^(v+1)-b by rw [Nat.pow_succ]; omega)
  rw [mersenne_width_input] at lower
  exact Nat.succ_le_succ lower

/-- A short overshoot after the excursion still leaves a pumpable
run below the high part. The high part plus one is a power of three. -/
private theorem overshoot {q r x w b k : Nat} (hk : k < r) (hb : 0 < b)
    (small : b * 2^(q+2*r+1) ≤ 2^w) (wide : width x + (q+2*r+1) ≤ w) :
    ∃ j v c : Nat, 0 < c ∧ width x + q ≤ v ∧ c * 2^q ≤ 2^v ∧
      Nat.repeat (rule false) k (2^w-b) = 3^j * 2^v-c := by
  have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ q+2*r+1 by omega)
  have bound := Nat.le_trans (Nat.mul_le_mul_left b htwo) small
  rw [Nat.pow_one] at bound
  refine ⟨odds b k,w-k,mag b k,mag_pos hb _,by omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos k)
    calc
      _ ≤ b * 2^k * 2^q * 2^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mag_bound b k))
      _ = b * 2^(k+q+k) := by rw [Nat.mul_assoc b,Nat.mul_assoc b,← Nat.pow_add,← Nat.pow_add]
      _ ≤ b * 2^(q+2*r+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 2^(w-k) * 2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : k ≤ w)]; exact small
  · simpa only [Nat.one_mul,Nat.mul_one] using
      lift_shadow (H:=1) (W:=w) (by decide) hb (by omega) (by omega : k ≤ w)

/-- A real comparison along the orbit, followed by a pump inside
the comparator. The new lower word need not be on that orbit. -/
theorem rise_successor {R : Rel} {q r B : Nat} (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (tr : Trans R) (delay : DelayedAbove (rule false) R r B) {x : Nat}
    (h : Rise (q+2*(r+width B)+1) x) :
    ∃ z, Edge R z x ∧ Rise (q+2*(r+width B)+1) z := by
  obtain ⟨hx,t,w,b,ht,hb,eq,small,wide,late⟩ := h
  have big : t + r + width B < width (Nat.repeat (rule false) t x) := by
    rw [eq]
    have := half_width (by omega) (by omega) small
    omega
  obtain ⟨k,hk,lower⟩ := segment_above collatz_unit tr delay ht big
  rw [repeat_add,eq] at lower
  obtain ⟨j,v,c,hc,gap,run,shape⟩ := overshoot (r:=r+width B) (k:=k) (by omega) hb small wide
  have pos : 0 < Nat.repeat (rule false) k (2^w-b) := by
    have := width_floor collatz_unit (2^w-b) k
    rw [eq] at big
    exact width_pos.mp (by omega)
  rw [shape] at lower pos
  obtain ⟨N,again⟩ := eventual_rise j c (q+2*(r+width B)+1) hc
  obtain ⟨W,large,accepted⟩ := pump_middle D hx hc (Nat.pow_pos (by decide : 0 < 3) (n:=j))
    run gap ((ok _ _ hx pos).mpr lower) N
  have next := again W large
  exact ⟨_,⟨hx,next.1,(ok _ _ hx next.1).mp accepted⟩,next⟩

/-- No fixed bound on the waiting time suffices, even with a
different choice of delay on every input. -/
theorem no_regular_above {R : Rel} {r B : Nat} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : DelayedAbove (rule false) R r B) : False := by
  obtain ⟨q,D,ok⟩ := reg
  have impossible (x : Nat) : ¬Rise (q+2*(r+width B)+1) x := by
    induction x using wf.induction with
    | h x ih =>
      intro actual
      obtain ⟨z,below,again⟩ := rise_successor D ok tr delay actual
      exact ih z below again
  obtain ⟨N,start⟩ := eventual_rise 0 1 (q+2*(r+width B)+1) (by decide)
  exact impossible _ (start N (Nat.le_refl _))

theorem no_regular_delayed {R : Rel} {r : Nat} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) (delay : Delayed (rule false) R r) : False :=
  no_regular_above reg tr wf (B:=1) delay

/-- In particular, the class of rankings in the earlier conditional
ordinal bound for shortcut Collatz is empty. -/
theorem no_collatz_ranking (R : Rel) : ¬Ranking (rule false) R :=
  fun h => no_regular_delayed h.1 h.2.1 h.2.2.2 (delayed_one h.2.2.1)

end SmallMachineRank
