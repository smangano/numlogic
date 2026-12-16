import SmallMachineRankFlank
import SmallMachineRankShift
import SmallMachineRankExceptions
import SmallMachineRankScales
import SmallMachineRankSpacing
import SmallMachineRankStretch

/-!
# A power of the bit length for low-aligned ranking comparisons

For any q-state comparator and any cutoff, there are arbitrarily large
positive seeds z for which no strict decrease relative to z occurs for
r ticks, with r^(q*(2^q-1)+2) ≥ width z. The whole segment stays above
the cutoff, including its last term. The theorem supplies a sequence of
widths and does not assert such a failure at every sufficiently large width.
-/

namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic

/-- Combine both estimates for odd counts in the same units. -/
private theorem enough_room {q k C Q r : ℕ} {A E : Finset ℕ}
    (saving : 4096*r*(2^q-1)^k ≤ 2^(q*k))
    (cost : 64*r*(4*C*2^C)*2^(q*k) ≤ Q)
    (few : A.card ≤ 4*C*2^C*2^(q*k))
    (bins : E.card*2^(q*k) ≤ (2^q-1)^k*(64*Q)) :
    32*r*(A ∪ E).card ≤ Q := by
  have a : 64*r*A.card ≤ Q := by
    apply le_trans (Nat.mul_le_mul_left _ few)
    rwa [← Nat.mul_assoc]
  have e : 64*r*E.card ≤ Q := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (q*k))
    calc
      _ = 64*r*(E.card*2^(q*k)) := Nat.mul_assoc _ _ _
      _ ≤ 64*r*((2^q-1)^k*(64*Q)) := Nat.mul_le_mul_left _ bins
      _ = Q*(4096*r*(2^q-1)^k) := by ring
      _ ≤ Q*2^(q*k) := Nat.mul_le_mul_left Q saving
  apply le_trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
  rw [Nat.mul_assoc 64] at a e
  rw [Nat.mul_add,Nat.mul_assoc 32,Nat.mul_assoc 32]
  omega

/-- The exponent depends only on the given comparator's state count. -/
def degree (q : ℕ) : ℕ := q*(2^q-1)+2

theorem power_wait {q : ℕ} {R : Rel} (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (tr : Trans R) (wf : WellFounded (Edge R)) (B N : ℕ) :
    ∃ z r : ℕ, N ≤ width z ∧ 0 < r ∧ width z ≤ r^degree q ∧
      (∀ i, i ≤ r → B < Nat.repeat (rule false) i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬ R z (Nat.repeat (rule false) d z)) := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt
  obtain ⟨C,pick⟩ := flanks D ok wf
  obtain ⟨M,scale⟩ := scales q (4*C*2^C) hq
  obtain ⟨Q,hQ,pos,sp⟩ := spacing (64+width B+N+M+2*C)
  obtain ⟨k,r,hr,rate,bQ,saving,cost⟩ := scale Q (by omega)
  obtain ⟨H,V,c,hH,capH,lo,hi,hc,cap,safe⟩ := pick (5*Q) (by omega)
  have big : 2*C ≤ Q := by omega
  have room : 32*r ≤ Q := by
    have factor : 0 < 4*C*2^C := by
      have : 0 < C := by omega
      positivity
    have h := Nat.le_mul_of_pos_right (64*r) factor
    have := Nat.le_mul_of_pos_right (64*r*(4*C*2^C)) (Nat.two_pow_pos (q*k))
    omega
  let x := H*2^V-c
  obtain ⟨wx,up,capV⟩ := seed_width hH capH hc cap big lo hi
  obtain ⟨A,E,few,bins,forced⟩ := exceptions (x:=x) sp hq bQ hH hc cap big lo rfl up
  obtain ⟨a,start,stop,clean⟩ := stretch hr pos (A ∪ E) (enough_room saving cost few bins) room
  have reject (t : ℕ) (_ : Q ≤ t) (ht : t ≤ 2*Q) (hs : a ≤ odds c t)
      (he : odds c t < a+r) : ¬ R x (Nat.repeat (rule false) t x) := by
    have w : 4*Q ≤ width x := wx
    have h := width_floor collatz_unit x t
    exact safe _ (width_pos.mp (by omega)) (forced t ht (by omega) (clean _ hs he))
  obtain ⟨z,zlo,zhi,above,failed⟩ := shift (x:=x) (B:=B) tr hc (by omega) (by omega)
    (by omega) ⟨wx,le_trans up capV⟩ start stop reject
  exact ⟨z,r,by omega,hr,le_trans zhi rate,above,failed⟩

/-- A single power works for each fixed low-aligned order, uniformly
in the cutoff and in the requested lower bound on the seed. -/
theorem regular_power_wait {R : Rel} (reg : Regular R) (tr : Trans R)
    (wf : WellFounded (Edge R)) :
    ∃ e : ℕ, 0 < e ∧ ∀ B N : ℕ, ∃ z r : ℕ, N < z ∧ 0 < r ∧ width z ≤ r^e ∧
      (∀ i, i ≤ r → B < Nat.repeat (rule false) i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat (rule false) d z)) := by
  obtain ⟨q,D,ok⟩ := reg
  refine ⟨degree q,by unfold degree; omega,?_⟩
  intro B N
  obtain ⟨z,r,large,h⟩ := power_wait D ok tr wf B (width N + 1)
  exact ⟨z,r,Nat.lt_of_not_ge (fun le => by have := width_mono le; omega),h⟩

end SmallMachineRank.Low
