import SmallMachineRankDelay
import SmallMachineRankLift

/-!
# From a stretch of odd counts to an initial wait on one orbit

In the time interval from Q to 2Q the shadow visits every odd count
between Q and Q+⌊Q/8⌋. A stretch of r consecutive counts at which the
comparator rejects gives at least r consecutive ticks of rejection.
Move the seed to the last earlier drop, if any. Transitivity then
rules out every drop below that seed for at least r ticks.
-/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineFiveArithmetic

private theorem small_power {Q : Nat} (big : 64 ≤ Q) : Q ≤ 2^(Q/8) := by
  have grow (n : Nat) (hn : 8 ≤ n) : 8*n + 8 ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 7
      · subst n; decide
      have := ih (by omega)
      rw [Nat.pow_succ]
      omega
  have := grow (Q/8) (by omega)
  omega

/-- Positivity forces 2^(2Q) ≤ c·3^s at time 2Q. Raise to the fifth
power to use the integer inequality 3^5 ≤ 2^8. -/
theorem many_odds {c Q : Nat} (hc : 0 < c) (small : c ≤ Q) (big : 64 ≤ Q) :
    Q + Q/8 ≤ odds c (2*Q) := by
  let s := odds c (2*Q)
  have lo : 2^(2*Q) ≤ 2^(Q/8)*3^s := by
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (mag_pos hc (2*Q)))
      (Nat.le_trans (shadow_bound c _) (Nat.mul_le_mul_right _
        (Nat.le_trans small (small_power big))))
  have hi : 2^(2*Q*5) ≤ 2^(Q/8*5+8*s) := by
    rw [Nat.pow_mul,Nat.pow_add,Nat.pow_mul 2 (Q/8),Nat.pow_mul 2 8]
    have := Nat.pow_le_pow_left lo 5
    rw [Nat.mul_pow,← Nat.pow_mul 3,Nat.mul_comm s,Nat.pow_mul 3] at this
    exact Nat.le_trans this
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) s))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi
  change _ ≤ s
  omega

private theorem hit (c t a : Nat) (le : a ≤ odds c t) :
    ∃ k, k ≤ t ∧ odds c k = a := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,Nat.le_antisymm (Nat.zero_le _) le⟩
  | succ t ih =>
    by_cases h : a ≤ odds c t
    · obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k,by omega,e⟩
    refine ⟨_,Nat.le_refl _,?_⟩
    rw [odds] at le ⊢
    omega

private theorem lipschitz (c : Nat) {t u : Nat} (tu : t ≤ u) :
    odds c t ≤ odds c u ∧ odds c u + t ≤ odds c t + u := by
  induction u with
  | zero => have : t = 0 := by omega
            subst t
            omega
  | succ u ih =>
    by_cases h : t ≤ u
    · have := ih h
      rw [odds]
      omega
    have : t = u+1 := by omega
    rw [this]
    omega

/-- Select the last comparison before a protected interval or stay at
time zero if there has been no earlier drop. -/
theorem last_before (P : Nat → Prop) (n : Nat) :
    ∃ i, i ≤ n ∧ (i = 0 ∨ P i) ∧ ∀ j, i < j → j ≤ n → ¬P j := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,Or.inl rfl,fun j _ _ => by omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,Or.inr h,fun j _ _ => by omega⟩
    obtain ⟨i,hi,p,tail⟩ := ih
    refine ⟨i,by omega,p,?_⟩
    intro j hj cap
    by_cases le : j ≤ n
    · exact tail j hj le
    rwa [show j = n+1 by omega]


/-- Shift to a seed on the original positive orbit. The cutoff and
width bounds hold uniformly, including the last tick. -/
theorem shift {R : Rel} (tr : Trans R) {x c Q r a B : Nat}
    (hc : 0 < c) (small : c ≤ Q) (qbig : 64 ≤ Q) (base : width B ≤ Q)
    (wx : 4*Q ≤ width x ∧ width x ≤ 6*Q)
    (start : Q ≤ a) (stop : a+r ≤ Q+Q/8)
    (reject : ∀ t : Nat, Q ≤ t → t ≤ 2*Q → a ≤ odds c t → odds c t < a+r →
      ¬R x (Nat.repeat (rule false) t x)) :
    ∃ z, 2*Q ≤ width z ∧ width z ≤ 8*Q ∧
      (∀ i, i ≤ r → B < Nat.repeat (rule false) i z) ∧
      (∀ d, 0 < d → d ≤ r → ¬R z (Nat.repeat (rule false) d z)) := by
  have many := many_odds hc small qbig
  obtain ⟨k,hk,at_k⟩ := hit c (2*Q) a (by omega)
  have lower : Q ≤ k := by have := odds_le c k; omega
  have room : k+r ≤ 2*Q := by have := lipschitz c hk; omega
  let f := fun t => Nat.repeat (rule false) t x
  obtain ⟨i,early,drop,last⟩ := last_before (fun j => R x (f j)) (k-1)
  have safe (j : Nat) (hj : j ≤ 2*Q) : B < f j := by
    apply Nat.lt_of_not_ge
    intro le
    have := width_mono le
    have : width x ≤ width (f j)+j := width_floor collatz_unit x j
    omega
  have lo : width x ≤ width (f i)+i := width_floor collatz_unit x i
  have hi : width (f i) ≤ width x+i := width_ceiling collatz_unit x i
  refine ⟨f i,by omega,by omega,?_,?_⟩
  · intro j hj
    unfold f
    rw [← repeat_add]
    exact safe _ (by omega)
  intro d hd cap ranked
  unfold f at ranked
  rw [← repeat_add] at ranked
  change R (f i) (f (i+d)) at ranked
  have below : R x (f (i+d)) := by
    rcases drop with zero | less
    · subst i
      exact ranked
    exact tr x (f i) (f (i+d)) (width_pos.mp (by omega))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (safe i (by omega)))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (safe (i+d) (by omega))) less ranked
  by_cases h : i+d < k
  · exact last (i+d) (by omega) (by omega) below
  have := lipschitz c (by omega : k ≤ i+d)
  exact reject (i+d) (by omega) (by omega) (by omega) (by omega) below

end SmallMachineRank.Low
