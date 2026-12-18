import LatticeOrbit

/-!
# A maximizing active phase for a negative lattice cycle

For period p and a active ticks, the height of the largest magnitude x
at tick t is x^a * 2^(a*t) / 2^(p*b), where b counts earlier active ticks.
It is periodic. Following an all-even tick keeps the same height while
strictly decreasing x. Thus a maximum occurs just before an active tick.
All comparisons are exact integer comparisons.
-/

namespace Lattice2465

variable {n p a : Nat} {z : Fin n → Int}

theorem active_add (z : Fin n → Int) (s t : Nat) :
    activeCount z (s+t) = activeCount z s + activeCount (orbit z s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, activeCount, ih, activeCount, Nat.add_assoc]
    unfold activeAt
    rw [orbit_add]

theorem active_shift (closed : orbit z p = z) (s : Nat) :
    activeCount (orbit z s) p = activeCount z p := by
  have e := active_add z s p
  rw [Nat.add_comm s, active_add, closed, Nat.add_comm (activeCount z p)] at e
  exact (Nat.add_left_cancel e).symm

namespace LongHeight

private def num (z : Fin n → Int) (j : Fin n) (a t : Nat) :=
  (orbit z t j).natAbs ^ a * 2^(a*t)

private def den (z : Fin n → Int) (p t : Nat) : Nat :=
  2^(p*activeCount z t)

private def above (z : Fin n → Int) (j : Fin n) (p a s t : Nat) :=
  num z j a t * den z p s ≤ num z j a s * den z p t

private theorem chain {j : Fin n} {s t u : Nat}
    (st : above z j p a s t) (tu : above z j p a t u) : above z j p a s u := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < den z p t from Nat.pow_pos (by decide : 0 < 2))
  calc
    _ = (num z j a u * den z p t) * den z p s := by ac_rfl
    _ ≤ (num z j a t * den z p u) * den z p s := Nat.mul_le_mul_right _ tu
    _ = (num z j a t * den z p s) * den z p u := by ac_rfl
    _ ≤ (num z j a s * den z p t) * den z p u := Nat.mul_le_mul_right _ st
    _ = _ := by ac_rfl

private theorem maxInitial (z : Fin n → Int) (j : Fin n) (p a k : Nat) :
    ∃ s : Nat, ∀ t, t ≤ k → above z j p a s t := by
  induction k with
  | zero =>
    refine ⟨0, fun t ht => ?_⟩
    have : t = 0 := by omega
    subst t
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    rcases Nat.le_total (num z j a (k+1) * den z p s)
        (num z j a s * den z p (k+1)) with h | h
    · refine ⟨s, fun t ht => ?_⟩
      by_cases same : t = k + 1
      · subst t
        exact h
      exact hs t (by omega)
    · refine ⟨k+1, fun t ht => ?_⟩
      by_cases same : t = k + 1
      · subst t
        exact Nat.le_refl _
      exact chain h (hs t (by omega))

private theorem lapHeight (j : Fin n) (closed : orbit z p = z)
    (ha : activeCount z p = a) (t : Nat) : above z j p a t (t+p) := by
  unfold above num den
  rw [cycle_add closed, active_add, active_shift closed, ha, Nat.mul_add, Nat.mul_add,
    Nat.pow_add, Nat.pow_add, Nat.mul_comm a p]
  exact Nat.le_of_eq (by ac_rfl)

private theorem maxAll (j : Fin n) (h : Least z p) (ha : activeCount z p = a) :
    ∃ s, ∀ t, above z j p a s t := by
  obtain ⟨s, hs⟩ := maxInitial z j p a p
  refine ⟨s, fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t ≤ p
    · exact hs t ht
    have pos := h.1
    have step := chain (ih (t-p) (by omega)) (lapHeight j h.2.1 ha (t-p))
    rw [Nat.sub_add_cancel (by omega : p ≤ t)] at step
    exact step

private theorem half (j : Fin n) {s : Nat} (e : allEven (orbit z s) = true) :
    (orbit z s j).natAbs = (orbit z (s+1) j).natAbs * 2 := by
  have even := (of_decide_eq_true e) j
  rw [orbit, C, e, if_pos rfl]
  omega

/-- The height is constant on E, so the active end of the plateau is also a maximum. -/
private theorem afterE (j : Fin n) (p a : Nat) {s : Nat} (e : allEven (orbit z s) = true) :
    above z j p a (s+1) s := by
  have same : den z p (s+1) = den z p s := by simp [den, activeCount, activeAt, e]
  unfold above
  rw [same]
  apply Nat.mul_le_mul_right
  unfold num
  rw [half j e, Nat.mul_pow, Nat.mul_add a, Nat.mul_one, Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

private theorem maxActive (j : Fin n) (h : Least z p) (ha : activeCount z p = a)
    (neg : z j < 0) :
    ∃ s, allEven (orbit z s) = false ∧ ∀ t, above z j p a s t := by
  have stays (u : Nat) : orbit z u j < 0 := by
    induction u with
    | zero => exact neg
    | succ u ih => rw [orbit, C]; split <;> dsimp only <;> omega
  obtain ⟨s, hs⟩ := maxAll j h ha
  suffices ∀ k u, (orbit z u j).natAbs ≤ k → (∀ t, above z j p a u t) →
      ∃ r, allEven (orbit z r) = false ∧ ∀ t, above z j p a r t from
    this _ s (Nat.le_refl _) hs
  intro k
  induction k with
  | zero =>
    intro u hu _
    have := stays u
    omega
  | succ k ih =>
    intro u hu high
    cases e : allEven (orbit z u) with
    | false => exact ⟨u, e, high⟩
    | true =>
      refine ih (u+1) ?_ (fun t => chain (afterE j p a e) (high t))
      rw [half j e] at hu
      omega

private theorem prefixAt {s : Nat} {j : Fin n} (hs : ∀ t, above z j p a s t) (t : Nat) :
    (orbit (orbit z s) t j).natAbs ^ a * 2^(a*t) ≤
      (orbit z s j).natAbs ^ a * 2^(p*activeCount (orbit z s) t) := by
  have h := hs (s+t)
  unfold above num den at h
  rw [orbit_add, active_add, Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.pow_add] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := a*s))
    (Nat.pow_pos (by decide : 0 < 2) (n := p * activeCount z s)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

end LongHeight

/-- Any expanding lap containing a negative coordinate has a maximizing
phase starting on A. The same index j realizes the largest magnitude
at every phase, and the comparison holds for every prefix length. -/
theorem longHeight (h : Least z p) (ha : activeCount z p = a)
    (expands : (2 : Nat)^p < 3^a) (neg : ∃ i, z i < 0) :
    ∃ s : Nat, ∃ j : Fin n, let w := orbit z s
      activeCount w p = a ∧ allEven w = false ∧ (∀ i, w j ≤ w i ∧ w i ≤ 0) ∧
      (∀ t, (orbit w t j).natAbs ^ a * 2^(a*t) ≤
        (w j).natAbs ^ a * 2^(p*activeCount w t)) := by
  obtain ⟨k, hk⟩ := neg
  have hmem : z k ∈ List.ofFn z := List.mem_ofFn.mpr ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.min_mem (List.ne_nil_of_mem hmem))
  have least (t : Nat) (i : Fin n) : orbit z t j ≤ orbit z t i := by
    induction t with
    | zero =>
      rw [orbit, hj]
      exact List.min_le_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | succ t ih =>
      rw [orbit, C]
      split <;> dsimp only <;> omega
  have hjneg : z j < 0 := Int.lt_of_le_of_lt (least 0 k) hk
  obtain ⟨s, first, high⟩ := LongHeight.maxActive j h ha hjneg
  have shifted : activeCount (orbit z s) p = a := (active_shift h.2.1 s).trans ha
  refine ⟨s, j, shifted, first, fun i => ⟨least s i, ?_⟩, LongHeight.prefixAt high⟩
  have exp := Int.ofNat_lt.mpr expands
  rw [Int.natCast_pow, Int.natCast_pow] at exp
  have around := affine_lower (orbit z s) i p
  rw [shifted, (h.shift s).2.1] at around
  apply Int.le_of_not_gt
  intro hi
  exact Int.not_lt.mpr around (Int.mul_lt_mul_of_pos_right exp hi)

end Lattice2465
