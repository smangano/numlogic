import SmallMachineRankDelay

/-!
# Bounded rewards below a seed

The cone at x includes x and all positive y ranked below x. A seed is
good when rewards are bounded on its cone. Every reward threshold attained
somewhere is attained at a good seed, by well-foundedness. Transitivity
makes the maximum on good cones weakly decreasing at each comparison.

The construction uses no assumption on how the relation is recognized.
-/

namespace SmallMachineRank.Cone
open SmallMachineRegular SmallMachineFiveArithmetic

def Good (R : Rel) (reward : Nat → Nat) (x : Nat) : Prop :=
  0 < x ∧ ∃ b, ∀ y, 0 < y → (y = x ∨ R x y) → reward y ≤ b

variable {R : Rel} {reward : Nat → Nat} {x y : Nat}

/-- Descend to a minimal seed still above the threshold. All its strict
descendants have reward at most the threshold. -/
theorem minimal_large (wf : WellFounded (Edge R)) {K : Nat} (hx : 0 < x)
    (large : K < reward x) :
    ∃ z, Good R reward z ∧ K < reward z ∧ ∀ w, 0 < w → R z w → reward w ≤ K := by
  induction x using wf.induction with
  | h x ih =>
    by_cases next : ∃ w, Edge R w x ∧ K < reward w
    · obtain ⟨w,edge,more⟩ := next
      exact ih w edge edge.2.1 more
    have small (w) (hw : 0 < w) (below : R x w) : reward w ≤ K :=
      Nat.le_of_not_gt (fun h => next ⟨w,⟨hx,hw,below⟩,h⟩)
    refine ⟨x,⟨hx,reward x,?_⟩,large,small⟩
    intro w hw rel
    rcases rel with rfl | below
    · exact Nat.le_refl _
    · exact Nat.le_trans (small w hw below) (Nat.le_of_lt large)

theorem good_unbounded (wf : WellFounded (Edge R))
    (unbounded : ∀ K, ∃ x, 0 < x ∧ K < reward x) :
    ∀ K, ∃ x, Good R reward x ∧ K < reward x := by
  intro K
  obtain ⟨x,hx,large⟩ := unbounded K
  obtain ⟨z,good,more,_⟩ := minimal_large wf hx large
  exact ⟨z,good,more⟩

private theorem nested (tr : Trans R) (hx : 0 < x) (hy : 0 < y) (rel : R x y)
    {z : Nat} (hz : 0 < z) (member : z = y ∨ R y z) : R x z := by
  rcases member with rfl | below
  · exact rel
  · exact tr x y z hx hy hz rel below

theorem downward (tr : Trans R) (good : Good R reward x) (hy : 0 < y) (rel : R x y) :
    Good R reward y := by
  obtain ⟨b,bound⟩ := good.2
  exact ⟨hy,b,fun z hz h => bound z hz (.inr (nested tr good.1 hy rel hz h))⟩

private def Maximum (R : Rel) (reward : Nat → Nat) (x m : Nat) : Prop :=
  (∃ y, 0 < y ∧ (y = x ∨ R x y) ∧ reward y = m) ∧
  ∀ y, 0 < y → (y = x ∨ R x y) → reward y ≤ m

private theorem maximum_exists (good : Good R reward x) :
    ∃ m, Maximum R reward x m := by
  obtain ⟨b,bound⟩ := good.2
  induction b with
  | zero =>
    have h := bound x good.1 (.inl rfl)
    exact ⟨0,⟨x,good.1,.inl rfl,by omega⟩,bound⟩
  | succ b ih =>
    by_cases hit : ∃ y, 0 < y ∧ (y = x ∨ R x y) ∧ reward y = b+1
    · exact ⟨b+1,hit,bound⟩
    apply ih
    intro y hy h
    have := bound y hy h
    have ne : reward y ≠ b+1 := fun e => hit ⟨y,hy,h,e⟩
    omega

/-- Only the values on good seeds are used. -/
noncomputable def envelope (R : Rel) (reward : Nat → Nat) (x : Nat) : Nat := by
  classical
  exact if h : Good R reward x then Classical.choose (maximum_exists h) else 0

private theorem spec (good : Good R reward x) :
    Maximum R reward x (envelope R reward x) := by
  unfold envelope
  rw [dif_pos good]
  exact Classical.choose_spec (maximum_exists good)

theorem envelope_attained (good : Good R reward x) :
    ∃ y, 0 < y ∧ (y = x ∨ R x y) ∧ reward y = envelope R reward x :=
  (spec good).1

theorem envelope_upper (good : Good R reward x) (hy : 0 < y) (rel : y = x ∨ R x y) :
    reward y ≤ envelope R reward x :=
  (spec good).2 y hy rel

theorem dominates (good : Good R reward x) : reward x ≤ envelope R reward x :=
  envelope_upper good good.1 (.inl rfl)

theorem envelope_mono (tr : Trans R) (good : Good R reward x) (hy : 0 < y) (rel : R x y) :
    envelope R reward y ≤ envelope R reward x := by
  obtain ⟨z,hz,member,eq⟩ := envelope_attained (downward tr good hy rel)
  rw [← eq]
  exact envelope_upper good hz (.inr (nested tr good.1 hy rel hz member))

variable {r B S : Nat}

/-- A delayed comparison must reach a good seed with no larger envelope
in the prescribed band. -/
theorem segment_above (tr : Trans R) (drop : DelayedAbove (rule false) R r B)
    (good : Good R reward x) (start : 0 < S)
    (big : S + r + width B < width (Nat.repeat (rule false) S x)) :
    ∃ k, k < r ∧ Good R reward (Nat.repeat (rule false) (S+k) x) ∧
      envelope R reward (Nat.repeat (rule false) (S+k) x) ≤ envelope R reward x := by
  obtain ⟨k,hk,rel⟩ := SmallMachineRank.segment_above collatz_unit tr drop start big
  have pos : 0 < Nat.repeat (rule false) (S+k) x := by
    rw [repeat_add]
    have := width_floor collatz_unit (Nat.repeat (rule false) S x) k
    exact width_pos.mp (by omega)
  exact ⟨k,hk,downward tr good pos rel,envelope_mono tr good pos rel⟩

theorem no_delayed_of_band (tr : Trans R) (good : Good R reward x) (start : 0 < S)
    (big : S + r + width B < width (Nat.repeat (rule false) S x))
    (band : ∀ k, k < r → ¬Good R reward (Nat.repeat (rule false) (S+k) x) ∨
      envelope R reward x < envelope R reward (Nat.repeat (rule false) (S+k) x)) :
    ¬DelayedAbove (rule false) R r B := by
  intro drop
  obtain ⟨k,hk,ok,le⟩ := segment_above tr drop good start big
  exact (band k hk).elim (fun bad => bad ok) (Nat.not_lt_of_ge le)

end SmallMachineRank.Cone
