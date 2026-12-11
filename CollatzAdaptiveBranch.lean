import CollatzAdaptiveProbe

/-!
# An infinite branch in the adaptive parameter search

The search can add a new highest set bit while the previous parameter
has not returned through the corresponding clock. Along one branch the
number of initial odd inputs keeps increasing. Each node is a different
finite parameter, so this does not exhibit a nonreturning integer orbit.
-/

namespace CollatzAdaptiveBranch

open CollatzDescent CollatzRunDescent CollatzTiltedFamily CollatzAdaptiveProbe

/-- Add bit `i` above the current bits if no return has occurred by `i+2`. -/
def Child (next k : Nat) : Prop :=
  ∃ i, k < 2 ^ i ∧ next = k + 2 ^ i ∧ Live i k

/-- The current parameter supports an all-odd run through its bit prefix. -/
def BranchState (k : Nat) : Prop :=
  ∃ t, k < 2 ^ t ∧ 2 ^ (t + 2) ∣ seed k + 1

private theorem split_twos (q : Nat) (pos : 0 < q) :
    ∃ h a, a % 2 = 1 ∧ q = 2 ^ h * a := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases odd : q % 2 = 1
    · exact ⟨0, q, odd, by simp⟩
    obtain ⟨h, a, ha, eq⟩ := ih (q / 2) (by omega) (by omega)
    refine ⟨h + 1, a, ha, ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]
    omega

theorem root : BranchState 0 := by
  exact ⟨0, by decide, by decide⟩

/-- Choose the end of the full odd run. Flipping the corresponding
parameter bit increases the run by at least one decision. -/
theorem extend (k : Nat) (state : BranchState k) :
    ∃ i, k < 2 ^ i ∧ Live i k ∧ 2 ^ (i + 1 + 2) ∣ seed (k + 2 ^ i) + 1 := by
  obtain ⟨t, small, q, factor⟩ := state
  have pos : 0 < q := by
    apply Nat.lt_of_not_ge
    intro zero
    rw [show q = 0 by omega, Nat.mul_zero] at factor
    omega
  obtain ⟨h, a, odd, eq⟩ := split_twos q pos
  let i := t + h
  have run : seed k + 1 = 2 ^ (i + 2) * a := by
    rw [factor, eq, ← Nat.mul_assoc, ← Nat.pow_add, show t + 2 + h = i + 2 by
      dsimp [i]; omega]
  have high : k < 2 ^ i :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_add_right t h))
  refine ⟨i, high, ?_, ?_⟩
  · rintro ⟨j, posj, le, low⟩
    have all : oddCount (seed k) (i + 2) = i + 2 := by
      rw [show seed k = 2 ^ (i + 2) * a - 1 by omega]
      exact oddCount_two_pow_mul_sub_one a (i + 2) (by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
    rw [hd, oddCount_add_steps] at all
    have rest := oddCount_le (iterate (seed k) j) d
    omega
  · obtain ⟨b, lift⟩ := seed_lift k i
    refine ⟨(a + (2 * b + 1)) / 2, ?_⟩
    rw [lift, show i + 1 + 2 = i + 2 + 1 by omega, Nat.pow_succ 2 (i + 2),
      Nat.mul_assoc, show 2 * ((a + (2 * b + 1)) / 2) = a + (2 * b + 1) by omega,
      Nat.mul_add (2 ^ (i + 2)) a, ← run]
    omega

theorem has_child (k : Nat) (state : BranchState k) :
    ∃ next, Child next k ∧ BranchState next := by
  obtain ⟨i, small, live, longer⟩ := extend k state
  exact ⟨k + 2 ^ i, ⟨i, small, rfl, live⟩,
    ⟨i + 1, by rw [Nat.pow_succ]; omega, longer⟩⟩

theorem child_grows (next k : Nat) (edge : Child next k) : k < next := by
  obtain ⟨i, _, eq, _⟩ := edge
  have pos := Nat.two_pow_pos i
  omega

/-- No well-founded recursion can descend through every such child. -/
theorem not_accessible : ¬ Acc Child 0 := by
  have impossible (k : Nat) (acc : Acc Child k) : ¬ BranchState k := by
    induction acc with
    | intro k _ ih =>
      intro state
      obtain ⟨next, edge, nextState⟩ := has_child k state
      exact ih next edge nextState
  exact fun acc => impossible 0 acc root

theorem not_well_founded : ¬ WellFounded Child :=
  fun wf => not_accessible (wf.apply 0)

/-- Each step changes the parameter. The branch is a sequence in the
search tree and makes no assertion of an infinite run at a fixed seed. -/
theorem infinite_branch :
    ∃ f : Nat → Nat, f 0 = 0 ∧
      ∀ n, Child (f (n + 1)) (f n) ∧ f n < f (n + 1) ∧ BranchState (f n) := by
  let S := { k : Nat // BranchState k }
  have next (k : S) : ∃ l : S, Child l.val k.val := by
    obtain ⟨l, edge, state⟩ := has_child k.val k.property
    exact ⟨⟨l, state⟩, edge⟩
  let f : Nat → S := Nat.rec ⟨0, root⟩ fun _ k => Classical.choose (next k)
  refine ⟨fun n => (f n).val, rfl, fun n => ?_⟩
  have edge : Child (f (n + 1)).val (f n).val := Classical.choose_spec (next (f n))
  exact ⟨edge, child_grows _ _ edge, (f n).property⟩


/-- Nodes of the unrestricted search, including the empty mask. -/
inductive Reached : Nat → Prop
  | start : Reached 0
  | descend {k m : Nat} : Reached k → Child m k → Reached m

private theorem lift_live (t k : Nat) : Live t (k + 2^t) ↔ Live t k := by
  have same (j : Nat) (hj : j ≤ t+2) :
      oddCount (seed (k + 2^t)) j = oddCount (seed k) j := by
    simpa only [Nat.mul_one] using counts_lift t k 1 j hj
  constructor
  · rintro alive ⟨j, pos, len, good⟩
    exact alive ⟨j, pos, len, by rw [same j len]; exact good⟩
  · rintro alive ⟨j, pos, len, good⟩
    rw [same j len] at good
    exact alive ⟨j, pos, len, good⟩

private theorem visit (t k : Nat) (small : k < 2^t) (alive : Live t k) :
    Reached k := by
  induction t generalizing k with
  | zero =>
    rw [show k = 0 by omega]
    exact Reached.start
  | succ t ih =>
    have earlier : Live t k := by
      rintro ⟨j, pos, len, count⟩
      exact alive ⟨j, pos, by omega, count⟩
    by_cases low : k < 2^t
    · exact ih k low earlier
    · obtain ⟨a, rfl⟩ : ∃ a, k = a+2^t := ⟨k-2^t, by omega⟩
      rw [Nat.pow_succ] at small
      have active := (lift_live t a).mp earlier
      exact Reached.descend (ih a (by omega) active) ⟨t, by omega, rfl, active⟩

/-- Knowing the top set bit makes the adaptive recursion exact.
Precisely the live t-bit residues are visited in [2^t, 2^(t+1)). -/
theorem reached_iff (t k : Nat) (small : k < 2^t) :
    Reached (k + 2^t) ↔ Live t k := by
  constructor
  · intro node
    have top (y : Nat) (reached : Reached y) (eq : y = k + 2^t) : Live t k := by
      cases reached with
      | start => have := Nat.two_pow_pos t; omega
      | @descend a y _ edge =>
        obtain ⟨i, low, value, live⟩ := edge
        have lo : i < t+1 := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [Nat.pow_succ]
          omega
        have hi : t < i+1 := by
          apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          rw [Nat.pow_succ]
          omega
        have same : i = t := by omega
        subst i
        rwa [show k = a by omega]
    exact top _ node rfl
  · intro live
    exact Reached.descend (visit t k small live) ⟨t, small, rfl, live⟩

/-- The earlier prefix has only t+2 observations. Any deadline miss among
the actual (t+1)-bit parameters must therefore be a visited node. -/
theorem miss_reached (t k : Nat) (small : k < 2^t)
    (miss : ¬CollatzTiltedDensity.Returns (k+2^t)) : Reached (k+2^t) := by
  have large : 2^(t+1) ≤ seed (k+2^t) := by
    have := Nat.lt_two_pow_self (n := t)
    have grow : (2:Nat)^(t+5) ≤ 3^(8*(k+2^t)+6) :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (show t+5 ≤ 8*(k+2^t)+6 by omega))
        (Nat.pow_le_pow_left (by decide) _)
    rw [show t+5 = t+1+4 by omega, Nat.pow_add, show (2:Nat)^4 = 16 by decide] at grow
    have := Nat.two_pow_pos (t+1)
    unfold seed
    omega
  have width := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt large Nat.lt_log2_self)
  apply (reached_iff t k small).mpr
  apply (lift_live t k).mp
  rintro ⟨j, pos, le, count⟩
  exact miss ⟨j, pos, by omega, count⟩

end CollatzAdaptiveBranch
