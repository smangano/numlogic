import SmallMachine1494RegularNode

/-!
# The three-bit deficit band dies at level 21 of the 1494 record tree

For a node with every prefix deficit at most D the parent satisfies the
same bound. In particular, the first D+1 letters of every sufficiently
long ancestor have positive height. We test only this one prefix per
ancestor and use the gap rule in place of full reachability. Even this
overestimate is empty at level 21 for D = 3.
-/

namespace SmallMachine1494RecordBand

open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top
open SmallMachine1494Gap SmallMachine1494RecordTree SmallMachine1494RegularNode

/-- Count the final prefix as well. Its deficit is negative for a node. -/
def Band (d : Nat) (w : List State) : Prop :=
  ∀ i ≤ w.length, i ≤ height (w.take i) + d

theorem prefix_step {w v : List State} (e : up v = 0::w) (i : Nat) :
    height (w.take i) = height (v.take (i+1)) - 1 := by
  have eq := height_up (v.take (i+1))
  rw [← prefix_up,e,List.take_succ_cons] at eq
  have zero (s : List State) : height (0::s) = height s := by
    simp only [height,stack,scan_zero,show flush 1494 0 = 0 by rfl]
  rwa [zero] at eq

theorem Band.parent {d : Nat} {v w : List State} (h : Band d v)
    (e : up v = 0::w) : Band d w := by
  have len := length_up v
  rw [e,List.length_cons] at len
  intro i hi
  rw [prefix_step e]
  have := h (i+1) (by omega)
  omega

/-- For every child, all prefix tests after the first d+1 follow
from the parent. Only the test at d+1 can fail anew. -/
theorem band_iff {d : Nat} {v w : List State} (e : up v = 0::w) :
    Band d v ↔ Band d w ∧ (d+1 ≤ v.length → 0 < height (v.take (d+1))) := by
  constructor
  · intro h
    exact ⟨h.parent e, fun hi => by have := h (d+1) hi; omega⟩
  · rintro ⟨h,p⟩ i hi
    by_cases le : i ≤ d
    · omega
    by_cases eq : i = d+1
    · subst i; have := p hi; omega
    have len := length_up v
    rw [e,List.length_cons] at len
    have a := h (i-1) (by omega)
    rw [prefix_step e,Nat.sub_add_cancel (by omega : 1 ≤ i)] at a
    omega

private def candidates (d : Nat) : Nat → List (List State)
  | 0 => [[1]]
  | n+1 => (candidates d n).flatMap fun w =>
    (pre 0 none (0::w)).filter fun v =>
      decide (n+2 ≤ d) || decide (0 < height (v.take (d+1)))

private theorem complete {d n : Nat} {w : List State}
    (node : Node w) (len : w.length = n+1) (h : Band d w) :
    w ∈ candidates d n := by
  induction n generalizing w with
  | zero =>
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
    have eq := node.2.1
    have id : q = 1 :=
      (by decide +kernel : ∀ a : State, height [a] = 2 → a = 1) q eq
    simp [id,candidates]
  | succ n ih =>
    obtain ⟨u,e,a⟩ := parent node (by omega)
    have lu := length_up w
    rw [e,List.length_cons] at lu
    rw [candidates]
    apply List.mem_flatMap.mpr
    refine ⟨u,ih a (by omega) (h.parent e),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [← e]
      exact pre_complete _ _ w (valid node.1)
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      by_cases le : n+2 ≤ d
      · exact Or.inl le
      exact Or.inr (((band_iff e).mp h).2 (by omega))

set_option maxHeartbeats 10000000 in
private theorem cutoff : candidates 3 20 = [] := by decide +kernel

/-- No record node of length at least 21 stays within deficit three. -/
theorem no_three {w : List State} (node : Node w) (long : 21 ≤ w.length) :
    ¬ Band 3 w := by
  induction w using WellFounded.induction (measure (List.length (α := State))).wf with
  | h v ih =>
    intro h
    by_cases eq : v.length = 21
    · have mem := complete (n := 20) node eq h
      rw [cutoff] at mem
      contradiction
    obtain ⟨u,e,a⟩ := parent node (by omega)
    have lu := length_up v
    rw [e,List.length_cons] at lu
    exact ih u (show u.length < v.length by omega) a (by omega) (h.parent e)

/-- A sound reader that accepts even one length-21 or longer word
requires at least six states. -/
theorem six_states {q : Nat} {R : Reader q} (sound : R.Sound)
    {w : List State} (acc : R.Accepts w) (long : 21 ≤ w.length) : 6 ≤ q := by
  apply Nat.le_of_not_gt
  intro small
  apply no_three (sound _ acc) long
  intro i hi
  have a : R.Accepts (w.take i ++ w.drop i) := by rwa [List.take_append_drop]
  have h := deficit sound a
  rw [List.length_take,Nat.min_eq_left hi] at h
  omega

end SmallMachine1494RecordBand
