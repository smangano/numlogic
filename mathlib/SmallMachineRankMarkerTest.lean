import SmallMachineRankCrossing

/-!
# Executable tests for the crossing order

Each orbit scan stops on success or as soon as its required bound
fails. A decreasing counter limits the scan even on an unknown cycle.
The proofs relate the programs to the unbounded mathematical predicates.
They do not analyze the runtime system's stack or heap usage.
-/

namespace SmallMachineRank.Entropy

open SmallMachineRegular SmallMachineFiveArithmetic

private theorem after_first (z t : ℕ) :
    Nat.repeat (rule false) (t+1) z = Nat.repeat (rule false) t (rule false z) := by
  rw [Nat.add_comm, repeat_add]
  rfl

/-- Inspect the current value before deciding whether to continue.
The counter is the remaining number of permitted transitions. -/
private def visit (goal keep : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, z => goal z
  | n+1, z =>
    if goal z then true
    else if keep z then visit goal keep n (rule false z)
    else false

private theorem visit_correct (goal keep : ℕ → Bool) (n z : ℕ) :
    visit goal keep n z = true ↔
      ∃ t ≤ n, goal (Nat.repeat (rule false) t z) = true ∧
        ∀ i < t, keep (Nat.repeat (rule false) i z) = true := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro h
      exact ⟨0, Nat.zero_le _, h, fun i hi => by omega⟩
    · rintro ⟨t,le,h,_⟩
      rw [show t = 0 by omega] at h
      exact h
  | succ n ih =>
    have step : visit goal keep (n+1) z = true ↔
        goal z = true ∨ (keep z = true ∧ visit goal keep n (rule false z) = true) := by
      rw [visit]
      cases goal z <;> cases keep z <;> simp
    rw [step, ih]
    constructor
    · rintro (here | ⟨ok,t,lt,hit,prior⟩)
      · exact ⟨0, Nat.zero_le _, here, fun i hi => by omega⟩
      refine ⟨t+1, Nat.succ_le_succ lt, by rwa [after_first], ?_⟩
      intro i hi
      cases i with
      | zero => exact ok
      | succ i =>
        rw [after_first]
        exact prior i (by omega)
    · rintro ⟨t,le,hit,prior⟩
      cases t with
      | zero => exact Or.inl hit
      | succ t =>
        rw [after_first] at hit
        refine Or.inr ⟨prior 0 (by omega),t,by omega,hit,?_⟩
        intro i hi
        rw [← after_first]
        exact prior (i+1) (by omega)

/-- Check candidates in decreasing order without materializing a list. -/
private def anyBelow (test : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => if test n then true else anyBelow test n

private theorem anyBelow_correct (test : ℕ → Bool) (n : ℕ) :
    anyBelow test n = true ↔ ∃ i < n, test i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    have eq : anyBelow test (n+1) = true ↔ test n = true ∨ anyBelow test n = true := by
      rw [anyBelow]
      cases test n <;> simp
    rw [eq, ih]
    constructor
    · rintro (h | ⟨i,lt,h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      exact ⟨i, by omega, h⟩
    · rintro ⟨i,lt,h⟩
      by_cases e : i = n
      · exact Or.inl (e ▸ h)
      exact Or.inr ⟨i, by omega, h⟩

/-- A cycle must return to x after at least one tick and before
exceeding x. The initial value x itself satisfies the bound. -/
def cycleMaxTest (x : ℕ) : Bool :=
  decide (0 < x) && visit (fun y => y == x) (fun y => decide (y ≤ x))
    (2^width x - 1) (rule false x)

theorem cycleMaxTest_correct (x : ℕ) : cycleMaxTest x = true ↔ CycleMax x := by
  rw [cycleMaxTest, Bool.and_eq_true, decide_eq_true_eq, visit_correct, CycleMax.bounded]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨pos,t,le,hit,prior⟩
    have power := Nat.two_pow_pos (width x)
    refine ⟨pos,t+1,by omega,by omega,by rwa [after_first],?_⟩
    intro i hi
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => rw [after_first]; exact prior i (by omega)
  · rintro ⟨pos,t,le,gt,hit,prior⟩
    cases t with
    | zero => omega
    | succ t =>
      rw [after_first] at hit
      refine ⟨pos,t,by omega,hit,?_⟩
      intro i hi
      rw [← after_first]
      exact prior (i+1) (by omega)

/-- At width m, scan short seeds only. An earlier visit to any value
of width m or greater disqualifies that candidate. -/
def crossingTest (k x : ℕ) : Bool :=
  let m := width x
  anyBelow (fun z => decide (0 < z ∧ width z ≤ m/k) &&
    visit (fun y => y == x) (fun y => decide (width y < m)) (2^m) z) (2^(m/k))

theorem crossingTest_correct (k x : ℕ) : crossingTest k x = true ↔ Crossing k x := by
  rw [crossingTest, anyBelow_correct, crossing_bounded]
  simp only [Bool.and_eq_true, decide_eq_true_eq, visit_correct, beq_iff_eq]
  constructor
  · rintro ⟨z,small,⟨pos,short⟩,t,le,hit,prior⟩
    exact ⟨z,small,t,le,pos,short,hit,prior⟩
  · rintro ⟨z,small,t,le,pos,short,hit,prior⟩
    exact ⟨z,small,⟨pos,short⟩,t,le,hit,prior⟩

def markerTest (k x : ℕ) : Bool := cycleMaxTest x || crossingTest k x

theorem markerTest_correct (k x : ℕ) : markerTest k x = true ↔ marked k x := by
  rw [markerTest, Bool.or_eq_true, cycleMaxTest_correct, crossingTest_correct, marked]


/-- Return the unused part of the tick budget at the first mark.
Returning the unused count avoids a growing list of past values. -/
private def unused (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, z =>
    if markerTest k z then n+1
    else unused k n (rule false z)

private theorem unused_le (k n z : ℕ) : unused k n z ≤ n := by
  induction n generalizing z with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unused]
    split
    · exact Nat.le_refl _
    exact (ih _).trans (Nat.le_succ _)

private theorem unused_correct {k : ℕ} (hk : 2 ≤ k) (n z : ℕ) (hz : 0 < z)
    (enough : distance (marked k) z ≤ n) :
    n - unused k n z = distance (marked k) z := by
  induction n generalizing z with
  | zero => exact (Nat.eq_zero_of_le_zero enough).symm
  | succ n ih =>
    have hit := crossing_hits hk
    rw [unused]
    split
    · rename_i yes
      rw [Nat.sub_self]
      exact ((distance_zero hit hz).mpr ((markerTest_correct k z).mp yes)).symm
    · rename_i no
      have away : ¬marked k z := fun h => no ((markerTest_correct k z).mpr h)
      have eq := distance_next hit hz away
      have hp : 0 < rule false z := by
        rcases Nat.mod_two_eq_zero_or_one z with h | h
        · rw [rule, if_pos h]; omega
        rw [show z = 2*(z/2)+1 by omega, shortcut]
        omega
      have next := ih (rule false z) hp (by omega)
      have le := unused_le k n (rule false z)
      omega

/-- Compute the inclusive distance by searching at most 2^(kn) steps
for an n-bit positive input. -/
def testedDistance (k z : ℕ) : ℕ :=
  let limit := 2^(k * width z)
  limit - unused k limit z

theorem testedDistance_correct {k z : ℕ} (hk : 2 ≤ k) (hz : 0 < z) :
    testedDistance k z = distance (marked k) z :=
  unused_correct hk _ z hz (crossing_distance hk hz).1

/-- Return true if the second argument ranks strictly below the first. -/
def orderTest (k x y : ℕ) : Bool := decide (testedDistance k y < testedDistance k x)

theorem orderTest_correct {k x y : ℕ} (hk : 2 ≤ k) (hx : 0 < x) (hy : 0 < y) :
    orderTest k x y = true ↔ distanceOrder (marked k) x y := by
  rw [orderTest, decide_eq_true_eq, testedDistance_correct hk hy,
      testedDistance_correct hk hx, distanceOrder]

/-- With k = 2, the orbit 3 → 5 → 8 arrives at its first mark at 8. -/
theorem example_358 :
    testedDistance 2 3 = 2 ∧ testedDistance 2 5 = 1 ∧ testedDistance 2 8 = 0 ∧
      orderTest 2 3 5 = true ∧ orderTest 2 5 8 = true := by
  decide +kernel

end SmallMachineRank.Entropy
