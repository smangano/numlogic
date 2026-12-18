import CollatzGapOccupancy
import CollatzShortConjugacy

/-!
# What is left of the minimum-seed problem?

Every odd input has an infinite gap trace on the actual machine.
Failure of the unrestricted minimum-seed bound gives a single
no-drop orbit. It either repeats above 1, or has too few moderate
prefix multipliers for the counting argument, at every allowed power.
-/

namespace CollatzMinimumSeed

open CollatzDescent CollatzTwoUnit CollatzShortConjugacy
open CollatzDyadicGuard (run Halts)
open CollatzTernaryHistory CollatzGapLanguage CollatzSeedBound CollatzGapOccupancy

/-- The minimum surviving start eventually exceeds each fixed cap.
Writing this without a minimum avoids assuming the set is nonempty. -/
def EscapesCap (f : Nat → Nat) : Prop :=
  ∀ X, ∃ t, ∀ x ≤ X, 1 < x → ¬ NoDrop f x t

private theorem compose (f : Nat → Nat) (x t u : Nat) :
    run f x (t+u) = run f (run f x t) u := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, ih]; rfl

private theorem finite_caps (f : Nat → Nat)
    (drops : ∀ x, 1 < x → ∃ t, run f x t < x) : EscapesCap f := by
  intro X
  induction X with
  | zero => exact ⟨0, fun x le big => False.elim (by omega)⟩
  | succ X ih =>
    obtain ⟨t, smaller⟩ := ih
    by_cases one : X = 0
    · exact ⟨0, fun x le big => False.elim (by omega)⟩
    obtain ⟨u, drop⟩ := drops (X+1) (by omega)
    refine ⟨t+u, fun x le big h => ?_⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.not_lt_of_ge (h u (by omega)) drop
    · exact smaller x (by omega) big (fun i hi => h i (by omega))

private theorem positive (g : Bool) (x t : Nat) (pos : 0 < x) :
    0 < run (machine g) x t := by
  induction t generalizing x with
  | zero => exact pos
  | succ t ih =>
    apply ih
    cases g <;> simp only [machine, Bool.false_eq_true, ↓reduceIte, neighbor, step] <;>
      split <;> first | omega | split <;> omega

theorem cap_iff_halts (g : Bool) : EscapesCap (machine g) ↔ Halts (machine g) := by
  constructor
  · intro caps x pos
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases one : x = 1
      · exact ⟨0, one⟩
      obtain ⟨t, cut⟩ := caps x
      have h := cut x (Nat.le_refl _) (by omega)
      unfold NoDrop at h
      obtain ⟨i, _, lt⟩ : ∃ i ≤ t, run (machine g) x i < x := by
        apply Classical.byContradiction
        intro none
        exact h (fun i hi => Nat.le_of_not_gt fun bad => none ⟨i,hi,bad⟩)
      obtain ⟨u, done⟩ := ih _ lt (positive g x i pos)
      exact ⟨i+u, (compose _ _ _ _).trans done⟩
  · intro all
    apply finite_caps
    intro x big
    obtain ⟨t, hit⟩ := all x (by omega)
    exact ⟨t, by omega⟩

private theorem extract (v : Nat) (pos : 0 < v) :
    ∃ z b : Nat, z%2 = 1 ∧ 2^b * z = v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases odd : v%2 = 1
    · exact ⟨v, 0, odd, by simp⟩
    obtain ⟨z,b,hz,eq⟩ := ih (v/2) (by omega) (by omega)
    exact ⟨z, b+1, hz, by rw [Nat.pow_succ', Nat.mul_assoc, eq]; omega⟩

private theorem next_gap (g : Bool) (x : Nat) (odd : x%2 = 1) :
    ∃ p : Nat × Nat, p.1%2 = 1 ∧ 0 < p.2 ∧
      2^p.2 * p.1 = 3*x + offset g p.2 := by
  by_cases row : x%4 = 3
  · refine ⟨⟨machine g x, 1⟩, ?_⟩
    cases g <;> simp [machine, neighbor, row, step, odd, offset] <;> omega
  · obtain ⟨z,b,hz,eq⟩ := extract ((3*x+1)/4) (by omega)
    refine ⟨⟨z,b+2⟩, hz, by simp, ?_⟩
    change 2^(b+2)*z = 3*x+offset g (b+2)
    rw [Nat.pow_add, Nat.mul_comm (2^b), Nat.mul_assoc, eq,
        show offset g (b+2) = 1 by simp [offset]]
    omega

/-- Existence ensures that the result about finite traces is applicable
to every positive odd integer, with no prescribed upper bound on a gap. -/
theorem trace_exists (g : Bool) (x : Nat) (odd : x%2 = 1) :
    ∃ y a : Nat → Nat, y 0 = x ∧ ∀ n, Trace g y a n := by
  let O := {z : Nat // z%2 = 1}
  let move := fun z : O => Classical.choose (next_gap g z.val z.property)
  have cert (z : O) : (move z).1 % 2 = 1 ∧ 0 < (move z).2 ∧
      2^(move z).2 * (move z).1 = 3*z.val + offset g (move z).2 :=
    Classical.choose_spec (next_gap g z.val z.property)
  let seq : Nat → O := Nat.rec (motive := fun _ => O) ⟨x,odd⟩
    (fun _ z => ⟨(move z).1, (cert z).1⟩)
  exact ⟨fun i => (seq i).val, fun i => (move (seq i)).2, rfl,
    fun _ => ⟨fun i _ => (seq i).property, fun i _ => (cert (seq i)).2.1,
      fun i _ => (cert (seq i)).2.2⟩⟩

/-- For large r there are fewer than r prefix indices with M_i^q ≤ K r^p.
The indices may be anywhere on the trajectory and need not be consecutive. -/
def Fast (a : Nat → Nat) : Prop :=
  ∀ p q K : Nat, 491*p < 512*q → ∃ R, ∀ ts : List Nat, ts.Nodup → R ≤ ts.length →
    ∃ i ∈ ts, (K * ts.length^p) * (2^(clocks a i))^q < (3^i)^q

private theorem times_fit (ts : List Nat) : ∃ n, ∀ i ∈ ts, i ≤ n := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons i ts ih =>
    obtain ⟨n, cap⟩ := ih
    refine ⟨i+n, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | mem
    · omega
    · have := cap j mem; omega

theorem remaining_cases (g : Bool) (bad : ¬ EscapesCap (machine g)) :
    ∃ y a : Nat → Nat, 1 < y 0 ∧ (∀ n, Trace g y a n) ∧
      (∀ t, y 0 ≤ run (machine g) (y 0) t) ∧
      ((∃ i j, i < j ∧ y i = y j) ∨ ((∀ n, Distinct y n) ∧ Fast a)) := by
  have stuck : ∃ x, 1 < x ∧ ∀ t, x ≤ run (machine g) x t := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply finite_caps
    intro x big
    exact Classical.byContradiction fun never =>
      no ⟨x, big, fun t => Nat.le_of_not_gt fun lt => never ⟨t,lt⟩⟩
  obtain ⟨x,big,st⟩ := stuck
  have odd : x%2 = 1 := by
    have first : x ≤ machine g x := st 1
    by_cases even : x%2 = 0
    · cases g <;> simp [machine, neighbor, show x%4 ≠ 3 by omega, step, even] at first <;> omega
    · omega
  obtain ⟨y,a,h0,tr⟩ := trace_exists g x odd
  subst x
  refine ⟨y,a,big,tr,st,?_⟩
  by_cases rep : ∃ i j, i < j ∧ y i = y j
  · exact .inl rep
  have diff (n : Nat) : Distinct y n := by
    intro i _ j _ eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · exact (rep ⟨i,j,lt,eq⟩).elim
    · exact same
    · exact (rep ⟨j,i,gt,eq.symm⟩).elim
  have high (n : Nat) : Stays y n := by
    intro i hi
    rw [← (tr n).realize i hi]
    exact st _
  refine .inr ⟨diff, ?_⟩
  intro p q K rate
  obtain ⟨R, cutoff⟩ := unrestricted_alphabet p q K (y 0) rate
  refine ⟨R, fun ts unique many => ?_⟩
  obtain ⟨n, inside⟩ := times_fit ts
  apply Classical.byContradiction
  intro none
  exact Nat.lt_irrefl _ (cutoff (tr n) (diff n) (high n) ts unique many
    (fun i hi => ⟨inside i hi, Nat.le_of_not_gt fun lt => none ⟨i,hi,lt⟩⟩))

end CollatzMinimumSeed
