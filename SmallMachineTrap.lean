import SmallMachineReserve

/-!
# A sharp obstruction to keeping the first-tick count at most two

At width 22 a particular 11-cycle has two odd first ticks per window.
Each legal way out forces the count up to three. An explicit path
then reaches zero without ever exceeding three. The two ones on this
cycle are separated, so this does not exclude a bound of two on paths
starting at the packed candidates in SmallMachineHome.
-/

namespace SmallMachineTrap

open SmallMachineSpacing SmallMachinePairCarry SmallMachineReturns SmallMachineReserve

def Q : Nat := 2^22
def F (x : Nat) := count x 0 11

/-- A legal path obeying the given cap at every pair boundary. -/
inductive Capped (cap : Nat) : Nat → Nat → Prop
  | stop {x : Nat} (lt : x<Q) (budget : F x≤cap) : Capped cap x x
  | step {x y a : Nat} (lt : x<Q) (budget : F x≤cap) (bit : a<2)
      (guard : a≠0 ∨ delta Q x=false)
      (tail : Capped cap (pair Q x a) y) : Capped cap x y

variable {x y a c : Nat}

theorem Capped.path (p : Capped c x y) : ∃ w, Path Q x y w := by
  induction p with
  | stop => exact ⟨_,.nil _⟩
  | step lt _ b g _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,(Path.edge lt b g).append t⟩

theorem Capped.increase (p : Capped c x y) {d : Nat} (le : c≤d) :
    Capped d x y := by
  induction p with
  | stop lt h => exact .stop lt (Nat.le_trans h le)
  | step lt h b g _ ih => exact .step lt (Nat.le_trans h le) b g ih

def cycle : List Nat := [
  864992, 216248, 1102638, 3972707, 1598560, 399640,
  1148486, 4007093, 1956744, 1537762, 1153322]

def stays (x a : Nat) : Bool :=
  decide ((a≠0 ∨ delta Q x=false) → F (pair Q x a)≤2 → pair Q x a ∈ cycle)

/-- Check the listed cyclic order as well as every legal alternative. -/
theorem audit :
    cycle.length=11 ∧ cycle.Nodup ∧
    (cycle.zip (cycle.tail ++ [864992])).all (fun r =>
      decide ((delta Q r.1=false ∧ pair Q r.1 0=r.2) ∨ pair Q r.1 1=r.2)) = true ∧
    cycle.all (fun z => decide (z<Q ∧ F z=2) && stays z 0 && stays z 1) = true := by
  decide +kernel

theorem invariant (h : x∈cycle) :
    x<Q ∧ F x=2 ∧ ∀ a, a<2 → (a≠0 ∨ delta Q x=false) →
      F (pair Q x a)≤2 → pair Q x a∈cycle := by
  have t := List.all_eq_true.mp audit.2.2.2 x h
  simp only [Bool.and_eq_true,stays,decide_eq_true_eq] at t
  refine ⟨t.1.1.1,t.1.1.2,fun a b => ?_⟩
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact t.1.2
  · exact t.2

theorem closed (p : Capped 2 x y) (h : x∈cycle) : y∈cycle := by
  induction p with
  | stop => exact h
  | step _ _ b g t ih =>
    apply ih
    apply (invariant h).2.2 _ b g
    cases t <;> assumption

theorem no_home (h : x∈cycle) : ¬ Capped 2 x 0 :=
  fun p => (by decide : 0∉cycle) (closed p h)

/-- An independent certificate of an escape when the cap is raised. -/
def test (c : Nat) : List Nat → Nat → Bool
  | [], z => decide (z=0 ∧ z<Q ∧ F z≤c)
  | b::tail, z => decide (z<Q ∧ F z≤c ∧ b<2 ∧ (b≠0 ∨ delta Q z=false)) &&
      test c tail (pair Q z b)

theorem sound {w : List Nat} (ok : test c w x=true) : Capped c x 0 := by
  induction w generalizing x with
  | nil =>
    simp only [test,decide_eq_true_eq] at ok
    obtain ⟨rfl,b,h⟩ := ok
    exact .stop b h
  | cons a w ih =>
    simp only [test, Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,h,b,g⟩,rest⟩ := ok
    exact .step lt h b g (ih rest)

theorem escape : Capped 3 864992 0 :=
  sound (w:=[0,1,0,1,0,1,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,0,1,1,0,1]) (by decide +kernel)

theorem sharp (c : Nat) : Capped c 864992 0 ↔ 3≤c := by
  constructor
  · intro p
    apply Nat.le_of_not_lt
    intro h
    exact no_home (by decide : 864992∈cycle) (p.increase (by omega))
  · exact escape.increase

end SmallMachineTrap
