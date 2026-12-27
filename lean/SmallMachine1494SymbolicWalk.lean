import SmallMachine1494SymbolicGaps

/-!
# Reading a chain of first arrivals one tick at a time

The walk carries the next power of two to reach and the unused ticks
before that deadline. At a crossing, double the threshold and reset
the counter. The first step from zero to one has already been taken.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

def Walk (D goal : Nat) : Nat → Nat → Nat → List Tag → Prop
  | _, h, _, [] => goal < h
  | x, h, f, t :: ts =>
    let y := g (state (choice t)) x
    low x = parity t ∧ h ≤ goal ∧ 0 < f ∧
      Walk D goal y (if h ≤ y then 2*h else h) (if h ≤ y then D else f-1) ts

variable {D k x y h f goal : Nat} {w v : List Tag}

/-- The first crossing cannot skip an entire bit width. -/
private theorem First.below_double (p : First (2^k) x w y) (small : x < 2^k) :
    y < 2^(k+1) := by
  induction w generalizing x with
  | nil => rw [First] at p; omega
  | cons a w ih =>
    rw [First] at p
    cases w with
    | cons t ts =>
      have rest := p.2.2
      rw [First] at rest
      exact ih p.2.2 rest.1
    | nil =>
      have last := p.2.2
      rw [First] at last
      have step := (admissible (state (choice a)) x).project k
      rw [Nat.div_eq_of_lt small, last.1] at step
      rw [Nat.pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rcases step with eq | eq <;> rw [eq] <;> decide +kernel

/-- Play one complete record gap, resetting the clock on its last tick. -/
private theorem First.prepend_walk (p : First h x w y) (small : x < h)
    (len : w.length ≤ f) (needed : h ≤ goal) (tail : Walk D goal y (2*h) D v) :
    Walk D goal x h f (w ++ v) := by
  induction w generalizing x f with
  | nil => rw [First] at p; omega
  | cons a w ih =>
    rw [List.length_cons] at len
    rw [First] at p
    rw [List.cons_append, Walk]
    refine ⟨p.2.1, needed, by omega, ?_⟩
    have rest := p.2.2
    cases w with
    | nil =>
      rw [First] at rest
      rw [rest.1, if_pos rest.2, if_pos rest.2]
      exact tail
    | cons t ts =>
      rw [First] at rest
      rw [if_neg (Nat.not_le.mpr rest.1), if_neg (Nat.not_le.mpr rest.1)]
      exact ih p.2.2 rest.1 (by omega)

private theorem Chain.prepend_walk (p : Chain D k w y) :
    y < 2^(k+1) ∧ ∃ u, w = 1 :: u ∧ ∀ goal v, 2^k ≤ goal →
      Walk D goal y (2^(k+1)) D v → Walk D goal 1 2 D (u ++ v) := by
  induction p with
  | base => exact ⟨by decide, [], rfl, fun _ _ _ tail => tail⟩
  | @next k x y w v _ first len ih =>
    obtain ⟨small, u, rfl, prev⟩ := ih
    refine ⟨first.below_double small, u ++ v, rfl, ?_⟩
    intro goal s bound rest
    rw [List.append_assoc]
    apply prev goal _ (Nat.le_trans (by rw [Nat.pow_succ]; omega) bound)
    rw [Nat.pow_succ'] at rest
    exact first.prepend_walk small len bound rest

theorem Chain.walk (p : Chain D k w y) : ∃ u, w = 1 :: u ∧ Walk D (2^k) 1 2 D u := by
  obtain ⟨_,u,eq,prev⟩ := p.prepend_walk
  refine ⟨u,eq,?_⟩
  have last : Walk D (2^k) y (2^(k+1)) D [] := by
    rw [Walk, Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega
  simpa only [List.append_nil] using prev _ [] (Nat.le_refl _) last

theorem Chain.length_le (p : Chain D k w y) : w.length ≤ 1 + k*D := by
  induction p with
  | base => simp
  | next _ _ _ ih => rw [List.length_append, Nat.succ_mul]; omega

end SmallMachine1494Symbolic
