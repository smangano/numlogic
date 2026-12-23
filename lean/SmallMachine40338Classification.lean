import SmallMachine40338Termination

/-!
# The eventual least period on 40338 is one or four

Zero is fixed and 3 maps to zero. Every other seed reaches a cycle of
least period exactly four. Odd shifts change the residue modulo four.
A two-tick return would descend through its permanent blocks to an
exact ending, and the endings have least period four.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachinePump (run_add)

private theorem lower_cancel (a : Letter) (p r : Pair) (h : lower a p = lower a r) : p = r := by
  have first : p.1 - shift a = r.1 - shift a := congrArg Prod.fst h
  have last : digit a (p.1 - shift a) + 8*p.2 = digit a (r.1 - shift a) + 8*r.2 :=
    congrArg Prod.snd h
  rw [← first] at last
  have cancel : ∀ i j k : Phase, i-k = j-k → i = j := by decide
  exact Prod.ext (cancel _ _ _ first) (by omega)

private theorem lower_steps (a : Letter) (r : Pair) (t : Nat) :
    steps (lower a r) t = lower a (steps r t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, ih, lower_step, steps]

private def weight (p : Pair) : Nat := p.2 + (step p).2

private theorem weight_lower (a : Letter) (r : Pair) : weight r < weight (lower a r) := by
  unfold weight
  rw [lower_step]
  have h1 := digit_info a (r.1 - shift a)
  have h2 := digit_info a ((step r).1 - shift a)
  change r.2 + (step r).2 <
    (digit a (r.1 - shift a) + 8*r.2) + (digit a ((step r).1 - shift a) + 8*(step r).2)
  omega

private theorem no_two_aux (n : Nat) : ∀ p : Pair, weight p ≤ n → steps p 2 = p → False := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p le ret
    have later (t : Nat) : steps (steps p t) 2 = steps p t ∧ weight (steps p t) = weight p := by
      induction t with
      | zero => exact ⟨ret,rfl⟩
      | succ t it =>
        constructor
        · rw [← steps_add, show t+1+2 = 2+(t+1) by omega, steps_add, ret]
        · have e : steps (steps p t) 2 = step (step (steps p t)) := rfl
          rw [← it.2]
          unfold weight
          rw [steps, ← e, it.1]
          omega
    obtain ⟨t,_,event,_⟩ := first_event p
    obtain ⟨ret',w'⟩ := later t
    rcases event with ending|ext
    · have check : ∀ i : Phase, steps (i,0) 2 ≠ (i,0) ∧ steps (i,1) 2 ≠ (i,1) := by
        decide +kernel
      generalize steps p t = r at ending ret'
      obtain ⟨i,u⟩ := r
      change u = 0 ∨ u = 1 at ending
      rcases ending with rfl|rfl
      · exact (check i).1 ret'
      · exact (check i).2 ret'
    · obtain ⟨a,r,e⟩ := (extension_iff _).mp ext
      rw [e, lower_steps] at ret'
      have small := weight_lower a r
      rw [← e, w'] at small
      exact ih (weight r) (by omega) r (Nat.le_refl _) (lower_cancel _ _ _ ret')

/-- The two-phase system has no return after two ticks. -/
theorem no_two (p : Pair) : steps p 2 ≠ p := fun h => no_two_aux _ p (Nat.le_refl _) h

/-- Outside 0 and 3 the tail has least period exactly four. -/
theorem least_four {x : Nat} (h0 : x ≠ 0) (h3 : x ≠ 3) :
    ∃ start, ∀ t ≥ start, run 40338 x (t+4) = run 40338 x t ∧
      run 40338 x (t+1) ≠ run 40338 x t ∧ run 40338 x (t+2) ≠ run 40338 x t ∧
      run 40338 x (t+3) ≠ run 40338 x t := by
  obtain ⟨s,p,e⟩ := entry h0 h3
  obtain ⟨start,rep⟩ := all_repeat x
  refine ⟨max s start,?_⟩
  intro t ht
  refine ⟨rep t (by omega),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
  have value (j : Nat) : run 40338 x (s+k+j) = pack (steps (steps p k) j) := by
    rw [Nat.add_assoc, run_add, e, run_pack, steps_add]
  have odd : ∀ i : Phase, i+1 ≠ i ∧ i+1+1+1 ≠ i := by decide
  have v0 := value 0
  rw [Nat.add_zero] at v0
  rw [value 1, value 2, value 3, v0]
  refine ⟨?_,?_,?_⟩
  · intro h
    exact (odd _).1 (congrArg Prod.fst (pack_inj _ _ h))
  · intro h
    exact no_two _ (pack_inj _ _ h)
  · intro h
    exact (odd _).2 (congrArg Prod.fst (pack_inj _ _ h))

/-- The two exceptional seeds. -/
theorem zero_basin : run 40338 0 1 = 0 ∧ run 40338 3 1 = 0 := by decide +kernel

end SmallMachine40338
