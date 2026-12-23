import SmallMachine40338Bound


/-!
# Every 40338 orbit reaches a four-tick return

The 13814 argument on the two-phase system. Assume there is no return
and minimize the number of defects over all cuts attained anywhere on
the orbit. After such a cut, a V block would give a smaller value. Each
next event must therefore give a W block. Keeping the original cut fixed
and leaving the new blocks in place forces arbitrarily high barriers in
its unparsed orbit, contrary to the bound on a fixed copy.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachinePump (run_add)

/-- Any finite cut of the orbit qualifies, including one where another
block can be removed immediately. -/
private def reachableCut (x : Nat) (p : Pair) : Prop :=
  ∃ s w, run 40338 x s = assemble w p

private theorem next_W {x d : Nat} (never : ¬ EventuallyFour x)
    (least : ∀ r, reachableCut x r → d ≤ defect r) {p : Pair}
    (hp : reachableCut x p) (hd : defect p ≤ d) :
    ∃ t r, steps p t = lower .w r ∧ reachableCut x r ∧ defect r ≤ d := by
  obtain ⟨s,w,e⟩ := hp
  obtain ⟨t,_,event,_⟩ := first_event p
  have hit : run 40338 x (s+t) = assemble w (steps p t) := by
    rw [run_add, e, run_assemble]
  rcases event with ending|ext
  · apply False.elim
    apply never
    refine ⟨s+t,?_⟩
    rw [run_add, hit, run_assemble, ending_returns _ ending]
  · obtain ⟨a,r,eq⟩ := (extension_iff _).mp ext
    have hr : reachableCut x r := ⟨s+t,w ++ [a],by rw [hit, eq, append_block]⟩
    have cost := Nat.le_trans (defect_steps p t) hd
    rw [eq] at cost
    cases a with
    | v =>
      rw [defect_v] at cost
      have := least r hr
      omega
    | w =>
      rw [defect_w] at cost
      exact ⟨t,r,eq,hr,cost⟩

private theorem keep_W (r : Pair) (t : Nat) :
    steps (lower .w r) t = lower .w (steps r t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, ih, lower_step, steps]

/-- Each induction step uses a new cut to find the next W and then
restores the previous W for the entire remaining wait. -/
private theorem high_barrier {x d : Nat} (never : ¬ EventuallyFour x)
    (least : ∀ r, reachableCut x r → d ≤ defect r) {p : Pair}
    (hp : reachableCut x p) (hd : defect p ≤ d) (k : Nat) :
    ∃ t, 3*k ≤ height (steps p t) := by
  induction k generalizing p with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨s,r,eq,hr,cost⟩ := next_W never least hp hd
    obtain ⟨t,bound⟩ := ih hr cost
    refine ⟨s+t,?_⟩
    rw [steps_add, eq, keep_W]
    have := height_W (steps r t)
    omega

/-- All natural seeds, including zero. -/
theorem all_four (x : Nat) : EventuallyFour x := by
  apply Classical.byContradiction
  intro never
  obtain ⟨s,w,q,_,hit⟩ := reaches_depth never 0
  have existsCost : ∃ n, ∃ r, reachableCut x r ∧ defect r = n :=
    ⟨defect q,q,⟨s,w,hit⟩,rfl⟩
  obtain ⟨d,⟨p,hp,eq⟩,minimum⟩ := least_value existsCost
  have least (r : Pair) (hr : reachableCut x r) : d ≤ defect r :=
    minimum _ ⟨r,hr,rfl⟩
  obtain ⟨M,upper⟩ := height_bounded p
  obtain ⟨t,lower⟩ := high_barrier never least hp (Nat.le_of_eq eq) (M+1)
  have := upper t
  omega

/-- The entire tail of every orbit of 40338 repeats every four ticks. -/
theorem all_repeat (x : Nat) :
    ∃ start, ∀ t ≥ start, run 40338 x (t+4) = run 40338 x t := by
  obtain ⟨start,h⟩ := all_four x
  exact ⟨start,repeat_tail h⟩

/-- Consequently no orbit of 40338 escapes. -/
theorem no_escape (x : Nat) : ¬ Escapes 40338 x := by
  obtain ⟨start,rep⟩ := all_repeat x
  intro esc
  obtain ⟨t,ht⟩ := esc (run 40338 x start)
  have late (n : Nat) : run 40338 x (start + 4*n) = run 40338 x start := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show start + 4*(n+1) = start + 4*n + 4 by omega, rep _ (by omega), ih]
  have := ht (start + 4*t) (by omega)
  rw [late] at this
  omega

/-- The universal repetition predicate used in the three-state census. -/
theorem cycles : SmallMachineBound.Cycles 40338 := by
  refine ⟨flushes40,?_⟩
  intro x
  obtain ⟨t,h⟩ := all_four x
  exact ⟨t,t+4,by omega,h.symm⟩

end SmallMachine40338
