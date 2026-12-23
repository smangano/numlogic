import SmallMachine13814Bound
import SmallMachine13814Periodicity

/-!
# Every 13814 orbit reaches a six-tick return

Claude's Theorem B. Assume there is no return and minimize the number
of defects over all cuts attained anywhere on the orbit. After such a
cut, a V block would give a smaller value. Each next event must therefore
give a W block. Keeping the original cut fixed and leaving the new blocks
in place forces arbitrarily high barriers in its unparsed orbit, contrary
to Theorem A. No uniform bound over different cuts is needed.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow
open SmallMachinePump (run_add)

/-- Any finite cut of the orbit qualifies, including one where another
block can be removed immediately. -/
private def reachableCut (x : Nat) (p : Pair) : Prop :=
  ∃ s w, run 13814 x s = assemble w p

private theorem next_W {x d : Nat} (never : ¬ EventuallySix x)
    (least : ∀ r, reachableCut x r → d ≤ defect r) {p : Pair}
    (hp : reachableCut x p) (hd : defect p ≤ d) :
    ∃ t r, steps p t = lower .w r ∧ reachableCut x r ∧ defect r ≤ d := by
  obtain ⟨s,w,e⟩ := hp
  obtain ⟨t,_,event,_⟩ := first_event p
  have hit : run 13814 x (s+t) = assemble w (steps p t) := by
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
private theorem high_barrier {x d : Nat} (never : ¬ EventuallySix x)
    (least : ∀ r, reachableCut x r → d ≤ defect r) {p : Pair}
    (hp : reachableCut x p) (hd : defect p ≤ d) (k : Nat) :
    ∃ t, 5*k ≤ height (steps p t) := by
  induction k generalizing p with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨s,r,eq,hr,cost⟩ := next_W never least hp hd
    obtain ⟨t,bound⟩ := ih hr cost
    refine ⟨s+t,?_⟩
    rw [steps_add, eq, keep_W]
    have := height_W (steps r t)
    omega

/-- All natural seeds, including zero and the entire two-cycle basin. -/
theorem all_six (x : Nat) : EventuallySix x := by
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

/-- The entire tail repeats every six ticks. The least period may be two. -/
theorem all_repeat (x : Nat) :
    ∃ start, ∀ t ≥ start, run 13814 x (t+6) = run 13814 x t := by
  obtain ⟨start,h⟩ := all_six x
  exact ⟨start,repeat_tail h⟩

theorem all_periodic (x : Nat) : EventuallyPeriodic x :=
  six_implies_periodic (all_six x)

theorem all_finite (x : Nat) : FiniteBlocks x :=
  (six_iff_finite x).mp (all_six x)

/-- Outside the known exceptional basin, the eventual least period is six. -/
theorem nonexceptional_six {x : Nat} (h : x ∉ exceptions) :
    ∃ t, Columns.LeastSix (run 13814 x t) := by
  obtain ⟨t,ret⟩ := all_six x
  rw [run_add] at ret
  have large : 1 < run 13814 x t :=
    Nat.lt_of_not_ge (fun le => h ((two_cycle_iff x).mp ⟨t,le⟩))
  rcases (periodic_points _).mp ⟨6,by decide,ret⟩ with eq|eq|six
  · omega
  · omega
  · exact ⟨t,six⟩


theorem no_escape (x : Nat) : ¬ Escapes 13814 x :=
  periodic_no_escape (all_periodic x)

/-- The universal repetition predicate used in the three-state census. -/
theorem cycles : SmallMachineBound.Cycles 13814 := by
  refine ⟨flushes,?_⟩
  intro x
  obtain ⟨t,h⟩ := all_six x
  exact ⟨t,t+6,by omega,h.symm⟩

end SmallMachine13814.Sync
