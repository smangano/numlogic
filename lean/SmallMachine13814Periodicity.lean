import SmallMachine13814Prefix
import SmallMachine13814Wait
import SmallMachine13814Cycles

/-!
# Eventual periodicity is equivalent to finitely many permanent blocks

All statements refer to the orbit of the original natural number.
The depth counts the base P and every subsequent V or W. The two-cycle
basin has no base, so its depth is bounded by zero.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow
open SmallMachineRegular (width)
open SmallMachinePump (run_add)

/-- A cut at positive depth d. Longer prefixes also admit this cut. -/
def HasDepth (x d : Nat) : Prop :=
  ∃ w p, w.length + 1 = d ∧ x = assemble w p

/-- One finite bound on all depths ever present along the orbit. -/
def FiniteBlocks (x : Nat) : Prop :=
  ∃ bound, ∀ t d, HasDepth (run 13814 x t) d → d ≤ bound

/-- A conventional tail period, quantified over all later times. -/
def EventuallyPeriodic (x : Nat) : Prop :=
  ∃ start period, 0 < period ∧ ∀ t ≥ start,
    run 13814 x (t+period) = run 13814 x t

/-- Entry into the previously classified set of six-tick returns.
This includes the two-cycle through zero. -/
def EventuallySix (x : Nat) : Prop :=
  ∃ t, run 13814 x (t+6) = run 13814 x t

theorem depth_persists {x d : Nat} (h : HasDepth x d) (t : Nat) :
    HasDepth (run 13814 x t) d := by
  obtain ⟨w,p,len,rfl⟩ := h
  exact ⟨w,steps p t,len,run_assemble ..⟩

/-- A single wait on the *actual* orbit, starting at any specified cut.
The second case appends one symbol to the very same low word. -/
theorem next_block (w : List Letter) (p : Pair) :
    ∃ t ≤ width p.2 + 32,
      run 13814 (assemble w p) (t+6) = run 13814 (assemble w p) t ∨
      ∃ a r, run 13814 (assemble w p) t = assemble (w ++ [a]) r := by
  obtain ⟨t,ht,event,_⟩ := first_event p
  refine ⟨t,ht,?_⟩
  rw [run_assemble, run_assemble, steps_add]
  rcases event with ending|ext
  · left
    rw [ending_returns _ ending]
  · obtain ⟨a,r,e⟩ := (extension_iff _).mp ext
    exact .inr ⟨a,r,by rw [e,append_block]⟩

private theorem start_or_six (x : Nat) :
    EventuallySix x ∨ ∃ t, HasDepth (run 13814 x t) 1 := by
  by_cases h : x ∈ exceptions
  · obtain ⟨t,ht⟩ := (two_cycle_iff x).mpr h
    left
    refine ⟨t,?_⟩
    rw [run_add]
    rcases (show run 13814 x t = 0 ∨ run 13814 x t = 1 by omega) with e|e <;>
      rw [e] <;> decide +kernel
  · obtain ⟨t,_,hit⟩ := first_lock x h
    obtain ⟨p,e⟩ := (base_iff _).mp hit
    exact .inr ⟨t,[],p,rfl,e⟩

/-- A seed that never returns after six ticks acquires every positive
depth. No lower bound on the time between removals is needed. -/
theorem reaches_depth {x : Nat} (never : ¬ EventuallySix x) (k : Nat) :
    ∃ t, HasDepth (run 13814 x t) (k+1) := by
  induction k with
  | zero => exact (start_or_six x).resolve_left never
  | succ k ih =>
    obtain ⟨s,w,p,len,e⟩ := ih
    obtain ⟨t,_,event⟩ := next_block w p
    rcases event with ret|⟨a,r,more⟩
    · apply False.elim
      apply never
      refine ⟨s+t,?_⟩
      rw [Nat.add_assoc, run_add, run_add 13814 x s t, e]
      exact ret
    · exact ⟨s+t,w ++ [a],r,by simp [len],by rw [run_add,e,more]⟩

theorem finite_implies_six {x : Nat} (h : FiniteBlocks x) : EventuallySix x := by
  obtain ⟨b,hb⟩ := h
  apply Classical.byContradiction
  intro never
  obtain ⟨t,d⟩ := reaches_depth never b
  exact (Nat.not_succ_le_self b) (hb t _ d)

/-- Recurrence of one value implies recurrence of the entire tail. -/
theorem repeat_tail {x start period : Nat}
    (same : run 13814 x (start+period) = run 13814 x start) :
    ∀ t ≥ start, run 13814 x (t+period) = run 13814 x t := by
  intro t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show start+k+period = start+period+k by omega, run_add _ _ (start+period),
    same, ← run_add]

theorem six_implies_periodic {x : Nat} (h : EventuallySix x) : EventuallyPeriodic x := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,6,by decide,repeat_tail e⟩

/-- Arbitrarily many permanent blocks imply escape in the strong
sense of eventually remaining above every prescribed integer. -/
theorem infinite_escape {x : Nat} (h : ¬ FiniteBlocks x) : Escapes 13814 x := by
  intro bound
  have hit : ∃ t d, HasDepth (run 13814 x t) d ∧ bound < d := by
    apply Classical.byContradiction
    intro nh
    exact h ⟨bound,fun t d hd => Nat.le_of_not_gt (fun lt => nh ⟨t,d,hd,lt⟩)⟩
  obtain ⟨t,d,hd,lt⟩ := hit
  refine ⟨t,?_⟩
  intro s hs
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨w,p,len,e⟩ := depth_persists hd k
  rw [run_add,e]
  exact Nat.lt_of_lt_of_le lt (len ▸ depth_le w p)

private theorem returns_late {x start period : Nat} (pos : 0 < period)
    (h : ∀ t ≥ start, run 13814 x (t+period) = run 13814 x t) (n : Nat) :
    ∃ s ≥ n, run 13814 x s = run 13814 x start := by
  induction n with
  | zero => exact ⟨start,Nat.zero_le _,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs,e⟩ := ih
    by_cases early : s < start
    · exact ⟨start,by omega,rfl⟩
    · exact ⟨s+period,by omega,(h s (by omega)).trans e⟩

theorem periodic_no_escape {x : Nat} (h : EventuallyPeriodic x) : ¬ Escapes 13814 x := by
  obtain ⟨start,period,pos,rep⟩ := h
  intro esc
  obtain ⟨t,ht⟩ := esc (run 13814 x start)
  obtain ⟨s,hs,e⟩ := returns_late pos rep t
  have := ht s hs
  omega

/-- The requested equivalence, for every natural seed including zero. -/
theorem periodic_iff_finite (x : Nat) : EventuallyPeriodic x ↔ FiniteBlocks x := by
  constructor
  · intro h
    exact Classical.byContradiction (fun n => periodic_no_escape h (infinite_escape n))
  · exact fun h => six_implies_periodic (finite_implies_six h)

theorem six_iff_finite (x : Nat) : EventuallySix x ↔ FiniteBlocks x :=
  ⟨fun h => (periodic_iff_finite x).mp (six_implies_periodic h), finite_implies_six⟩

theorem escape_iff_infinite (x : Nat) : Escapes 13814 x ↔ ¬ FiniteBlocks x :=
  ⟨fun esc h => periodic_no_escape ((periodic_iff_finite x).mpr h) esc, infinite_escape⟩

/-- In particular, any periodic point itself returns in six ticks. -/
theorem return_six {x period : Nat} (pos : 0 < period) (ret : run 13814 x period = x) :
    run 13814 x 6 = x := by
  have tail := repeat_tail (start := 0) (period := period) (x := x) (by rwa [Nat.zero_add])
  have per : EventuallyPeriodic x := ⟨0,period,pos,tail⟩
  obtain ⟨t,eq⟩ := finite_implies_six ((periodic_iff_finite x).mp per)
  obtain ⟨s,hs,e⟩ := returns_late pos tail t
  have late := repeat_tail eq s hs
  change run 13814 x s = x at e
  rwa [run_add,e] at late

/-- No least period beyond the two-cycle and the classified six-cycles.
The quantifier on the left has no cut-off. -/
theorem periodic_points (x : Nat) :
    (∃ k, 0 < k ∧ run 13814 x k = x) ↔ x = 0 ∨ x = 1 ∨ Columns.LeastSix x := by
  rw [Columns.least_six_iff, ← Columns.solutions]
  exact ⟨fun ⟨_,pos,ret⟩ => return_six pos ret, fun h => ⟨6,by decide,h⟩⟩

end SmallMachine13814.Sync
