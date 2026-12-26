import SmallMachine1494BoundaryLocal

/-!
# Local observation tests indexed by distance below the boundary

A different set of allowed observations may be used at every height.
The predecessor rule here takes exactly one step, with no union of
observations from different heights. Observations at a single height
can still come from different cyclic columns.
-/

namespace SmallMachine1494BoundaryLayers
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryLocal (Accept stage)
open ScannerDuality (Least steps)

variable {α β : Type}

def layer (obs : Column → Nat → α) (b : Column) : Nat → α → Prop
  | 0, a => ∃ t, obs b t = a
  | n+1, a => ∃ c, Cyclic c ∧ Accept obs (layer obs b n) (up c) ∧ ∃ t, obs c t = a

/-- The family S may depend arbitrarily on the exact distance from the seed. -/
structure Layered (obs : Column → Nat → α) (b : Column) (S : Nat → α → Prop)
    (d : Nat) : Prop where
  seed : Accept obs (S 0) b
  back : ∀ n c, Cyclic c → Accept obs (S n) (up c) → Accept obs (S (n+1)) c
  safe : ∀ n c, Cyclic c → Legal c → Accept obs (S n) c → Repeats c d

variable {obs : Column → Nat → α} {b c : Column} {n m d h x p : Nat}
  {S : Nat → α → Prop}

theorem of_plain {A : α → Prop} (I : Invariant b (Accept obs A) d) :
    Layered obs b (fun _ => A) d :=
  ⟨I.seed,fun _ => I.back,fun _ => I.safe⟩

theorem layer_subset_stage (n : Nat) {a : α} (e : layer obs b n a) : stage obs b n a := by
  induction n generalizing a with
  | zero => exact e
  | succ n ih =>
    obtain ⟨z,cyc,ok,t,rfl⟩ := e
    exact Or.inr ⟨z,cyc,fun i => ih (ok i),t,rfl⟩

/-- Even a different choice of allowed set at every height must contain
every observation forced at the corresponding layer. -/
theorem least (I : Layered obs b S d) (n : Nat) {a : α} (e : layer obs b n a) :
    S n a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨t,rfl⟩ := e
    exact I.seed t
  | succ n ih =>
    obtain ⟨z,cyc,ok,t,rfl⟩ := e
    exact I.back n z cyc (fun i => ih (ok i)) t

theorem obstruction (cyc : Cyclic c) (a : Legal c) (bad : ¬ Repeats c d)
    (ok : Accept obs (layer obs b n) c) : ¬ ∃ S, Layered obs b S d := by
  rintro ⟨S,I⟩
  exact bad (I.safe n c cyc a fun i => least I n (ok i))

/-- Completeness for this template requires no finiteness hypothesis. -/
theorem layered_iff :
    (∃ S, Layered obs b S d) ↔
      ∀ n z, Cyclic z → Legal z → Accept obs (layer obs b n) z → Repeats z d := by
  constructor
  · rintro ⟨S,I⟩ k z cyc a ok
    exact I.safe k z cyc a fun i => least I k (ok i)
  · intro safe
    exact ⟨layer obs b,fun t => ⟨t,rfl⟩,fun _ z cyc ok t => ⟨z,cyc,ok,t,rfl⟩,safe⟩

/-- Inclusion between layers propagates by the same number of further steps. -/
theorem propagate (inc : ∀ a, layer obs b m a → layer obs b n a) (k : Nat) :
    ∀ a, layer obs b (m+k) a → layer obs b (n+k) a := by
  induction k with
  | zero => exact inc
  | succ k ih =>
    rintro a ⟨z,cyc,ok,t,rfl⟩
    exact ⟨z,cyc,fun i => ih _ (ok i),t,rfl⟩

/-- It suffices to check a finite prefix if a later layer is contained
in an earlier one. No nesting of consecutive layers is required. -/
theorem certify (lt : n < m) (inc : ∀ a, layer obs b m a → layer obs b n a)
    (safe : ∀ k, k < m → ∀ z, Cyclic z → Legal z → Accept obs (layer obs b k) z →
      Repeats z d) : ∃ S, Layered obs b S d := by
  apply layered_iff.mpr
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k < m
    · exact safe k e
    intro z cyc a ok
    apply ih (n+(k-m)) (by omega) z cyc a
    intro t
    apply propagate inc (k-m)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt e)]
    exact ok t

/-- A coarser observation may even be recovered differently at each height. -/
theorem refine_observation {fine : Column → Nat → β} (forget : Nat → β → α)
    (eq : ∀ k z t, forget k (fine z t) = obs z t) (I : Layered obs b S d) :
    Layered fine b (fun k => S k ∘ forget k) d := by
  have same (k : Nat) (z : Column) : Accept fine (S k ∘ forget k) z ↔
      Accept obs (S k) z := by
    simp only [Accept,Function.comp_apply,eq]
  exact ⟨(same 0 b).mpr I.seed,
    fun k z cyc ok => (same _ _).mpr (I.back k z cyc ((same _ _).mp ok)),
    fun k z cyc a ok => I.safe k z cyc a ((same _ _).mp ok)⟩

theorem Layered.pull (I : Layered obs b S d) (cyc : Cyclic c)
    (e : steps up c h = b) : Accept obs (S h) c := by
  induction h generalizing c with
  | zero =>
    change c = b at e
    rw [e]
    exact I.seed
  | succ h ih =>
    obtain ⟨p,hp,r⟩ := cyc
    rw [ScannerDuality.steps_first] at e
    exact I.back h c ⟨p,hp,r⟩ (ih ⟨p,hp,r.upward⟩ e)

theorem Layered.return_time (I : Layered obs b S d) (cyc : ScannerDuality.Periodic M.tick x)
    (matchCut : column x h = b) : steps M.tick x d = x := by
  obtain ⟨p,hp,ret⟩ := cyc
  have cy : Cyclic (column x 0) := ⟨p,hp,repeats ret 0⟩
  exact bottom_iff.mp (I.safe h _ cy (legal x) (I.pull cy ((column_steps x h).symm.trans matchCut)))

theorem Layered.period_dvd (I : Layered obs b S d) (l : Least M.tick x p)
    (matchCut : column x h = b) : p ∣ d :=
  ScannerDuality.Scanner.period_dvd l (I.return_time ⟨p,l.1,l.2.1⟩ matchCut)

/-- Forgetting the height after testing a whole column still gives a
backward invariant. This differs from mixing observations across heights. -/
theorem Layered.invariant (I : Layered obs b S d) :
    Invariant b (fun z => ∃ k, Accept obs (S k) z) d where
  seed := ⟨0,I.seed⟩
  back z cyc ok := by
    obtain ⟨k,e⟩ := ok
    exact ⟨k+1,I.back k z cyc e⟩
  safe z cyc a ok := by
    obtain ⟨k,e⟩ := ok
    exact I.safe k z cyc a e

theorem Layered.period_dvd_of_rotation (I : Layered obs b S d) (l : Least M.tick x p)
    (a : Nat) (matchCut : column (steps M.tick x a) h = b) : p ∣ d :=
  I.invariant.period_dvd_of_rotation l a matchCut

end SmallMachine1494BoundaryLayers
