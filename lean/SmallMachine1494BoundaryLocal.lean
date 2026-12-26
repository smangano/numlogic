import SmallMachine1494BoundaryInvariant

/-!
# Least closed sets of local observations on 1494 columns

Fix the observation available at each tick. The only admissible predicates
in this module require every observation of the column to be in a single
allowed set. Saturation gives exactly the least set compatible with the
seed and the predecessor condition. This is the finite powerset instance
of fixpoint abstraction (Cousot and Cousot, CAV 2002, Theorem 1).

The cyclic columns supplying two observations need not be the same.
Thus a bad bottom at some stage refutes this *form of invariant*, without
necessarily giving a bad integer cycle. No graph implementation is assumed.
-/

namespace SmallMachine1494BoundaryLocal
open SmallMachine1494BoundaryInvariant

variable {α β : Type}

/-- A universal test on observations. The observation can include the phase. -/
def Accept (obs : Column → Nat → α) (S : α → Prop) (c : Column) : Prop :=
  ∀ t, S (obs c t)

/-- Apply one abstract predecessor step, retaining previous observations. -/
def stage (obs : Column → Nat → α) (b : Column) : Nat → α → Prop
  | 0, a => ∃ t, obs b t = a
  | n+1, a => stage obs b n a ∨
      ∃ c, Cyclic c ∧ Accept obs (stage obs b n) (up c) ∧ ∃ t, obs c t = a

variable {obs : Column → Nat → α} {b c : Column} {n m d : Nat} {S : α → Prop}

theorem grows (le : n ≤ m) {a : α} (h : stage obs b n a) : stage obs b m a := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem seed (obs : Column → Nat → α) (b : Column) (n : Nat) :
    Accept obs (stage obs b n) b :=
  fun t => grows (n := 0) (Nat.zero_le n) ⟨t,rfl⟩

/-- Each stage is forced by *any* invariant with this observation. -/
theorem least (I : Invariant b (Accept obs S) d) (n : Nat) {a : α}
    (h : stage obs b n a) : S a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨t,rfl⟩ := h
    exact I.seed t
  | succ n ih =>
    rcases h with old | ⟨z,cyc,ok,t,rfl⟩
    · exact ih old
    exact I.back z cyc (fun i => ih (ok i)) t

/-- A bad bottom accepted even before stabilization rules out the template. -/
theorem obstruction (cyc : Cyclic c) (legal : Legal c) (bad : ¬ Repeats c d)
    (ok : Accept obs (stage obs b n) c) : ¬ ∃ S, Invariant b (Accept obs S) d := by
  rintro ⟨S,I⟩
  exact bad (I.safe c cyc legal fun i => least I n (ok i))

/-- It suffices to find a safe stage where no new observations are forced. -/
theorem certify (fixed : ∀ a, stage obs b (n+1) a → stage obs b n a)
    (safe : ∀ z, Cyclic z → Legal z → Accept obs (stage obs b n) z → Repeats z d) :
    Invariant b (Accept obs (stage obs b n)) d where
  seed := seed obs b n
  back z cyc ok t := fixed _ (Or.inr ⟨z,cyc,ok,t,rfl⟩)
  safe := safe

/-- Finitely many possible observations suffice. No bound on periods is
needed, and the observations may live in a larger, even infinite, type. -/
theorem stabilizes (b : Column) (alphabet : List α)
    (cover : ∀ z t, obs z t ∈ alphabet) :
    ∃ n, ∀ a, stage obs b (n+1) a → stage obs b n a := by
  have all (s : List α) :
      ∃ k, ∀ a ∈ s, ∀ m, stage obs b m a → stage obs b k a := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons x s ih =>
      obtain ⟨k,hk⟩ := ih
      have once : ∃ l, ∀ m, stage obs b m x → stage obs b l x := by
        by_cases e : ∃ m, stage obs b m x
        · obtain ⟨l,hl⟩ := e
          exact ⟨l,fun _ _ => hl⟩
        exact ⟨0,fun m hm => (e ⟨m,hm⟩).elim⟩
      obtain ⟨l,hl⟩ := once
      refine ⟨k+l,fun a mem m h => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact grows (by omega) (hl m h)
      exact grows (by omega) (hk a mem m h)
  obtain ⟨k,hk⟩ := all alphabet
  refine ⟨k,fun a h => ?_⟩
  rcases h with old | ⟨z,cyc,ok,t,rfl⟩
  · exact old
  exact hk _ (cover z t) (k+1) (Or.inr ⟨z,cyc,ok,t,rfl⟩)

/-- For a finite observation alphabet, testing every stage is complete
for this template. Finitely many stages suffice, but evaluating one
stage still requires a separate treatment of arbitrary cyclic columns. -/
theorem local_iff (alphabet : List α) (cover : ∀ z t, obs z t ∈ alphabet) :
    (∃ S, Invariant b (Accept obs S) d) ↔
      ∀ n z, Cyclic z → Legal z → Accept obs (stage obs b n) z → Repeats z d := by
  constructor
  · rintro ⟨S,I⟩ k z cyc a ok
    exact I.safe z cyc a fun i => least I k (ok i)
  · intro safe
    obtain ⟨k,hk⟩ := stabilizes b alphabet cover
    exact ⟨_,certify hk (safe k)⟩

/-- Any test using less information can be expressed using a refinement
of that observation. Hence a negative result passes to coarser tests. -/
theorem refine_observation {fine : Column → Nat → β} (forget : β → α)
    (eq : ∀ z t, forget (fine z t) = obs z t) (I : Invariant b (Accept obs S) d) :
    Invariant b (Accept fine (S ∘ forget)) d := by
  have same : Accept fine (S ∘ forget) = Accept obs S := by
    funext z
    simp only [Accept,Function.comp_apply,eq]
  rwa [same]

end SmallMachine1494BoundaryLocal
