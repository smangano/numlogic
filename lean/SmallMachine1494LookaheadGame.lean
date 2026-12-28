import SmallMachine1494LookaheadDepth

/-!
# The fixed-depth safety game with a window of future block choices

This is the usual queue construction for delay games (Zimmermann, §3.1,
https://arxiv.org/pdf/1709.03539#page=6). The initial boundary is chosen
after the first k choices are known. Once the next choice is revealed,
the new boundary can depend on it. No hypothesis on strategy memory is
needed to characterize winning by an invariant set of boundaries.
-/

namespace SmallMachine1494Symbolic.Delay
open SmallMachineSlow SmallMachine1494Lift

abbrev Windows := List Bool → Boundary → Prop

/-- Each initial window must admit at least one boundary. -/
def Covers (k : Nat) (S : Windows) : Prop :=
  ∀ w : List Bool, w.length = k → ∃ s, S w s

/-- For every possible new bit there is a compatible successor.
The length-(k+1) sequence a :: t contains both overlapping windows. -/
def Stable (d k : Nat) (u v : List Tag) (S : Windows) : Prop :=
  ∀ (a : Bool) (t : List Bool), t.length = k → ∀ s, S ((a :: t).take k) s →
    ∃ z, Cross d s (block u v a) z ∧ S t z

variable {d k n m : Nat} {u v : List Tag} {S : Windows}

theorem ahead_iff_stable :
    Ahead d k u v ↔ ∃ S, Covers k S ∧ Stable d k u v S := by
  constructor
  · rintro ⟨F,h⟩
    refine ⟨fun w s => ∃ p, F p w = s, fun w _ => ⟨F [] w, [], rfl⟩, ?_⟩
    rintro a t len s ⟨p,rfl⟩
    exact ⟨F (p ++ [a]) t, h p a t len, p ++ [a], rfl⟩
  rintro ⟨S, start, step⟩
  classical
  -- Fill unused entries arbitrarily. Only windows of length k matter.
  let first (w : List Bool) : Boundary :=
    if len : w.length = k then (start w len).choose else fun _ => 0
  let move (a : Bool) (t : List Bool) (s : Boundary) : Boundary :=
    if h : t.length = k ∧ S ((a :: t).take k) s
    then (step a t h.1 s h.2).choose else fun _ => 0
  have valid (a : Bool) (t : List Bool) (s : Boundary) (len : t.length = k)
      (hs : S ((a :: t).take k) s) :
      Cross d s (block u v a) (move a t s) ∧ S t (move a t s) := by
    simp only [move, dif_pos (And.intro len hs)]
    exact (step a t len s hs).choose_spec
  -- Reversed histories let us extend a policy by one observed block.
  let rev : Policy := List.rec first (fun a _ f t => move a t (f ((a :: t).take k)))
  have live (p t : List Bool) (len : t.length = k) : S t (rev p t) := by
    induction p generalizing t with
    | nil =>
      change S t (first t)
      rw [show first t = (start t len).choose from dif_pos len]
      exact (start t len).choose_spec
    | cons a p ih =>
      exact (valid a t _ len (ih _ (by simp [len]))).2
  refine ⟨fun p => rev p.reverse, ?_⟩
  intro p a t len
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact (valid a t _ len (live p.reverse _ (by simp [len]))).1

/-- Survive n further blocks against every sequence of new choices. -/
def Rounds (d k : Nat) (u v : List Tag) : Nat → Windows
  | 0, _, _ => True
  | n+1, w, s => ∀ (a : Bool) (t : List Bool), t.length = k →
      (a :: t).take k = w → ∃ z, Cross d s (block u v a) z ∧ Rounds d k u v n t z

theorem Stable.rounds (h : Stable d k u v S) (n : Nat)
    {w : List Bool} {s : Boundary} (hs : S w s) : Rounds d k u v n w s := by
  induction n generalizing w s with
  | zero => trivial
  | succ n ih =>
    intro a t len eq
    obtain ⟨z,cross,ok⟩ := h a t len s (eq.symm ▸ hs)
    exact ⟨z,cross,ih ok⟩

theorem Rounds.antitone (le : m ≤ n) {w : List Bool} {s : Boundary}
    (h : Rounds d k u v n w s) : Rounds d k u v m w s := by
  induction m generalizing n w s with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro a t len eq
      obtain ⟨z,cross,ok⟩ := h a t len eq
      exact ⟨z,cross,ih (Nat.le_of_succ_le_succ le) ok⟩

theorem Ahead.covers_rounds (h : Ahead d k u v) (n : Nat) :
    Covers k (Rounds d k u v n) := by
  obtain ⟨_,start,step⟩ := ahead_iff_stable.mp h
  intro w len
  obtain ⟨s,hs⟩ := start w len
  exact ⟨s,step.rounds n hs⟩

theorem no_ahead_of_empty {w : List Bool} (len : w.length = k)
    (empty : ∀ s, ¬ Rounds d k u v n w s) : ¬ Ahead d k u v := by
  intro h
  obtain ⟨s,hs⟩ := h.covers_rounds n w len
  exact empty s hs

theorem Rounds.change {s s' : Boundary} {w : List Bool}
    (h : Rounds d k u v n w s) (e : ∀ i < d, s i = s' i) :
    Rounds d k u v n w s' := by
  cases n with
  | zero => trivial
  | succ n =>
    intro a t len eq
    obtain ⟨z,cross,ok⟩ := h a t len eq
    exact ⟨z,Cross.restrict cross (Nat.le_refl _) e (fun _ _ => rfl),ok⟩

/-- At a fixed lift depth only finitely many boundary prefixes matter.
If arbitrarily many rounds can be handled, choose one such prefix
that handles every round count. -/
private theorem select_boundary {w : List Bool} (Q : Boundary → Prop)
    (keep : ∀ {s z}, Q s → (∀ i < d, s i = z i) → Q z)
    (each : ∀ n, ∃ s, Q s ∧ Rounds d k u v n w s) :
    ∃ s, Q s ∧ ∀ n, Rounds d k u v n w s := by
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice each
  obtain ⟨s,_,limit⟩ := finite_diagonal x (fun _ _ => (0 : Fin 1))
  refine ⟨s,?_,?_⟩
  · obtain ⟨j,_,e⟩ := limit d 0
    exact keep (hx j).1 (fun i hi => (e i hi).1)
  · intro n
    obtain ⟨j,le,e⟩ := limit d n
    exact (Rounds.antitone le (hx j).2).change (fun i hi => (e i hi).1)

/-- Every failure at fixed depth and fixed lookahead has a finite
horizon witness, even when the policy can depend on the entire past. -/
theorem ahead_iff_rounds :
    Ahead d k u v ↔ ∀ n, Covers k (Rounds d k u v n) := by
  refine ⟨Ahead.covers_rounds, fun h => ahead_iff_stable.mpr ?_⟩
  refine ⟨fun w s => ∀ n, Rounds d k u v n w s, ?_, ?_⟩
  · intro w len
    obtain ⟨s,_,ok⟩ := select_boundary (d := d) (k := k) (u := u) (v := v) (w := w)
      (fun _ => True) (fun _ _ => trivial) (fun n => by
        obtain ⟨s,hs⟩ := h n w len
        exact ⟨s,trivial,hs⟩)
    exact ⟨s,ok⟩
  · intro a t len s hs
    exact select_boundary (Cross d s (block u v a))
      (fun cross eq => Cross.restrict cross (Nat.le_refl _) (fun _ _ => rfl) eq)
      (fun n => hs (n+1) a t len rfl)

theorem ahead_of_stabilization (allWindows : Covers k (Rounds d k u v n))
    (stop : ∀ w s, Rounds d k u v n w s → Rounds d k u v (n+1) w s) :
    Ahead d k u v := by
  refine ahead_iff_stable.mpr ⟨_,allWindows,?_⟩
  intro a t len s hs
  exact stop _ _ hs a t len rfl

end SmallMachine1494Symbolic.Delay
