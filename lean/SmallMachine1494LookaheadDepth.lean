import SmallMachine1494Lookahead
import SmallMachine1494SymbolicFilter16

/-!
# Increasing lift depth versus failure of a branch

The quantifiers in Growing require a finite winning window at every
depth. A dead branch alone defeats all policies at one depth and does
not witness growth. The example uses the pair 000, 21 from Claude's
depth-15 table (board, 28 December 2026).
-/

namespace SmallMachine1494Symbolic.Delay
open SmallMachineSlow SmallMachine1494Lift TwoLoops

variable {d e k l : Nat} {s t s' t' : Boundary} {u v w : List Tag}

/-- Only the first d bits on either boundary matter. -/
theorem Cross.restrict (h : Cross e s w t) (le : d ≤ e)
    (hs : ∀ i < d, s i = s' i) (ht : ∀ i < d, t i = t' i) :
    Cross d s' w t' := by
  induction d generalizing e s s' t t' w with
  | zero => trivial
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      obtain ⟨a,first,eq,g⟩ := h
      exact ⟨a, by rw [← ht 0 (by omega), ← hs 0 (by omega), first],
        by rw [← ht 0 (by omega),eq], ih g (by omega)
          (fun i hi => hs (i+1) (by omega)) (fun i hi => ht (i+1) (by omega))⟩

theorem free_iff : LiftDepth d w ↔ ∃ s t, Cross d s w t := by
  induction d generalizing w with
  | zero => exact ⟨fun _ => ⟨fun _ => 0, fun _ => 0, trivial⟩,fun _ => trivial⟩
  | succ d ih =>
    constructor
    · rintro ⟨v,r,eq,rest⟩
      obtain ⟨s,t,g⟩ := ih.mp rest
      exact ⟨fun i => Nat.casesOn i (initial v r) s, fun i => Nat.casesOn i r t,
        v, rfl, eq, g⟩
    · rintro ⟨s,t,v,_,eq,g⟩
      exact ⟨v,t 0,eq,ih.mpr ⟨_,_,g⟩⟩

theorem Ahead.shallower (h : Ahead e k u v) (le : d ≤ e) : Ahead d k u v := by
  obtain ⟨F,g⟩ := h
  exact ⟨F,fun p a t len => (g p a t len).restrict le
    (fun _ _ => rfl) (fun _ _ => rfl)⟩

theorem Ahead.more (h : Ahead d k u v) (le : k ≤ l) : Ahead d l u v := by
  obtain ⟨F,g⟩ := h
  refine ⟨fun p t => F p (t.take k), fun p a t len => ?_⟩
  have step := g p a (t.take k) (by rw [List.length_take,len,Nat.min_eq_left le])
  dsimp only
  rw [List.take_take, Nat.min_eq_left le]
  have eq : (a :: t.take k).take k = (a :: t).take k := by
    cases k <;> simp [List.take_take]
  rw [eq] at step
  exact step

theorem Ahead.lift (h : Ahead d k u v) (a : List Bool) : LiftDepth d (encode u v a) := by
  obtain ⟨F,g⟩ := h
  exact free_iff.mpr ⟨_,_,g.run [] a (List.replicate k false) (by simp)⟩

theorem tree_of_finite (h : ∀ d, ∃ k, Ahead d k u v) : Tree [] u v := by
  intro a d
  obtain ⟨_,g⟩ := h d
  exact g.lift a

/-- Every depth has finite delay, and eventually *every* working window
exceeds any prescribed bound. -/
def Growing (u v : List Tag) : Prop :=
  (∀ d, ∃ k, Ahead d k u v) ∧
  ∀ k, ∃ D, ∀ d ≥ D, ∀ l, Ahead d l u v → k < l

theorem growing_iff :
    Growing u v ↔ (∀ d, ∃ k, Ahead d k u v) ∧ ¬ ∃ k, ∀ d, Ahead d k u v := by
  constructor
  · rintro ⟨works,big⟩
    refine ⟨works,?_⟩
    rintro ⟨k,g⟩
    obtain ⟨D,bound⟩ := big k
    exact Nat.lt_irrefl k (bound D (Nat.le_refl _) k (g D))
  · rintro ⟨works,none⟩
    refine ⟨works,fun k => ?_⟩
    obtain ⟨D,bad⟩ := Classical.not_forall.mp (fun g => none ⟨k,g⟩)
    exact ⟨D,fun d de l g => Nat.lt_of_not_ge fun le => bad ((g.shallower de).more le)⟩

/-- Choices 1101110001111 with false = 000 and true = 21. -/
def losingBranch : List Bool :=
  [true,true,false,true,true,true,false,false,false,true,true,true,true]

theorem control_rejected :
    ¬ LiftDepth 16 (encode [0,0,0] [2,1] losingBranch) := by
  intro ok
  exact depth16_accepted ok (by decide +kernel)

theorem control_no_delay (d k : Nat) (le : 16 ≤ d) : ¬ Ahead d k [0,0,0] [2,1] :=
  fun h => control_rejected ((h.shallower le).lift losingBranch)

theorem control_not_growing : ¬ Growing [0,0,0] [2,1] := by
  rintro ⟨all,_⟩
  obtain ⟨k,h⟩ := all 16
  exact control_no_delay 16 k (Nat.le_refl _) h

end SmallMachine1494Symbolic.Delay
