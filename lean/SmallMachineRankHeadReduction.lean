import SmallMachineRankHeadCanonical
import SmallMachineRankHeadDomain
import SmallMachineRankHeadProduct
import SmallMachineRankHeadRate

/-!
# From rational well-founded comparisons to one-tape scores

The reduction is unconditional. The final Collatz corollary has an
explicit extra hypothesis about the rate of a one-tape score. The
argument for that hypothesis in the companion note uses outside work.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower SmallMachineRegular SmallMachineFiveArithmetic Cone HeadRate

/-- A regular set of positive integers with representatives containing
every finite factor. One finite table scores the names on this set.
The table admits a zero-score run on every positive name. -/
structure Profile (G : Nat → Prop) (F : Nat → Nat) : Prop where
  factors : ∀ w : Bin, ∃ y, G y ∧ w <:+: bits y
  regular : ∃ Q : Type, (∃ l : List Q, ∀ a, a ∈ l) ∧
    ∃ (init : Q) (step : Q → Bool → Q) (ok : Q → Prop), ∀ x, 0 < x →
      (G x ↔ ok ((bits x).foldl step init))
  score : ∃ q, ∃ C : Reader q,
    (∀ x, 0 < x → Score C C.init (bits x) 0) ∧
    ∀ x, G x → Score C C.init (bits x) (F x) ∧
      ∀ v, Score C C.init (bits x) v → v ≤ F x

private theorem score_zero {q : Nat} {C : Reader q} {s t : Fin q} {x y : Bin}
    (done : C.final t) (path : Path C s x y 0 t) : Score C s x 0 := by
  have pos := s.isLt
  induction x generalizing s y with
  | nil => exact .stop (by omega) done path
  | cons a x ih =>
    obtain ⟨u,z,z',r,r',eq,left,right⟩ := split_first path rfl
    have : r' = 0 := by omega
    subst r'
    have : r = 0 := by omega
    subst r
    exact Score.read (by omega) left (ih right u.isLt)

/-- There is a single nonempty pattern whose maximum count over
predecessors has a finite one-tape realization on a regular domain.
No assumption of transitivity, termination or bounded delay is used. -/
theorem reduction {R : Rel} (rat : Rational R) (wf : WellFounded (Edge R)) :
    ∃ p, ∃ ne : p ≠ [], Profile (Good R (copies p ne)) (envelope R (copies p ne)) ∧
      ∀ x, Good R (copies p ne) x → envelope R (copies p ne) x ≤ (bits x).length := by
  obtain ⟨_,D,present⟩ := canonical rat
  obtain ⟨p,sep⟩ := exists_pattern D
  obtain ⟨_,C,prod⟩ := pattern_product D p sep.1
  have realize (x : Nat) (hx : 0 < x) (v : Nat) :
      (∃ y, Accepts C (bits x) y v) ↔
        ∃ z, 0 < z ∧ (z = x ∨ R x z) ∧ Packs p (bits z) v := by
    constructor
    · rintro ⟨y,acc⟩
      obtain ⟨a,pack⟩ := (prod _ _ _).mp acc
      obtain ⟨z,hz,below,rfl⟩ := (present _ hx _).mp a
      exact ⟨z,hz,below,pack⟩
    · rintro ⟨z,hz,below,pack⟩
      exact ⟨_,(prod _ _ _).mpr ⟨(present _ hx _).mpr ⟨z,hz,below,rfl⟩,pack⟩⟩
  have iff (x : Nat) (hx : 0 < x) :
      Good R (copies p sep.1) x ↔ Bounded C (bits x) := by
    constructor
    · rintro ⟨_,b,lim⟩
      refine ⟨b,?_⟩
      intro t done y v path
      obtain ⟨z,hz,below,pack⟩ := (realize x hx v).mp ⟨y,t,done,path⟩
      exact Nat.le_trans ((copies_spec sep.1 z).2 _ pack) (lim z hz below)
    · rintro ⟨b,lim⟩
      refine ⟨hx,b,?_⟩
      intro z hz below
      obtain ⟨_,t,done,path⟩ := (realize x hx _).mpr ⟨z,hz,below,(copies_spec sep.1 z).1⟩
      exact lim t done _ _ path
  refine ⟨p,sep.1,⟨good_factors present sep wf,?_,_,C,?_,?_⟩,
    fun _ good => envelope_le_length present sep good⟩
  · obtain ⟨Q,l,i,f,ok,h⟩ := bounded_regular C
    exact ⟨Q,l,i,f,ok,fun x hx => (iff x hx).trans (h _)⟩
  · intro x hx
    obtain ⟨_,_,fin,path⟩ := (realize x hx 0).mpr ⟨x,hx,.inl rfl,.zero _⟩
    exact score_zero fin path
  · intro x good
    have bounded := (iff x good.1).mp good
    constructor
    · obtain ⟨z,hz,below,eq⟩ := envelope_attained good
      rw [← eq,collapse bounded,realize x good.1]
      exact ⟨z,hz,below,(copies_spec sep.1 z).1⟩
    · intro v score
      obtain ⟨z,hz,below,pack⟩ := (realize x good.1 v).mp ((collapse bounded v).mp score)
      exact Nat.le_trans ((copies_spec sep.1 z).2 _ pack) (envelope_upper good hz below)

/-- The precise remaining analytic input, with no two-tape assumption. -/
def RateEstimate (r B : Nat) : Prop :=
  ∀ (R : Rel) (p : Bin) (ne : p ≠ []),
    Profile (Good R (copies p ne)) (envelope R (copies p ne)) →
    ∃ S x A d E g, 0 < S ∧ Test R (copies p ne) r B S x A d E g

theorem barrier_of_estimate {R : Rel} {r B : Nat} (estimate : RateEstimate r B)
    (rat : Rational R) (wf : WellFounded (Edge R)) (tr : Trans R) :
    ¬DelayedAbove (rule false) R r B := by
  obtain ⟨p,ne,profile,_⟩ := reduction rat wf
  obtain ⟨_,_,_,_,_,_,start,test⟩ := estimate R p ne profile
  exact no_delay tr start test

end SmallMachineRank.Heads
