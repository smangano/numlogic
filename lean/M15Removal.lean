import SmallMachine13814Prefix

/-!
# A certificate for excluding infinitely many removals

An edge waits any finite number of ticks at a fixed cut, then advances the
cut by one block without spending another tick. Consecutive removals may
therefore have zero time between them.

The certificate uses a natural counter and a second measurement bounded
along each fixed orbit. The bound can depend on the entire starting state.
A removal either spends counter or lowers the available upper bound on
the measurement for the rest of that fixed orbit. Both facts matter.
A positive gain on restoring a block alone does not exclude a chain.
-/

namespace M15

/-- The state and block types, counter, measurement and classification of
blocks are parameters. For a weakly priced block, restoration must commute
with waiting and increase the measurement by at least one. -/
theorem excludeChains {State Block : Type}
    (run : State → Nat → State) (restore : Block → State → State)
    (cost measure : State → Nat)
    (add : ∀ p s t, run p (s+t) = run (run p s) t)
    (wait : ∀ p t, cost (run p t) ≤ cost p)
    (classify : ∀ a, (∀ q, cost q < cost (restore a q)) ∨
      ((∀ q, cost q ≤ cost (restore a q)) ∧
       (∀ q t, run (restore a q) t = restore a (run q t)) ∧
       (∀ q, measure q < measure (restore a q))))
    (bounded : ∀ p, ∃ M, ∀ t, measure (run p t) ≤ M) :
    ¬ ∃ p : Nat → State, ∀ n, ∃ t a, run (p n) t = restore a (p (n+1)) := by
  rintro ⟨p, chain⟩
  -- Start anywhere on the chain. Use lexicographic descent on the
  -- remaining cost and an upper bound valid for all future wait times.
  suffices impossible : ∀ d M n, cost (p n) ≤ d →
      (∀ t, measure (run (p n) t) ≤ M) → False by
    obtain ⟨M, hm⟩ := bounded (p 0)
    exact impossible _ M 0 (Nat.le_refl _) hm
  intro d
  induction d using Nat.strongRecOn with
  | ind d lowerCost =>
    intro M
    induction M using Nat.strongRecOn with
    | ind M lowerBound =>
      intro n hd hm
      obtain ⟨s, a, edge⟩ := chain n
      have budget := Nat.le_trans (wait (p n) s) hd
      rw [edge] at budget
      rcases classify a with strict | ⟨weak, persist, gain⟩
      · obtain ⟨M', hm'⟩ := bounded (p (n+1))
        exact lowerCost _ (Nat.lt_of_lt_of_le (strict _) budget) M' (n+1)
          (Nat.le_refl _) hm'
      · have smaller (t : Nat) : measure (run (p (n+1)) t) < M := by
          have bound := hm (s+t)
          rw [add, edge, persist] at bound
          exact Nat.lt_of_lt_of_le (gain _) bound
        have pos := smaller 0
        exact lowerBound (M-1) (by omega) (n+1) (Nat.le_trans (weak _) budget)
          (fun t => by have := smaller t; omega)

open SmallMachine13814.Sync

/-- Public goal for the 13814 remainder system. The first pair is arbitrary.
An edge can remove either legal block, with no bound on how long it waits. -/
def NoInfiniteRemovals : Prop :=
  ¬ ∃ p : Nat → Pair, ∀ n, ∃ (t : Nat) (a : Letter), steps (p n) t = lower a (p (n+1))

/-- Specialization for the pricing that spends one or more units on V.
No particular choice of counter, measurement or orbit bound is imported. -/
theorem certify (cost measure : Pair → Nat)
    (tick : ∀ p, cost (step p) ≤ cost p)
    (strict : ∀ q, cost q < cost (lower .v q))
    (weak : ∀ q, cost q ≤ cost (lower .w q))
    (persist : ∀ q, step (lower .w q) = lower .w (step q))
    (gain : ∀ q, measure q < measure (lower .w q))
    (bounded : ∀ p, ∃ M, ∀ t, measure (steps p t) ≤ M) :
    NoInfiniteRemovals := by
  apply excludeChains steps lower cost measure steps_add _ _ bounded
  · intro p t
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => exact Nat.le_trans (tick _) ih
  · intro a
    cases a with
    | v => exact .inl strict
    | w =>
      refine .inr ⟨weak, ?_, gain⟩
      intro q t
      induction t with
      | zero => rfl
      | succ t ih => rw [steps, ih, persist, steps]

end M15
