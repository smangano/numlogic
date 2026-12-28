import SmallMachine1494SymbolicPower
import SmallMachine1494SymbolicDerivation

/-!
# Deterministic exclusions with single-loop power tests

Only the direct conflict predicate changes. The branch, equality
propagation and clique checks are shared with the splice proof.
-/

namespace SmallMachine1494Symbolic.Power
open SmallMachine1494Lift

def check (step : Nat → Tag → Nat) (dead : Nat) (w : List Tag) (r : Nat) (p : Merge.Proof) : Bool :=
  Merge.edgeCheck (apart step dead w) w r p

def cachedCheck (step : Nat → Tag → Nat) (dead : Nat) (w : List Tag) (r : Nat)
    (p : Merge.Proof) (edges : List Nat) : Bool :=
  Merge.cachedEdgeCheck (apart step dead w) w r p edges

variable {step : Nat → Tag → Nat} {dead k : Nat} {w : List Tag} {r : Nat} {p : Merge.Proof}

theorem check_sound
    (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (ok : check step dead w r p = true) : ¬ PowerColors w k r := by
  rintro ⟨c, rule, powers⟩
  exact Merge.edgeCheck_sound (direct := apart step dead w) rule (fun _ _ => apart_sound filter powers) ok

theorem cachedCheck_sound {edges : List Nat}
    (filter : ∀ {v : List Tag}, LiftDepth k v → v.foldl step 0 ≠ dead)
    (ok : cachedCheck step dead w r p edges = true) : ¬ PowerColors w k r := by
  rintro ⟨c, rule, powers⟩
  exact Merge.cachedEdgeCheck_sound (direct := apart step dead w) rule (fun _ _ => apart_sound filter powers) ok

end SmallMachine1494Symbolic.Power
