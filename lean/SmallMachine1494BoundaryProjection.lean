import SmallMachine1494BoundaryRanks
import SmallMachine1494BoundaryLayers
import SmallMachine1494BoundaryFork
import SmallMachine1494BoundaryReplay

/-!
# The moving k-bit cut of 1494

A signature contains the phase, the current k-bit block, the scanner state
entering it, and the following k-bit block. The first k-1 bits of the latter
are determined. We prove that coherent walks give the actual blocks and
that lifting a walk by one bit implements the predecessor operation used
by SmallMachine1494BoundaryCover.cpp. No finite graph is computed here.
-/

namespace SmallMachine1494BoundaryProjection
open SmallMachineSlow (low State)
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryRanks
open SmallMachine1494BoundaryLocal

abbrev Signature := Nat × Nat × State × Nat

def view (p k : Nat) (c : Column) (t : Nat) : Signature :=
  (t%p, block k c t, (c t).1, block k c (t+1))

/-- Each edge can end in a different top cell. Consistency on consecutive
edges alone recovers the whole block at every tick. -/
theorem realize {k : Nat} {z : Nat → Nat} {c : Column}
    (walk : ∀ t, ∃ a, Edge k a (z t) (z (t+1)) (c t)) :
    ∀ t, z t = block k c t := by
  induction k generalizing z c with
  | zero =>
    intro t
    obtain ⟨a,e⟩ := walk t
    exact e.1
  | succ k ih =>
    have first (t : Nat) : low (z t) = decode (c t) := by
      obtain ⟨a,e⟩ := walk t
      exact e.1
    have tail : ∀ t, ∃ a, Edge k a (z t / 2) (z (t+1) / 2) (up c t) := by
      intro t
      obtain ⟨a,e⟩ := walk t
      rw [Edge,first t,first (t+1)] at e
      exact ⟨a,e.2⟩
    intro t
    rw [block,below,← ih (z := fun i => z i / 2) tail t,← first t]
    exact (Nat.mod_add_div _ _).symm

/-- The higher edge must be allowed. Its state and blocks are obtained
from the (k+1)-bit edge by processing one bit and dividing by two. -/
def Lift (p k : Nat) (S : Signature → Prop) (t v w : Nat) (r : Cell) : Prop :=
  (∃ a, Edge (k+1) a v w r) ∧ S (t%p, v/2, M.next r.1 (low v), w/2)

theorem pull_iff (p k : Nat) (S : Signature → Prop) (c : Column) :
    Accept (view p k) S (up c) ↔
    ∃ z : Nat → Nat, ∀ t, Lift p k S t (z t) (z (t+1)) (c t) := by
  constructor
  · intro h
    refine ⟨block (k+1) c, fun t => ⟨⟨_,block_edge _ _ _⟩,?_⟩⟩
    rw [block,block,below_div,below_div,below_low]
    exact h t
  · rintro ⟨z,walk⟩ t
    have eq := realize (k := k+1) (z := z) (c := c) (fun i => (walk i).1)
    have s := (walk t).2
    rw [eq t,eq (t+1),block,block,below_div,below_div,below_low] at s
    exact s

theorem trunc (k : Nat) (c : Column) (t : Nat) :
    block (k+1) c t % 2^k = block k c t := by
  induction k generalizing c with
  | zero => exact Nat.mod_one _
  | succ k ih =>
    have decomp : block (k+1) (up c) t = block k (up c) t +
        2^k * (block (k+1) (up c) t / 2^k) := by
      rw [← ih, Nat.mod_add_div]
    have lt := block_lt (k+1) c t
    rw [block,below,decomp,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,
      ← Nat.pow_succ',Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt lt

def forget (k : Nat) (s : Signature) : Signature :=
  (s.1, s.2.1 % 2^k, s.2.2.1, s.2.2.2 % 2^k)

theorem project (p k : Nat) (c : Column) (t : Nat) :
    forget k (view p (k+1) c t) = view p k c t := by
  simp only [forget,view,trunc]

theorem refine {b : Column} {p d k l : Nat} (le : k ≤ l)
    (h : ∃ S, Invariant b (Accept (view p k) S) d) :
    ∃ S, Invariant b (Accept (view p l) S) d := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨S,I⟩ := ih
    exact ⟨_,refine_observation _ (project p _) I⟩

/-- The graph starts with the actual upper integers, truncated to k bits. -/
theorem block_high (k x h t : Nat) : block k (column x h) t = high x h t % 2^k := by
  induction k generalizing h with
  | zero => exact (Nat.mod_one _).symm
  | succ k ih =>
    rw [block,below,decode_column,← column_succ,ih]
    have high_succ : high x (h+1) t = high x h t / 2 := by
      rw [high,high,Nat.pow_succ,Nat.div_div_eq_div_mul]
    rw [high_succ,Nat.pow_succ',Nat.mod_mul]
    rfl

theorem block_local {k t : Nat} {u v : Column}
    (same : ∀ i < k, u (t+i) = v (t+i)) : block k u t = block k v t := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [block,block,below,below,show u t = v t from same 0 (by omega)]
    have h : block k (up u) t = block k (up v) t := by
      apply ih
      intro i hi
      rw [up,up,same i (by omega),Nat.add_assoc,same (i+1) (by omega)]
    rw [h]

open SmallMachine1494BoundaryWitness (B)
open SmallMachine1494BoundaryFork (no_window)
open SmallMachine1494BoundaryLayers (Layered layer)

/-- Fully kernel-checked lower bound for a stationary test. A block of
k bits and its successor require only k+1 successive cells. -/
theorem no_small {p k : Nat} (hk : k ≤ 16) :
    ¬ ∃ S, Invariant B (Accept (view p k) S) 48 := by
  apply no_window (k := k+1) _ (by omega)
  intro u v _ _ _ _ t same
  have x : block k u t = block k v t := block_local fun i hi => same i (by omega)
  have y : block k u (t+1) = block k v (t+1) := by
    apply block_local
    intro i hi
    rw [Nat.add_assoc,same (1+i) (by omega)]
  rw [view,view,x,y,show u t = v t from same 0 (by omega)]

theorem layered_refine {b : Column} {p d k l : Nat} (le : k ≤ l)
    (h : ∃ S, Layered (view p k) b S d) :
    ∃ S, Layered (view p l) b S d := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨S,I⟩ := ih
    exact ⟨_,SmallMachine1494BoundaryLayers.refine_observation
      (fun _ => forget _) (fun _ => project p _) I⟩

open SmallMachine1494BoundaryReplay (read splice splice_cyclic splice_legal splice_bad)

/-- The remaining premise is the finite graph membership tested by
SmallMachine1494BoundaryCheck.cpp. Lean does not assume it as an axiom. -/
def WalkAt96 : Prop :=
  Accept (view 24 20) (layer (view 24 20) B 96) (read splice)

theorem if_walk_no_layers (walk : WalkAt96) {k : Nat} (hk : k ≤ 20) :
    ¬ ∃ S, Layered (view 24 k) B S 48 := by
  intro h
  exact SmallMachine1494BoundaryLayers.obstruction
    splice_cyclic splice_legal splice_bad walk (layered_refine hk h)

theorem if_walk_no_plain (walk : WalkAt96) {k : Nat} (hk : k ≤ 20) :
    ¬ ∃ S, Invariant B (Accept (view 24 k) S) 48 := by
  rintro ⟨_,I⟩
  exact if_walk_no_layers walk hk ⟨_,SmallMachine1494BoundaryLayers.of_plain I⟩

end SmallMachine1494BoundaryProjection
