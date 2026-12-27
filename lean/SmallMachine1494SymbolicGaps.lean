import SmallMachine1494SymbolicRecord

/-!
# Regular lift certificates force uniformly bounded first-record gaps

A lift can leave some initial waits on the child as well as introducing
waits on the projected parent. Bounding only the newly introduced waits
would not control the gaps. Carry a normalized record word together with
a witness that some zero-padded version is accepted. Shorten the next
child against the total projected padding, then normalize it afresh.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

/-- A specified path segment, below h until its last vertex. -/
private def First (h x : Nat) (w : List Tag) (y : Nat) : Prop :=
  match w with
  | [] => x = y ∧ h ≤ y
  | t :: ts => x < h ∧ low x = parity t ∧ First h (g (state (choice t)) x) ts y

private theorem within_of_first {h x y D : Nat} {w : List Tag}
    (p : First h x w y) (len : w.length ≤ D) : Within h D x y := by
  induction w generalizing x D with
  | nil =>
    rw [First] at p
    rw [p.1]
    exact .hit p.2
  | cons a w ih =>
    rw [First] at p
    rw [List.length_cons] at len
    cases D with
    | zero => omega
    | succ d => exact .step p.1 (admissible _ _) (ih p.2.2 (by omega))

private theorem project_length (v : List Tag) (r : Bit) :
    (project v r).length = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [project, List.length_cons, ih, List.length_cons]

/-- Carrying one extra low bit doubles a threshold without moving the
first tick that crosses it. -/
private theorem first_lifted {h x y : Nat} {v : List Tag} {r : Bit}
    (p : First h x (project v r) y) :
    First (h*2) (2*x + (initial v r).val) v (2*y + r.val) := by
  induction v generalizing x with
  | nil =>
    rw [project, First] at p
    rw [First, initial, p.1]
    exact ⟨rfl, by omega⟩
  | cons t ts ih =>
    rw [project, First] at p
    let z := g (state (choice (projectTag t (initial ts r)))) x
    have single : Path x (project [t] (initial ts r)) z := ⟨p.2.1, rfl⟩
    have lifted := lift_path single
    rw [Path, Path] at lifted
    rw [First, initial]
    refine ⟨by omega, lifted.1, ?_⟩
    rw [initial] at lifted
    rw [lifted.2]
    exact ih p.2.2

/-- Before the first crossing of 2, the path must leave zero at some
point. Delete its initial zero steps and keep that first step to 1. -/
private theorem first_positive {y : Nat} {v : List Tag} (p : First 2 0 v y) :
    ∃ b u, v = List.replicate b 0 ++ (1 :: u) ∧ First 2 1 u y := by
  induction v with
  | nil =>
    rw [First] at p
    omega
  | cons t ts ih =>
    rw [First] at p
    have alt : t = 0 ∨ t = 1 :=
      (by decide +kernel : ∀ a : Tag, low 0 = parity a → a = 0 ∨ a = 1) _ p.2.1
    rcases alt with rfl | rfl
    · have rest := p.2.2
      rw [show g (state (choice 0)) 0 = 0 by decide +kernel] at rest
      obtain ⟨b, u, eq, h⟩ := ih rest
      exact ⟨b+1, u, by rw [List.replicate_succ, List.cons_append, eq], h⟩
    · have rest := p.2.2
      rw [show g (state (choice 1)) 0 = 1 by decide +kernel] at rest
      exact ⟨0, ts, rfl, rest⟩

private theorem first_one (d : Nat) : First 1 0 (List.replicate d 0 ++ [1]) 1 := by
  induction d with
  | zero =>
    change First 1 0 [1] 1
    rw [First, First]
    exact ⟨by decide, rfl, by decide +kernel, by decide⟩
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, First,
      show g (state (choice 0)) 0 = 0 by decide +kernel]
    exact ⟨by decide, rfl, ih⟩

/-- The normalized word starts at the immediate departure from 0.
Keep its decomposition into successive first crossings for the next lift. -/
private inductive Chain (D : Nat) : Nat → List Tag → Nat → Prop
  | base : Chain D 0 [1] 1
  | next {k x y w u} : Chain D k w x → First (2^(k+1)) x u y → u.length ≤ D →
      Chain D (k+1) (w ++ u) y

private theorem chain_record {D k y : Nat} {w : List Tag} (p : Chain D k w y) :
    Record D k y := by
  induction p with
  | base => exact .base
  | next _ h len ih => exact .next ih (within_of_first h len)

/-- The first record gap of a normalized child costs at most d ticks.
Every later gap inherits its timing from the parent. -/
private theorem extend_chain {D k y d : Nat} {w v : List Tag} {r : Bit}
    (p : Chain D k w y) (bd : d ≤ D)
    (zero : initial v r = 0) (eq : project v r = List.replicate d 0 ++ w) :
    ∃ b u, v = List.replicate b 0 ++ u ∧ Chain D (k+1) u (2*y + r.val) := by
  induction p generalizing v r with
  | base =>
    have first := first_one d
    rw [← eq] at first
    have raised := first_lifted first
    rw [zero] at raised
    obtain ⟨b, u, split, h⟩ := first_positive raised
    have len := congrArg List.length eq
    rw [project_length, split] at len
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at len
    exact ⟨b, 1 :: u, split, .next .base h (by omega)⟩
  | @next k x y w u _ first len ih =>
    rw [← List.append_assoc] at eq
    obtain ⟨s, t, rfl, hs, ht⟩ := project_split eq
    rw [initial_append] at zero
    obtain ⟨b, a, rfl, old⟩ := ih zero hs
    rw [← ht] at first
    have raised := first_lifted first
    rw [← Nat.pow_succ] at raised
    have same := congrArg List.length ht
    rw [project_length] at same
    exact ⟨b, a ++ t, List.append_assoc _ _ _, .next old raised (same ▸ len)⟩

namespace Recognizer

variable {m : Nat} (A : Recognizer m)

private theorem chains (c : Certificate A.accepts) {B : Nat} (loops : A.LoopsAt B) (k : Nat) :
    ∃ b w y, A.accepts (List.replicate b 0 ++ w) ∧ Chain (B-1) k w y := by
  induction k with
  | zero => exact ⟨0, [1], 1, c.base, .base⟩
  | succ k ih =>
    obtain ⟨b, w, y, hw, p⟩ := ih
    obtain ⟨v, d, r, hv, h0, proj⟩ := c.closed _ hw
    -- Include the parent's old padding in the amount we shorten.
    rw [← List.append_assoc, List.replicate_append_replicate] at proj
    obtain ⟨s, n, hs, zero, eq, bound⟩ := A.shorten_of_loops w loops hv h0 proj
    obtain ⟨a, u, rfl, next⟩ := extend_chain p (by omega) zero eq
    exact ⟨a, u, _, hs, next⟩

/-- Any threshold for repeated state-bit pairs in projected padding
gives a strict bound on the record gaps available at every depth. -/
theorem records_of_loops (c : Certificate A.accepts) {B : Nat} (loops : A.LoopsAt B) (k : Nat) :
    ∃ x, Record (B-1) k x := by
  obtain ⟨_, _, x, _, p⟩ := A.chains c loops k
  exact ⟨x, chain_record p⟩

/-- For each depth the certificate supplies a first-arrival path with
every gap bounded by twice the number of available live states minus one.
The paths at different depths need not extend each other in time. -/
theorem records (c : Certificate A.accepts) (k : Nat) :
    ∃ x, Record (2*(m-1)-1) k x :=
  A.records_of_loops c (A.pair_loops c) k

end Recognizer
end SmallMachine1494Symbolic
