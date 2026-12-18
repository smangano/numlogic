import BooleanTraceMemory
import BooleanBlocks

/-!
# Regeneration after the input wires run out

On inputs made of true wires in pairs, followed by zeros, the exhausted
state starts with three false wires. Beyond these, adding one pair to
the input acts by a fixed cascade of two carry circuits. We track the
wire just above a first discrepancy to prove period doubling for this
cascade. Only indices, lengths and iteration counts are natural numbers.
-/

namespace BooleanMachine.Regeneration

def cascade (x : Bits) := mul .c1 (mul .c0 x)

private def pad (x : Bits) := push false (push false (push false x))

private theorem residual (a : Nat) :
    run (mul .c2) zeros (2*a) = pad (run cascade zeros a) := by
  induction a with
  | zero => funext i; match i with | 0 | 1 | 2 | _+3 => rfl
  | succ a ih =>
    rw [Nat.mul_succ, run_succ_end, run_succ_end, ih, run_succ_end cascade]
    unfold pad cascade
    simp [mul_push, emit, next]

theorem exhausted (a : Nat) :
    run collatz (truePrefix (2*a) zeros) (2*a+3) = run cascade zeros a := by
  rw [run_add, run_truePrefix, residual]
  rfl

/-- At the first disagreement, the two carries leaving the wire
have different flip flags exactly when the incoming cell copies. -/
private theorem cell :
    ∀ (c : Carry) (u v a b : Bool), u ≠ v →
      emit c u ≠ emit c v ∧
      (emit (next c u) a ^^ emit (next c v) b) = ((a ^^ b) ^^ !(u ^^ emit c u)) := by
  intro c
  cases c <;> decide

private theorem transport (c : Carry) {k : Nat} {x y : Bits} (h : FirstDiff k x y) :
    FirstDiff k (mul c x) (mul c y) ∧
    (mul c x (k+1) ^^ mul c y (k+1)) =
      ((x (k+1) ^^ y (k+1)) ^^ !(x k ^^ mul c x k)) := by
  induction k generalizing c x y with
  | zero =>
    have ⟨d,e⟩ := cell c (x 0) (y 0) (x 1) (y 1) h.2
    exact ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _),d⟩,e⟩
  | succ k ih =>
    have ⟨lo,ht⟩ := (sameLow_succ _ _ _).mp h.1
    have ⟨d,e⟩ := ih (next c (x 0)) (x := tail x) (y := tail y) ⟨ht,h.2⟩
    refine ⟨⟨(sameLow_mul_iff _ _ _ _).mpr h.1,?_⟩,?_⟩
    · rw [mul_succ, mul_succ, ← lo]
      exact d.2
    · rw [mul_succ, mul_succ c y, mul_succ c x k, ← lo]
      exact e

private theorem iterate_transport (n : Nat) {k : Nat} {x y : Bits} (h : FirstDiff k x y) :
    FirstDiff k (run cascade x n) (run cascade y n) ∧
    (run cascade x n (k+1) ^^ run cascade y n (k+1)) =
      ((x (k+1) ^^ y (k+1)) ^^ (x k ^^ run cascade x n k)) := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    rw [run_succ_end, run_succ_end cascade y]
    have ⟨h₀,e₀⟩ := transport .c0 ih.1
    have ⟨h₁,e₁⟩ := transport .c1 h₀
    refine ⟨h₁,?_⟩
    unfold cascade at *
    rw [e₁,e₀,ih.2]
    exact (by decide : ∀ a b c d e : Bool, (((a ^^ (b ^^ c)) ^^ !(c ^^ d)) ^^ !(d ^^ e)) =
      (a ^^ (b ^^ e))) _ _ _ _ _

/-- Doubling a return time moves the first discrepancy up exactly one wire. -/
theorem double_firstDiff {n k : Nat} {x : Bits} (h : FirstDiff k x (run cascade x n)) :
    FirstDiff (k+1) x (run cascade x (n+n)) := by
  rw [run_add]
  have ⟨d,e⟩ := iterate_transport n h
  refine ⟨(sameLow_extend _ _ _).mpr ⟨fun i hi => (h.1 i hi).trans (d.1 i hi),?_⟩,?_⟩
  · exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c) _ _ _ h.2 d.2
  · exact (by decide : ∀ a b c u v : Bool, u ≠ v →
      (b ^^ c) = ((a ^^ b) ^^ (u ^^ v)) → a ≠ c) _ _ _ _ _ h.2 e

/-- Any fixed positive stride has an input-independent first discrepancy. -/
theorem stride (p : Nat) (hp : 0 < p) :
    ∃ s, 2^s ≤ p ∧ ∀ x, FirstDiff s x (run cascade x p) := by
  have even (n : Nat) (x : Bits) : run cascade x (n+n) 0 = x 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_add, run_succ_end, ← Nat.add_assoc, run_succ_end]
      change (!!(run cascade x (n+n) 0)) = x 0
      simp [ih]
  induction p using Nat.strongRecOn with
  | ind p ih =>
    let q := p / 2
    by_cases split : p = q+q
    · obtain ⟨s,small,h⟩ := ih q (by omega) (by omega)
      exact ⟨s+1,by rw [Nat.pow_succ]; omega,fun x => split.symm ▸ double_firstDiff (h x)⟩
    · refine ⟨0,by simpa using hp,fun x => ⟨fun i hi => absurd hi (Nat.not_lt_zero _),?_⟩⟩
      rw [show p = q+q+1 by omega, run_succ_end]
      change x 0 ≠ !(run cascade x (q+q) 0)
      simp [even]

private theorem doubled_stride {p s : Nat} (h : ∀ x, FirstDiff s x (run cascade x p))
    (k : Nat) (x : Bits) : FirstDiff (s+k) x (run cascade x (p * 2^k)) := by
  induction k with
  | zero => simpa using h x
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, ← Nat.add_assoc]
    exact double_firstDiff ih

/-- Choose an index in one full period. Adding half the next period
toggles exactly the new decision and leaves all earlier ones unchanged. -/
private theorem choose_index {p s : Nat} (h : ∀ x, FirstDiff s x (run cascade x p))
    (x w : Bits) (k : Nat) :
    ∃ t < 2^k, ∀ i < k, parity (run cascade x (p*t)) (s+i) = w i := by
  induction k with
  | zero => exact ⟨0,by decide,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨t,lt,old⟩ := ih
    rw [Nat.pow_succ, Nat.mul_two]
    by_cases ok : parity (run cascade x (p*t)) (s+k) = w k
    · refine ⟨t,by omega,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | earlier
      · exact ok
      · exact old i earlier
    · refine ⟨t+2^k,by omega,fun i hi => ?_⟩
      rw [Nat.mul_add, run_add]
      have d := (firstDiff_parity_iff _ _ _).mpr
        (doubled_stride h k (run cascade x (p*t)))
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | earlier
      · exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ d.2 ok
      · exact (d.1 _ (Nat.add_lt_add_left earlier s)).symm.trans (old i earlier)

/-- After exhaustion and a fixed delay, every word occurs in every
window of consecutive indices of the given arithmetic progression. -/
theorem progression {p s : Nat} (h : ∀ x, FirstDiff s x (run cascade x p))
    (a k : Nat) (w : Bits) :
    ∃ t < 2^k, let width := 2*(a+p*t)
               SameLow k (parity (run collatz (truePrefix width zeros) (width+3+s))) w := by
  obtain ⟨t,lt,ok⟩ := choose_index h (run cascade zeros a) w k
  refine ⟨t,lt,?_⟩
  dsimp only
  rw [run_add, exhausted, run_add]
  intro i hi
  rw [parity_run]
  exact ok i hi

/-- The width is positive for positive a. All input wires beyond
this width are false, as in truePrefix_finite. -/
theorem all_words (a k : Nat) (w : Bits) :
    ∃ t < 2^k, let width := 2*(a+t)
               SameLow k (parity (run collatz (truePrefix width zeros) (width+3))) w := by
  have h : ∀ x, FirstDiff 0 x (run cascade x 1) := by
    intro x
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _),?_⟩
    change x 0 ≠ !(x 0)
    simp
  simpa only [Nat.one_mul,Nat.add_zero] using progression h a k w

/-- If the summary of an exhausted input is eventually periodic in its
number of true pairs, each recurring summary admits every finite word.
One common waiting time works for all widths and all word lengths. -/
theorem periodic_summary {State : Type} (color : Nat → State) {A p : Nat} (hp : 0 < p)
    (period : ∀ a, A ≤ a → color (a+p) = color a) :
    ∃ s, 2^s ≤ p ∧ ∀ a, A ≤ a → ∀ (k : Nat) (w : Bits),
      ∃ t < 2^k, color (a+p*t) = color a ∧
        let width := 2*(a+p*t)
        SameLow k (parity (run collatz (truePrefix width zeros) (width+3+s))) w := by
  obtain ⟨s,small,h⟩ := stride p hp
  refine ⟨s,small,fun a ha k w => ?_⟩
  obtain ⟨t,lt,word⟩ := progression h a k w
  refine ⟨t,lt,?_,word⟩
  clear lt word
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]

/-- Even an encoder storing a summary without having to emit any
correct output cannot rule out one later word from any recurring state. -/
theorem finite_memory {State : Type} (e : Encoder State) (start : State)
    (finite : ¬ ∃ f : Nat → State, Function.Injective f) :
    ∃ A s, ∀ a, A ≤ a → ∀ (k : Nat) (w : Bits),
      ∃ b ≥ a, e.afterTrue start (2*b) = e.afterTrue start (2*a) ∧
        SameLow k (parity (run collatz (truePrefix (2*b) zeros) (2*b+3+s))) w := by
  let color := fun a => e.afterTrue start (2*a)
  have recur : ∃ a b, a < b ∧ color b = color a := by
    apply Classical.byContradiction
    intro never
    apply finite
    refine ⟨color,fun {a b} eq => ?_⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => never ⟨b,a,h,eq⟩))
      (Nat.le_of_not_gt (fun h => never ⟨a,b,h,eq.symm⟩))
  obtain ⟨A,b,lt,same⟩ := recur
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have add (q : State) (m n : Nat) : e.afterTrue q (m+n) = e.afterTrue (e.afterTrue q m) n := by
    induction m generalizing q with
    | zero => rw [Nat.zero_add]; rfl
    | succ m ih => rw [Nat.succ_add]; exact ih _
  have period (a : Nat) (ha : A ≤ a) : color (a+p) = color a := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
    unfold color at *
    rw [Nat.add_right_comm A d p, Nat.mul_add 2 (A+p), Nat.mul_add 2 A d,
      add, same, ← add]
  obtain ⟨s,_,h⟩ := periodic_summary color (by omega : 0 < p) period
  refine ⟨A,s,fun a ha k w => ?_⟩
  obtain ⟨t,_,eq,word⟩ := h a ha k w
  exact ⟨a+p*t,Nat.le_add_right ..,eq,word⟩

/-- At one fixed delay after exhaustion, the same stored state permits
an arbitrarily long run of either all events or no events. The two
input widths can differ. -/
theorem event_runs {State : Type} (e : Encoder State) (start : State)
    (finite : ¬ ∃ f : Nat → State, Function.Injective f) :
    ∃ A s, ∀ a, A ≤ a → ∀ (k : Nat) (on : Bool),
      ∃ b ≥ a, e.afterTrue start (2*b) = e.afterTrue start (2*a) ∧
        ∀ i < k, bothLit (truePrefix (2*b) zeros) (2*b+3+s+i) = on := by
  obtain ⟨A,s,any⟩ := finite_memory e start finite
  refine ⟨A,s,fun a ha k on => ?_⟩
  obtain ⟨b,ge,same,word⟩ := any a ha (k+1) (fun _ => on)
  refine ⟨b,ge,same,fun i hi => ?_⟩
  have first := word i (by omega)
  have second := word (i+1) (by omega)
  rw [parity_run] at first second
  rw [bothLit_parity, first, Nat.add_assoc, second]
  cases on <;> rfl

end BooleanMachine.Regeneration
