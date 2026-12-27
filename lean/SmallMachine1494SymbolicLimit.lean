import SmallMachine1494SymbolicCutoff
import SmallMachine1494SymbolicGaps

/-!
# What can force the state budget to grow?

There are two clocks. A finite closure test bounds parent word length,
while a record counts a gain of one bit and allows several ticks.
This file does not assume that records eventually stop.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift SmallMachineSlow

theorem Within.mono {h d e x y : Nat} (p : Within h d x y) (le : d ≤ e) :
    Within h e x y := by
  induction p generalizing e with
  | hit h => exact .hit h
  | step h s _ ih =>
    cases e with
    | zero => omega
    | succ e => exact .step h s (ih (by omega))

theorem Record.mono {d e k y : Nat} (p : Record d k y) (le : d ≤ e) :
    Record e k y := by
  induction p with
  | base => exact .base
  | next _ h ih => exact .next ih (h.mono le)

namespace Recognizer

variable {m : Nat} (D : Recognizer m)

/-- Check each accepted parent shorter than n. This does not merely ask
for one chain of length n. The child may be longer than n. -/
def Tests (n : Nat) : Prop :=
  D.accepts [1] ∧ ∀ w, w.length < n → D.accepts w → D.Covered w

theorem Tests.mono {A : Recognizer m} {k n} (t : A.Tests n) (le : k ≤ n) :
    A.Tests k := ⟨t.1, fun w len => t.2 w (Nat.lt_of_lt_of_le len le)⟩

/-- A completely finite test. Parent and child lengths and padding are
all explicit. Completeness uses the live-state loop deletion proof. -/
theorem finite_certificate_iff :
    Certificate D.accepts ↔ D.accepts [1] ∧
      ∀ w : List Tag, w.length < m * 4^m → D.accepts w →
        ∃ (v : List Tag) (d : Nat) (r : Bit), d < 2*(m-1) ∧
          v.length = d + w.length ∧ D.accepts v ∧ initial v r = 0 ∧
          project v r = List.replicate d 0 ++ w := by
  constructor
  · intro c
    refine ⟨c.base, fun w _ hw => ?_⟩
    obtain ⟨v,d,r,hv,h0,eq,lt⟩ := D.bounded_waits c hw
    refine ⟨v,d,r,lt,?_,hv,h0,eq⟩
    have len (u : List Tag) : (project u r).length = u.length := by
      induction u with
      | nil => rfl
      | cons a u ih => rw [project, List.length_cons, ih, List.length_cons]
    rw [← len v, eq, List.length_append, List.length_replicate]
  · rintro ⟨base,test⟩
    apply D.certificate_iff.mpr
    refine ⟨base, fun w lt hw => ?_⟩
    obtain ⟨v,d,r,_,_,hv,h0,eq⟩ := test w lt hw
    exact ⟨v,d,r,hv,h0,eq⟩

/-- A candidate that passes n but fails at some longer word has an
unconditional lower bound on its number of states. -/
theorem passed_then_failed {n} (t : D.Tests n) (bad : ¬ Certificate D.accepts) :
    n < m * 4^m := by
  apply Classical.byContradiction
  intro le
  exact bad (D.certificate_iff.mpr (t.mono (by omega)))

theorem bounded_budget {M n : Nat} (size : m ≤ M) (long : M * 4^M ≤ n) (t : D.Tests n) :
    Certificate D.accepts :=
  D.certificate_iff.mpr (t.mono (Nat.le_trans
    (Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide) size)) long))

/-- Uniform quantifiers, even when a different machine may be chosen
for every test length. The unresolved claim is either side of this iff. -/
theorem unbounded_iff :
    (∀ M : Nat, ∃ n : Nat, ∀ m ≤ M, ∀ A : Recognizer m, ¬ A.Tests n) ↔
      ∀ m, ∀ A : Recognizer m, ¬ Certificate A.accepts := by
  constructor
  · intro h m A c
    obtain ⟨n, no⟩ := h m
    exact no m (Nat.le_refl _) A ⟨c.base, fun w _ => c.closed w⟩
  · intro h M
    exact ⟨M * 4^M, fun m le A t => h m A (A.bounded_budget le (Nat.le_refl _) t)⟩

/-- A finite extinction result yields a state bound for every full
symbolic certificate, even when accepted words can be fictitious. -/
theorem from_extinction {d k : Nat} (stop : ∀ x, ¬ Record d k x)
    (c : Certificate D.accepts) : d < 2 * (m-1) - 1 := by
  obtain ⟨x,hx⟩ := D.records c k
  exact Nat.lt_of_not_ge fun le => stop x (hx.mono le)

/-- This sufficient condition has not been proved for all d. -/
theorem no_regular_of_extinction (stop : ∀ d, ∃ k, ∀ x, ¬ Record d k x) :
    ¬ Certificate D.accepts := by
  intro c
  obtain ⟨_,dead⟩ := stop (2*(m-1)-1)
  exact Nat.lt_irrefl _ (D.from_extinction dead c)

end Recognizer
end SmallMachine1494Symbolic
