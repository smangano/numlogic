import CollatzCycleComparators

/-! A local bijection between the two ternary input digits and their
sum/difference discrepancies modulo 3. Both full cycle-numerator factors
can therefore be programmed by arbitrary separate streams of discrepancies. -/

namespace CollatzCycleSyndromes

open CollatzCycleWords CollatzCycleComparators

/-- Balanced digits modulo three: low is −1, center is 0 and high is 1. -/
def residue : Digit → Nat
  | .low => 2
  | .center => 0
  | .high => 1

def digit (n : Nat) : Digit :=
  match n%3 with
  | 0 => .center
  | 1 => .high
  | _ => .low

def add (a b : Digit) := digit (residue a + residue b)
def sub (a b : Digit) := add a (flip b)

/-- (u,v) ↦ (u+v,u−v) over the field with three elements. -/
def discrepancies (p : Digit × Digit) : Digit × Digit :=
  (add p.1 p.2, sub p.1 p.2)

/-- Since 1/2 = −1 in this field, the inverse is (−s−d,d−s). -/
def inputs (p : Digit × Digit) : Digit × Digit :=
  (flip (add p.1 p.2), sub p.2 p.1)

theorem decode_encode (p : Digit × Digit) : inputs (discrepancies p) = p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem encode_decode (p : Digit × Digit) : discrepancies (inputs p) = p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

/-- Extension by applying the inverse independently at each position. -/
theorem stream_bijection (s : List (Digit × Digit)) :
    (s.map inputs).map discrepancies = s ∧ (s.map discrepancies).map inputs = s := by
  induction s with
  | nil => simp
  | cons a s ih => simp [encode_decode,decode_encode,ih.1,ih.2]

private theorem pair_tests (p : Digit × Digit) :
    ((inputs p).1 = flip (inputs p).2 ↔ p.1 = .center) ∧
    ((inputs p).1 = (inputs p).2 ↔ p.2 = .center) := by
  obtain ⟨s,d⟩ := p
  cases s <;> cases d <;> decide

def leftInput (s : List (Digit × Digit)) := s.map fun p => (inputs p).1
def rightInput (s : List (Digit × Digit)) := s.map fun p => (inputs p).2

private theorem word_tests (s : List (Digit × Digit)) :
    (leftInput s = (rightInput s).map flip ↔ ∀ p ∈ s, p.1 = .center) ∧
    (leftInput s = rightInput s ↔ ∀ p ∈ s, p.2 = .center) := by
  induction s with
  | nil => simp [leftInput,rightInput]
  | cons a s ih =>
    change ((_ :: leftInput s) = (_ :: rightInput s).map flip ↔ _) ∧
      ((_ :: leftInput s) = (_ :: rightInput s) ↔ _)
    simp only [List.map_cons,List.cons.injEq,List.mem_cons,forall_eq_or_imp]
    rw [(pair_tests a).1, (pair_tests a).2, ih.1, ih.2]
    exact ⟨Iff.rfl,Iff.rfl⟩

/-- Given any two prescribed streams of equal length (paired position by
position), encode them locally into two actual halves. The minus factor sees
only the first stream, and the plus factor only the second. -/
theorem independent_discrepancies (s : List (Digit × Digit)) (nonempty : 0 < s.length) :
    let numerator := offset (word (leftInput s) ++ word (rightInput s))
    ((1024^s.length-243^s.length) ∣ numerator ↔ ∀ p ∈ s, p.1 = .center) ∧
    ((1024^s.length+243^s.length) ∣ numerator ↔ ∀ p ∈ s, p.2 = .center) := by
  obtain ⟨sum,difference⟩ := full_factors (leftInput s) (rightInput s)
    (by simp [leftInput,rightInput]) (by simpa [leftInput] using nonempty)
  have len : (leftInput s).length = s.length := by simp [leftInput]
  rw [len] at sum difference
  exact ⟨sum.trans (word_tests s).1, difference.trans (word_tests s).2⟩

end CollatzCycleSyndromes
