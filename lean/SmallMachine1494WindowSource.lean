import SmallMachine1494Propagation
import SmallMachine1494Resolution

/-!
# Local clauses for the finite spreading bounds on 1494

A box observes ticks 0 through 2k around a flip at tick k. Row indices
increase downwards. Each pair of neighboring rows may use its own window
of k ticks. Only flips visible in the box are constrained.
-/

namespace SmallMachine1494Window
open SmallMachine1494Propagation (Rule)
open SmallMachine1494Resolution

abbrev Track := Nat → Nat → Bool

/-- Row 0 agrees, row 1 has a birth, and rows 2 through n+1 supply n
further steps of the bit rule. The last row needs no continuation. -/
structure Box (k n : Nat) (a b : Track) : Prop where
  agree : ∀ t ≤ 2*k, a 0 t = b 0 t
  birth : a 1 k ≠ b 1 k
  orient : a 1 k = true
  left : ∀ i < n, ∀ t < 2*k,
    Rule (a i t) (a (i+1) t) (a (i+2) t) (a (i+1) (t+1)) (a (i+2) (t+1))
  right : ∀ i < n, ∀ t < 2*k,
    Rule (b i t) (b (i+1) t) (b (i+2) t) (b (i+1) (t+1)) (b (i+2) (t+1))
  narrow : ∀ i ≤ n, ∀ t s, t+k ≤ s → s ≤ 2*k →
    (a i t ≠ b i t ∨ a (i+1) t ≠ b (i+1) t) →
    ¬(a i s ≠ b i s ∨ a (i+1) s ≠ b (i+1) s)

/-- The three channels encode the two bits and their difference. -/
private def atom (i t ch : Nat) : Nat := 32*i + 4*t + ch

private def trivialClause : Clause := join (lit 0 true) (lit 0 false)

private def guarded (p : Prop) [Decidable p] (c : Clause) : Clause :=
  if p then c else trivialClause

private def xorClause (i t : Nat) (x y : Bool) : Clause :=
  join (lit (atom i t 0) (!x)) (join (lit (atom i t 1) (!y))
    (lit (atom i t 2) (x ^^ y)))

private def ruleClause (i t ch : Nat) (u w u' w' : Bool) : Clause :=
  join (lit (atom i t ch) (u' ^^ (w' && (u || w))))
    (join (lit (atom (i+1) t ch) (!u)) (join (lit (atom (i+2) t ch) (!w))
      (join (lit (atom (i+1) (t+1) ch) (!u')) (lit (atom (i+2) (t+1) ch) (!w')))))

/-- Low to high, a code holds the operation (3 bits), row (4 bits),
tick (3 bits), then the parameters of the operation. Out-of-range
premises give a tautology. Codes need only cover the clauses used. -/
def source (k n code : Nat) : Clause :=
  let i := code / 8 % 16
  let t := code / 128 % 8
  let arg := code / 1024
  match code % 8 with
  | 0 => guarded (t ≤ 2*k) (lit (atom 0 t 2) false)
  | 1 => lit (atom 1 k 2) true
  | 2 => lit (atom 1 k 0) true
  | 3 => xorClause i t (arg.testBit 0) (arg.testBit 1)
  | 4 =>
    let s := arg / 4
    guarded (i ≤ n ∧ t+k ≤ s ∧ s ≤ 2*k)
      (join (lit (atom (i + arg%2) t 2) false) (lit (atom (i + arg/2%2) s 2) false))
  | 5 => guarded (i < n ∧ t < 2*k)
      (ruleClause i t (arg%2) (arg.testBit 1) (arg.testBit 2) (arg.testBit 3) (arg.testBit 4))
  | _ => trivialClause

private def track (a b : Track) (ch : Nat) : Track := if ch = 0 then a else b

private def assign (a b : Track) (j : Nat) : Bool :=
  let i := j / 32
  let t := j / 4 % 8
  if j % 4 = 2 then a i t ^^ b i t else track a b (j % 4) i t

variable {k n : Nat} {a b : Track}

private theorem read_bit (a b : Track) {ch : Nat} (hc : ch < 2) (i t : Nat) (ht : t < 8) :
    assign a b (atom i t ch) = track a b ch i t := by
  unfold assign atom
  rw [show (32*i + 4*t + ch) / 32 = i by omega,
      show (32*i + 4*t + ch) / 4 % 8 = t by omega,
      show (32*i + 4*t + ch) % 4 = ch by omega]
  exact if_neg (by omega)

private theorem read_diff (a b : Track) (i t : Nat) (ht : t < 8) :
    assign a b (atom i t 2) = (a i t ^^ b i t) := by
  unfold assign atom
  rw [show (32*i + 4*t + 2) / 32 = i by omega,
      show (32*i + 4*t + 2) / 4 % 8 = t by omega,
      show (32*i + 4*t + 2) % 4 = 2 by omega]
  rfl

private theorem holds_trivial (f : Nat → Bool) : Holds f trivialClause := by
  simp only [trivialClause, holds_join, holds_lit]
  cases f 0 <;> simp

private theorem holds_guarded {p : Prop} [Decidable p] {f : Nat → Bool} {c : Clause}
    (h : p → Holds f c) : Holds f (guarded p c) := by
  unfold guarded
  split
  · exact h ‹p›
  · exact holds_trivial f

private theorem holds_xor (a b : Track) (i t : Nat) (ht : t < 8) (x y : Bool) :
    Holds (assign a b) (xorClause i t x y) := by
  simp only [xorClause, holds_join, holds_lit, read_bit a b (show 0 < 2 by decide) i t ht,
    read_bit a b (show 1 < 2 by decide) i t ht, read_diff a b i t ht, Bool.eq_not]
  change a i t ≠ x ∨ b i t ≠ y ∨ (a i t ^^ b i t) = (x ^^ y)
  by_cases hx : a i t = x
  · by_cases hy : b i t = y
    · exact Or.inr (Or.inr (by rw [hx,hy]))
    · exact Or.inr (Or.inl hy)
  · exact Or.inl hx

private theorem holds_rule (box : Box k n a b) (hk : k ≤ 3)
    (i t ch : Nat) (hi : i < n) (ht : t < 2*k) (hc : ch < 2)
    (u w u' w' : Bool) : Holds (assign a b) (ruleClause i t ch u w u' w') := by
  have rule : Rule (track a b ch i t) (track a b ch (i+1) t) (track a b ch (i+2) t)
      (track a b ch (i+1) (t+1)) (track a b ch (i+2) (t+1)) := by
    unfold track
    split
    · exact box.left i hi t ht
    · exact box.right i hi t ht
  simp (disch := omega) only [ruleClause, holds_join, holds_lit, read_bit a b hc, Bool.eq_not]
  have table : ∀ v r s r' s' x y x' y' : Bool, Rule v r s r' s' →
      v = (x' ^^ (y' && (x || y))) ∨ r ≠ x ∨ s ≠ y ∨ r' ≠ x' ∨ s' ≠ y' := by
    decide +kernel
  exact table _ _ _ _ _ _ _ _ _ rule

private theorem either_row {i t p : Nat} (hp : p < 2) (diff : a (i+p) t ≠ b (i+p) t) :
    a i t ≠ b i t ∨ a (i+1) t ≠ b (i+1) t := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact Or.inl diff
  · exact Or.inr diff

private theorem holds_narrow (box : Box k n a b) (hk : k ≤ 3) (i t s p q : Nat)
    (hi : i ≤ n) (gap : t+k ≤ s) (hs : s ≤ 2*k) (hp : p < 2) (hq : q < 2) :
    Holds (assign a b) (join (lit (atom (i+p) t 2) false) (lit (atom (i+q) s 2) false)) := by
  simp (disch := omega) [read_diff]
  by_cases h : a (i+p) t = b (i+p) t
  · exact Or.inl h
  · exact Or.inr (Decidable.byContradiction fun j =>
      box.narrow i hi t s gap hs (either_row hp h) (either_row hq j))

/-- A box gives a single satisfying assignment for all source clauses.
In particular a refutation may use any subset or repeat any clause. -/
theorem source_sound (hk : k ≤ 3) (box : Box k n a b) :
    ∃ f : Nat → Bool, ∀ code, Holds f (source k n code) := by
  refine ⟨assign a b, fun code => ?_⟩
  unfold source
  dsimp only
  have ht : code / 128 % 8 < 8 := Nat.mod_lt _ (by decide)
  have hch : code / 1024 % 2 < 2 := Nat.mod_lt _ (by decide)
  split
  · apply holds_guarded
    intro h
    simp [read_diff _ _ _ _ ht, box.agree _ h]
  · simpa [read_diff _ _ _ _ (show k < 8 by omega)] using box.birth
  · rw [holds_lit, read_bit _ _ (by decide) _ _ (by omega)]
    exact box.orient
  · exact holds_xor a b _ _ ht _ _
  · apply holds_guarded
    rintro ⟨hi, gap, hs⟩
    exact holds_narrow box hk _ _ _ _ _ hi gap hs hch (Nat.mod_lt _ (by decide))
  · apply holds_guarded
    rintro ⟨hi, h⟩
    exact holds_rule box hk _ _ _ hi h hch _ _ _ _
  · exact holds_trivial _

end SmallMachine1494Window
