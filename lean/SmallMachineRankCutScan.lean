import SmallMachineRankCutWords
import SmallMachineRankSeparation

/-!
# Preserving comparisons while deleting internal columns

The two alignment conventions share the same scan lemma. We only
cut where both tracks still have real digits. As a result we can
reuse the comparator state without tracking the padding protocol.
-/
namespace SmallMachineRank.Cut
open SmallMachineRegular SmallMachineU.EnvelopeLower

variable {q : Nat}

/-- The same order as in Theorem 1, with the number of states and
the alignment exposed. False aligns low bits, true aligns high bits. -/
def Realizes (high : Bool) (D : DFA Bool q) (R : Rel) : Prop :=
  ∀ x y, 0 < x → 0 < y →
    (D.final (scan D D.init (word high x) (word high y)) ↔ R x y)

theorem Realizes.regular {high : Bool} {D : DFA Bool q} {R : Rel}
    (ok : Realizes high D R) : Regular R ∨ RegularHigh R := by
  cases high
  · exact Or.inl ⟨q,D,ok⟩
  · exact Or.inr ⟨q,D,ok⟩

theorem word_length (high : Bool) (x : Nat) : (word high x).length = width x := by
  cases high <;> simp [word,bits_length]

def state (high : Bool) (D : DFA Bool q) (x y k : Nat) : Fin q :=
  scan D D.init ((word high x).take k) ((word high y).take k)

theorem same_scan (high : Bool) (D : DFA Bool q) {x y i j : Nat}
    (hi : 0 < i) (ij : i < j) (hx : j < width x) (hy : j < width y)
    (same : state high D x y i = state high D x y j) :
    scan D D.init (word high (splice high x i j)) (word high (splice high y i j)) =
      scan D D.init (word high x) (word high y) := by
  have matched (k : Nat) (hk : k ≤ j) :
      ((word high x).take k).length = ((word high y).take k).length := by
    rw [List.length_take,List.length_take,word_length,word_length]
    omega
  rw [word_splice high hi ij hx,word_splice high hi ij hy,scan_append _ _ _ _ _ _ (matched i (by omega))]
  unfold state at same
  rw [same,← scan_append _ _ _ _ _ _ (matched j (Nat.le_refl _)),
    List.take_append_drop,List.take_append_drop]

theorem same_comparison {high : Bool} {D : DFA Bool q} {R : Rel}
    (ok : Realizes high D R) {x y i j : Nat}
    (hi : 0 < i) (ij : i < j) (hx : j < width x) (hy : j < width y)
    (same : state high D x y i = state high D x y j) :
    R (splice high x i j) (splice high y i j) ↔ R x y := by
  have pos {z : Nat} (hz : j < width z) : 0 < splice high z i j := by
    apply width_pos.mp
    rw [width_splice high hi ij hz]
    omega
  rw [← ok _ _ (pos hx) (pos hy),same_scan high D hi ij hx hy same]
  exact ok x y (width_pos.mp (by omega)) (width_pos.mp (by omega))

end SmallMachineRank.Cut
