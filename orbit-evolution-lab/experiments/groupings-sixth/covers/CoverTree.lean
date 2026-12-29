import FastScan

/-!
# Search a layer of leading prefixes

Only the soundness of lookup is needed. A bad order in the generated
tree might miss a match, but every positive match still supplies a
prefix from the ordinary list used by Prefix.excludes.
-/

namespace Sixth1494.Covers
open SmallMachine1494Top Guarded1494

inductive Tree
  | e
  | b (p : Nat) (left right : Tree)

def Tree.entries : Tree → List Nat
  | .e => []
  | .b p l r => p :: (l.entries ++ r.entries)

def Tree.hit (y : Nat) : Tree → Bool
  | .e => false
  | .b p l r =>
    if y / 2^(width y - width p) == p then true
    else if y * 2^width p < p * 2^width y then l.hit y
    else r.hit y

private theorem Tree.sound (y : Nat) (t : Tree) (h : t.hit y = true) :
    Prefix.covered t.entries y = true := by
  induction t with
  | e => contradiction
  | b p l r il ir =>
    simp only [Prefix.covered, Tree.entries, List.any_cons, List.any_append,
      Bool.or_eq_true] at il ir ⊢
    rw [Tree.hit] at h
    split at h
    · exact .inl (by assumption)
    · split at h
      · exact .inr (.inl (il h))
      · exact .inr (.inr (ir h))

def test (i : Int) (a b : Tree) : Bool :=
  a.entries.all fun p => decide (2 ≤ width p) && (List.finRange 3).all fun q =>
    let y := quick q p
    ((width y : Int) - width p - 1 != i) || b.hit y

theorem sound {i : Int} {a b : Tree} (h : test i a b = true) :
    Prefix.layer i a.entries b.entries = true := by
  simp only [Prefix.layer, test, ← quick_eq, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  intro p hp
  obtain ⟨big,next⟩ := h p hp
  exact ⟨big, fun q hq => (next q hq).imp_right (Tree.sound _ _)⟩

theorem cons {i : Int} {w : List Int} {xs : List Nat} {ys : List (List Nat)}
    (h : Prefix.layer i xs (Prefix.front ys) = true)
    (tail : Prefix.valid w ys = true) : Prefix.valid (i :: w) (xs :: ys) = true := by
  rw [Prefix.valid, h, tail]
  rfl

end Sixth1494.Covers
