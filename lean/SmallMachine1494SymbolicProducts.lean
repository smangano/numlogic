import SmallMachine1494SymbolicRepeat

/-!
# A bounded language cannot certify repeated lifts of 1494

A bounded language is contained in u₁* ⋯ uᵣ* for fixed words uᵢ.
At a given starting row each star either allows only finitely many
exponents or already returns after one copy. Hence there are finitely
many possible intermediate rows at each cut of the product.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

/-- Membership in the ordered product of stars of the given words.
Zero copies and empty blocks are both allowed. -/
def InStarProduct : List (List Tag) → List Tag → Prop
  | [], w => w = []
  | u :: us, w => ∃ k v, w = (List.replicate k u).flatten ++ v ∧ InStarProduct us v

private theorem finite_bounds (P : Nat → Nat → Prop)
    (h : ∀ i, ∃ b, ∀ z, P i z → z ≤ b) (n : Nat) :
    ∃ b, ∀ i < n, ∀ z, P i z → z ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b, before⟩ := ih
    obtain ⟨c, last⟩ := h n
    refine ⟨max b c, ?_⟩
    intro i hi z p
    by_cases eq : i = n
    · subst i
      exact Nat.le_trans (last z p) (Nat.le_max_right _ _)
    exact Nat.le_trans (before i (by omega) z p) (Nat.le_max_left _ _)

/-- Unbounded repetition counts are harmless since a repeated label
block that can run arbitrarily often is a loop at its starting row. -/
theorem star_endpoints_bounded (u : List Tag) (x : Nat) :
    ∃ b, ∀ k z, Path x (List.replicate k u).flatten z → z ≤ b := by
  by_cases many : ∀ n : Nat, ∃ k ≥ n, ∃ z, Path x (List.replicate k u).flatten z
  · have loop := repeat_return many
    have loops (k : Nat) : Path x (List.replicate k u).flatten x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons]
        exact Path.append_iff.mpr ⟨x, loop, ih⟩
    exact ⟨x, fun k _ p => Nat.le_of_eq (p.unique (loops k))⟩
  obtain ⟨n, stop⟩ := Classical.not_forall.mp many
  have one (k : Nat) : ∃ b, ∀ z, Path x (List.replicate k u).flatten z → z ≤ b := by
    by_cases ok : ∃ y, Path x (List.replicate k u).flatten y
    · obtain ⟨y, q⟩ := ok
      exact ⟨y, fun _ p => Nat.le_of_eq (p.unique q)⟩
    exact ⟨0, fun z p => False.elim (ok ⟨z, p⟩)⟩
  obtain ⟨b, bound⟩ := finite_bounds (fun k z => Path x (List.replicate k u).flatten z) one n
  refine ⟨b, fun k z p => bound k ?_ z p⟩
  exact Nat.lt_of_not_ge fun ge => stop ⟨k, ge, z, p⟩

/-- Uniform in all exponents, with a bound depending on the product
and the fixed integer start. No regularity of a sublanguage is needed. -/
theorem product_endpoints_bounded (us : List (List Tag)) (x : Nat) :
    ∃ b, ∀ w z, InStarProduct us w → Path x w z → z ≤ b := by
  induction us generalizing x with
  | nil =>
    refine ⟨x, ?_⟩
    intro w z mem p
    rw [InStarProduct] at mem
    rw [mem, Path] at p
    exact Nat.le_of_eq p.symm
  | cons u us ih =>
    obtain ⟨a, first⟩ := star_endpoints_bounded u x
    let P (y z : Nat) := ∃ v, InStarProduct us v ∧ Path y v z
    have each (y : Nat) : ∃ b, ∀ z, P y z → z ≤ b := by
      obtain ⟨b, rest⟩ := ih y
      exact ⟨b, fun z ⟨v, mem, p⟩ => rest v z mem p⟩
    obtain ⟨b, bound⟩ := finite_bounds P each (a + 1)
    refine ⟨b, ?_⟩
    intro w z mem p
    rw [InStarProduct] at mem
    obtain ⟨k, v, rfl, tail⟩ := mem
    obtain ⟨y, left, right⟩ := Path.append_iff.mp p
    exact bound y (Nat.lt_succ_of_le (first k y left)) z ⟨v, tail, right⟩

/-- It suffices to bound the genuine words. A certificate can also
contain fictitious words, but they cannot supply its large endpoints. -/
theorem no_certificate_of_genuine_product {L : List Tag → Prop} (us : List (List Tag))
    (sub : ∀ w z, L w → Path 0 w z → InStarProduct us w) : ¬ Certificate L := by
  intro c
  obtain ⟨b, bound⟩ := product_endpoints_bounded us 0
  obtain ⟨w, z, mem, p, high⟩ := c.large b
  exact Nat.not_le_of_lt Nat.lt_two_pow_self
    (Nat.le_trans high (bound w z (sub w z mem p) p))

theorem no_certificate_of_star_product {L : List Tag → Prop} (us : List (List Tag))
    (sub : ∀ w, L w → InStarProduct us w) : ¬ Certificate L :=
  no_certificate_of_genuine_product us fun w _ h _ => sub w h

end SmallMachine1494Symbolic
