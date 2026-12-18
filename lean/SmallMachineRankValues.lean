import SmallMachineRankCore

/-!
# Two blocks for the synchronous comparison

Every fixed extent bounds the secondary coordinate. Hence the entire
first block fits into a single copy of the natural numbers.
-/

namespace SmallMachineRank

structure Key where
  mixed : Bool
  marker : Nat
  extent : Nat
  nextLit : Nat
  odd : Bool

def Better (a b : Key) : Prop :=
  if a.mixed then (b.mixed = false ∨ b.marker < a.marker)
  else (b.mixed = false ∧ (b.extent < a.extent ∨
    (b.extent = a.extent ∧ (b.nextLit < a.nextLit ∨
      (b.nextLit = a.nextLit ∧ a.odd = true ∧ b.odd = false)))))

-- At extent e the possible values are in [2e², 2e² + 2e + 1].
private def sparseIndex (k : Key) : Nat :=
  2 * (k.extent * k.extent + k.nextLit) + k.odd.toNat

private theorem extent_lt (a b : Key) (ha : a.nextLit ≤ a.extent)
    (lt : a.extent < b.extent) : sparseIndex a < sparseIndex b := by
  have sq : (a.extent + 1) * (a.extent + 1) ≤ b.extent * b.extent :=
    Nat.mul_le_mul lt lt
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at sq
  have bo : a.odd.toNat ≤ 1 := by cases a.odd <;> decide
  unfold sparseIndex
  omega

private theorem sparse_lt_iff (a b : Key) (ha : a.nextLit ≤ a.extent)
    (hb : b.nextLit ≤ b.extent) :
    sparseIndex b < sparseIndex a ↔ b.extent < a.extent ∨
      (b.extent = a.extent ∧ (b.nextLit < a.nextLit ∨
        (b.nextLit = a.nextLit ∧ a.odd = true ∧ b.odd = false))) := by
  rcases Nat.lt_trichotomy b.extent a.extent with lt | eq | gt
  · exact iff_of_true (extent_lt b a hb lt) (Or.inl lt)
  · cases p : a.odd <;> cases q : b.odd <;>
      simp [sparseIndex, eq, p, q] <;> omega
  · exact iff_of_false (Nat.not_lt.mpr (Nat.le_of_lt (extent_lt a b ha gt))) (by omega)

theorem blocks_of_key (f : Nat → Key) (h : ∀ x, (f x).nextLit ≤ (f x).extent) :
    TwoBlocks (fun x y => Better (f x) (f y)) := by
  refine ⟨fun x => (f x).mixed, fun x => if (f x).mixed then (f x).marker
    else sparseIndex (f x), ?_⟩
  intro x y _ _
  cases a : (f x).mixed <;> cases b : (f y).mixed <;>
    simp [Better, a, b, sparse_lt_iff (f x) (f y) (h x) (h y)]

theorem TwoBlocks.trans {R : Rel} (h : TwoBlocks R) : Trans R := by
  obtain ⟨b, i, e⟩ := h
  intro x y z hx hy hz a c
  rw [e x y hx hy] at a
  rw [e y z hy hz] at c
  rw [e x z hx hz]
  rcases a with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases c with ⟨s, t⟩ | ⟨s, t⟩
  · simp [q] at s
  · exact Or.inl ⟨p, s.symm.trans q⟩
  · exact Or.inl ⟨p.trans s, t⟩
  · exact Or.inr ⟨p.trans s, Nat.lt_trans t q⟩

theorem TwoBlocks.wf {R : Rel} (h : TwoBlocks R) : WellFounded (Edge R) := by
  obtain ⟨b, i, e⟩ := h
  have first (n x : Nat) (p : b x = false) (q : i x = n) : Acc (Edge R) x := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      constructor
      intro y edge
      rcases (e x y edge.1 edge.2.1).mp edge.2.2 with ⟨r, _⟩ | ⟨r, l⟩
      · simp [p] at r
      · exact ih (i y) (by omega) y (r.symm.trans p) rfl
  have both (n x : Nat) (q : i x = n) : Acc (Edge R) x := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      constructor
      intro y edge
      rcases (e x y edge.1 edge.2.1).mp edge.2.2 with ⟨_, r⟩ | ⟨_, l⟩
      · exact first _ y r rfl
      · exact ih (i y) (by omega) y rfl
  exact ⟨fun x => both _ x rfl⟩

end SmallMachineRank
