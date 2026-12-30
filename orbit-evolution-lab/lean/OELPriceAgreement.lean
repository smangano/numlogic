import OELPrice

/-! Check reweighting on canonical words. A nonempty high suffix can always
end immediately with 1. This determines the required price offset at each
pair of states, even if the empty suffix would require a different offset. -/
namespace OELPrice

def offset (l r : Reader) (a b : Nat) : Int :=
  (price l a 1 : Int) - price r b 1

def Matching (l r : Reader) (pairs : List (Nat × Nat)) : Prop :=
  (0,0) ∈ pairs ∧ price l 0 0 = price r 0 0 ∧ offset l r 0 0 = 0 ∧
  ∀ p ∈ pairs, ∀ d ∈ [0,1],
    (advance l p.1 d, advance r p.2 d) ∈ pairs ∧
    (pay l p.1 d : Int) - pay r p.2 d +
      offset l r (advance l p.1 d) (advance r p.2 d) = offset l r p.1 p.2

instance (l r : Reader) (ps : List (Nat × Nat)) : Decidable (Matching l r ps) := by
  unfold Matching
  infer_instance

theorem Matching.equal {l r : Reader} {ps : List (Nat × Nat)}
    (h : Matching l r ps) (x : Nat) : price l 0 x = price r 0 x := by
  obtain ⟨root, empty, init, edges⟩ := h
  by_cases hx : x = 0
  · subst x; exact empty
  have suffix (y : Nat) (hy : 0 < y) (a b : Nat) (hab : (a,b) ∈ ps) :
      (price l a y : Int) - price r b y = offset l r a b := by
    induction y using Nat.strongRecOn generalizing a b with
    | ind y ih =>
      by_cases he : y = 1
      · subst y; rfl
      obtain ⟨mem, step⟩ := edges (a,b) hab (y%2) (by simp; omega)
      have tail := ih (y/2) (by omega) (by omega) _ _ mem
      rw [price_step l a y hy, price_step r b y hy]
      simp only at tail step
      omega
  have start := suffix x (by omega) 0 0 root
  omega

end OELPrice
