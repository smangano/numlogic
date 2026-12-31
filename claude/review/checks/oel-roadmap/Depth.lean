/-! Review of PR 162 (D2.21). Abstract proof, Lean core only.
The local laws, `wait`, and a bound on how often the supplied map W can be
peeled off along an orbit force every orbit into the return set. That bound
is also necessary whenever orbits are finite, and it cannot be dropped. -/
namespace Depth

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => iter f n (f x)

theorem iter_add {α} (f : α → α) (m n : Nat) (x : α) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; exact ih (f x)

theorem iter_comm {α} {f g : α → α} (h : ∀ x, f (g x) = g (f x)) (n : Nat) (x : α) :
    iter f n (g x) = g (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [iter]; rw [h, ih]

/-- An orbit of x reaches a value fixed by four ticks. -/
def Returns {α} (F : α → α) (x : α) : Prop := ∃ t, iter F 4 (iter F t x) = iter F t x

theorem Returns.back {α} {F : α → α} {x : α} (t : Nat) (h : Returns F (iter F t x)) : Returns F x := by
  obtain ⟨s, hs⟩ := h
  exact ⟨t+s, by rw [iter_add]; exact hs⟩

theorem Returns.lift {α} {F G : α → α} (c : ∀ x, F (G x) = G (F x)) {x : α}
    (h : Returns F x) : Returns F (G x) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [iter_comm c, iter_comm c, hs]⟩

section
variable {α : Type} (F V W : α → α) (D : α → Nat) (small : α → Prop)

/-- W can be peeled off at most K times anywhere on the orbit of x. -/
def DepthBound (x : α) : Prop := ∃ K, ∀ t k y, iter F t x = iter W k y → k ≤ K

theorem all_return (cV : ∀ x, F (V x) = V (F x)) (cW : ∀ x, F (W x) = W (F x))
    (dF : ∀ x, D (F x) ≤ D x) (dV : ∀ x, D (V x) = D x + 1) (dW : ∀ x, D (W x) = D x)
    (base : ∀ x, small x → Returns F x)
    (wait : ∀ x, ∃ t, small (iter F t x) ∨ (∃ y, iter F t x = V y) ∨ ∃ y, iter F t x = W y)
    (bound : ∀ x, DepthBound F W x) (x : α) : Returns F x := by
  have dIter : ∀ t x, D (iter F t x) ≤ D x := by
    intro t; induction t with
    | zero => intro x; exact Nat.le_refl _
    | succ t ih => intro x; exact Nat.le_trans (ih _) (dF x)
  have dWk : ∀ k x, D (iter W k x) = D x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; simp only [iter]; rw [ih, dW]
  have cWk : ∀ k x, F (iter W k x) = iter W k (F x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; simp only [iter]; rw [ih, cW]
  -- For fixed charge, the budget K - k falls whenever another W appears.
  suffices H : ∀ n b x K k t y, D x ≤ n → K - k ≤ b → (∀ t k y, iter F t x = iter W k y → k ≤ K) →
      iter F t x = iter W k y → Returns F y by
    obtain ⟨K, hK⟩ := bound x
    exact H (D x) K x K 0 0 x (Nat.le_refl _) (by omega) hK rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihD =>
  intro b
  induction b with
  | zero | succ b ihb =>
    intro x K k t y hD hb hK he
    have dy : D y ≤ n := by have := dIter t x; rw [he, dWk] at this; omega
    obtain ⟨s, h⟩ := wait y
    refine Returns.back s ?_
    rcases h with h | ⟨z, h⟩ | ⟨z, h⟩
    · exact base _ h
    · have dz := dIter s y
      rw [h, dV] at dz
      rw [h]
      obtain ⟨L, hL⟩ := bound z
      exact Returns.lift cV (ihD (D z) (by omega) L z L 0 0 z (Nat.le_refl _) (by omega) hL rfl)
    · have e : iter F (t+s) x = iter W (k+1) z := by
        rw [iter_add, he, iter_comm (cWk k), h]; rfl
      have := hK _ _ _ e
      first
        | omega
        | (rw [h]; exact Returns.lift cW (ihb x K (k+1) (t+s) z hD (by omega) hK e))

/-- Conversely a value bound, e.g. from repetition, bounds the depth when W increases values. -/
theorem depth_of_bounded (f : α → Nat) (up : ∀ x, f x < f (W x)) (x : α) (B : Nat)
    (h : ∀ t, f (iter F t x) ≤ B) : DepthBound F W x := by
  refine ⟨B, fun t k y e => ?_⟩
  have grow : ∀ k y, k ≤ f (iter W k y) := by
    have : ∀ k y, f y + k ≤ f (iter W k y) := by
      intro k; induction k with
      | zero => intro y; exact Nat.le_refl _
      | succ k ih => intro y; have := ih (W y); have := up y; simp only [iter]; omega
    intro k y; have := this k y; omega
  have := h t; rw [e] at this; exact Nat.le_trans (grow k y) this
end

/-- The laws and `wait` alone do not suffice: F = W on pairs satisfies them and never returns. -/
theorem laws_insufficient : ∃ (F V W : Nat × Nat → Nat × Nat) (D : Nat × Nat → Nat),
    (∀ x, F (V x) = V (F x)) ∧ (∀ x, F (W x) = W (F x)) ∧ (∀ x, D (F x) ≤ D x) ∧
    (∀ x, D (V x) = D x + 1) ∧ (∀ x, D (W x) = D x) ∧
    (∀ x, ∃ t, (∃ y, iter F t x = V y) ∨ ∃ y, iter F t x = W y) ∧ ∀ x, ¬ Returns F x := by
  refine ⟨fun x => (x.1+1, x.2), fun x => (x.1, x.2+1), fun x => (x.1+1, x.2), fun x => x.2,
    fun _ => rfl, fun _ => rfl, fun _ => Nat.le_refl _, fun _ => rfl, fun _ => rfl,
    fun x => ⟨1, Or.inr ⟨x, rfl⟩⟩, ?_⟩
  rintro x ⟨t, h⟩
  have := congrArg Prod.fst h
  simp only [iter] at this
  omega

#print axioms all_return
#print axioms depth_of_bounded
#print axioms laws_insufficient
end Depth
