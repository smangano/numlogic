import Std

/-! Elementary facts supplied to D2.14. No scanner, fold or stride. -/
namespace D214

def Bdd (u : Nat → Nat) : Prop := ∃ b, ∀ n, u n < b
def Hit (u : Nat → Nat) : Prop := ∃ i j, i < j ∧ u i = u j

/-- Pigeonhole, by eliminating the last possible value. -/
theorem pigeon {u : Nat → Nat} (h : Bdd u) : Hit u := by
  obtain ⟨b,hb⟩ := h
  induction b generalizing u with
  | zero => exact False.elim (Nat.not_lt_zero _ (hb 0))
  | succ b ih =>
    by_cases twice : Hit u
    · exact twice
    have skips : ∃ t, ∀ n, u (t+n) ≠ b := by
      by_cases seen : ∃ n, u n = b
      · obtain ⟨n,hn⟩ := seen
        exact ⟨n+1, fun m hm => twice ⟨n, n+1+m, by omega, hn.trans hm.symm⟩⟩
      exact ⟨0, fun n hn => seen ⟨_,hn⟩⟩
    obtain ⟨t, ht⟩ := skips
    obtain ⟨i,j,hij,he⟩ := ih (u := fun n => u (t+n)) (fun n => by
      change u (t+n) < b
      have := hb (t+n)
      have := ht n
      omega)
    exact ⟨t+i, t+j, by omega, he⟩

theorem pull {u t : Nat → Nat} (ht : ∀ i, t i < t (i+1))
    (h : Hit (fun n => u (t n))) : Hit u := by
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨t i,t j,?_,he⟩
  clear he
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst j
      exact ht i
    exact Nat.lt_trans (ih (by omega)) (ht j)

theorem down {u : Nat → Nat} (h : ∀ n, u (n+1) ≤ u n) : Bdd u := by
  refine ⟨u 0 + 1, fun n => ?_⟩
  induction n with
  | zero => omega
  | succ n ih => exact Nat.lt_of_le_of_lt (h n) ih

theorem image {u : Nat → Nat} (f : Nat → Nat) (h : Bdd u) :
    Bdd (fun i => f (u i)) := by
  obtain ⟨b,hb⟩ := h
  have cap (k : Nat) : ∃ m, ∀ j, j < k → f j < m := by
    induction k with
    | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨max m (f k+1), fun j hj => ?_⟩
      by_cases he : j = k
      · subst j
        omega
      have := hm j (by omega)
      omega
  obtain ⟨m,hm⟩ := cap b
  exact ⟨m, fun i => hm _ (hb i)⟩

theorem smaller {u v : Nat → Nat} (h : ∀ n, u n < v n) (hv : Bdd v) : Bdd u := by
  obtain ⟨m, hm⟩ := hv
  exact ⟨m, fun i => Nat.lt_trans (h i) (hm i)⟩

end D214
