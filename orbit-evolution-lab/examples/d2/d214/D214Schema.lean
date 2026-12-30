import D214Base

-- Emitted by the D2.14 grammar and deduction search.
namespace D214

theorem recovered (p next fee : Nat → Nat → Nat) (s : Nat → Nat) (g : Nat)
    (fold : ∀ q x, 0 < x → p q x = (fee q (x%2)) + (p (next q (x%2)) (x/2)))
    (charge : ∀ q b, 0 < fee q b)
    (stride : 0 < g)
    (change : ∀ i, p 0 (s (i+g)) ≤ p 0 (s i)) :
    ∃ i j, i < j ∧ s i = s j := by
  let t : Nat → Nat := fun i => (i) * g
  have h1 : ∀ q x, x < 2 ^ (p q x) := by
    intro q x
    induction x using Nat.strongRecOn generalizing q with
    | ind x ih =>
      by_cases hz : x = 0
      · subst x
        exact by first | omega | exact Nat.two_pow_pos _
      have hx : 0 < x := by omega
      have sub := ih (x/2) (by omega) (next q (x%2))
      rw [fold q x hx]
      have hfee := charge q (x%2)
      have hmono : 2 ^ (p (next q (x%2)) (x/2) + 1) ≤ 2 ^ ((fee q (x%2)) + (p (next q (x%2)) (x/2))) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at hmono
      omega
  have h2 : ∀ i, t i < t (i+1) := by intro i; unfold t; simp only [Nat.succ_mul]; omega
  have h3 : ∀ i, t (i+1) = t i + g := by intro i; unfold t; simp only [Nat.succ_mul]
  have h4 : ∀ i, p 0 (s (i+g)) ≤ p 0 (s i) := by intro i; have := change i; omega
  have h5 : ∀ i, s (t i) < 2 ^ (p 0 (s (t i))) := fun i => h1 0 (s (t i))
  have h6 : ∀ i, (fun i => p 0 (s i)) (t (i+1)) ≤ (fun i => p 0 (s i)) (t i) := by
    intro i
    rw [h3 i]
    exact h4 (t i)
  have h7 : Bdd (fun i => p 0 (s (t i))) := down h6
  have h8 : Bdd (fun i => 2 ^ (p 0 (s (t i)))) := image (fun n => 2 ^ (n)) h7
  have h9 : Bdd (fun i => s (t i)) := smaller (v := fun i => 2 ^ (p 0 (s (t i)))) h5 h8
  have h10 : Hit (fun i => s (t i)) := pigeon h9
  have h11 : Hit (fun i => s i) := pull (u := (fun i => s i)) (t := t) h2 h10
  exact h11

end D214
