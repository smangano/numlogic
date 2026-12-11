import CollatzSparseMachine

/-!
# A limitation of bounded perturbations

For a map with bounded additive error relative to the shortcut,
a fixed number of steps can never multiply arbitrarily large inputs
by an integer, even up to another bounded error. The same holds under
sublinear error when the map has a fixed finite affine table.
The parity choices can be completely different from those of Collatz.
-/

namespace CollatzBoundedError

open CollatzDescent CollatzSparseMachine

def Close (x y B : Nat) : Prop := x ≤ y+B ∧ y ≤ x+B

def Bounded (f : Nat → Nat) (B : Nat) : Prop := ∀ n, Close (f n) (step n) B

/-- The additive error divided by n tends to zero. -/
def Sublinear (f : Nat → Nat) : Prop :=
  ∀ K : Nat, ∃ N : Nat, ∀ n ≥ N, Close (K * f n) (K * step n) n

private theorem same_slope (x y a b r d : Nat)
    (small : ∀ K : Nat, ∃ N : Nat, ∀ q ≥ N,
      Close (K*(x+a*q)) (K*(y+b*q)) (r+d*q)) : a = b := by
  let K := d+1
  obtain ⟨N, h⟩ := small K
  let q := N+r+K*x+K*y+1
  have limit := h q (by dsimp [q]; omega)
  unfold Close at limit
  rw [Nat.mul_add K x, Nat.mul_add K y] at limit
  have gap : K*q = d*q+q := Nat.succ_mul d q
  have large : K*x+r < q ∧ K*y+r < q := by dsimp [q]; omega
  rcases Nat.lt_trichotomy a b with ab|ab|ab
  · have le := Nat.mul_le_mul_left K (Nat.mul_le_mul_right q ab)
    rw [Nat.succ_mul a q, Nat.mul_add K (a*q) q] at le
    omega
  · exact ab
  · have le := Nat.mul_le_mul_left K (Nat.mul_le_mul_right q ab)
    rw [Nat.succ_mul b q, Nat.mul_add K (b*q) q] at le
    omega

/-- A fixed table cannot interpolate between bounded error and a
nonzero linear change along some row. -/
theorem bounded_of_sublinear (f : Nat → Nat) (d : Nat) (tab : Table f d)
    (small : Sublinear f) : ∃ B, Bounded f B := by
  let D := 2*d
  have pos : 0 < D := by dsimp [D]; have := tab.1; omega
  have width (m : Nat) : ∃ B, ∀ r < m, Close (f r) (step r) B := by
    induction m with
    | zero => exact ⟨0, fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨B, bound⟩ := ih
      refine ⟨B+f m+step m, fun r hr => ?_⟩
      by_cases last : r = m
      · subst r; unfold Close; omega
      have := bound r (by omega)
      unfold Close at *
      omega
  obtain ⟨B, init⟩ := width D
  refine ⟨B, fun n => ?_⟩
  let r := n%D
  obtain ⟨b,c,row⟩ := tab.2 (r%d) (Nat.mod_lt _ tab.1)
  have lhs (q : Nat) : f (r+D*q) = f r + (c*2)*q := by
    have eq : r%d + d*(r/d+2*q) = r+D*q := by
      dsimp [D]
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, ← Nat.mul_assoc, Nat.mul_comm d 2]
    have base := row (r/d)
    rw [Nat.mod_add_div] at base
    rw [← eq, row, base, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc c 2]
  have rhs (q : Nat) : step (r+D*q) = step r + (stepScale r*d)*q := by
    dsimp [D]
    rw [Nat.mul_assoc 2, step_add_two_mul, Nat.mul_assoc (stepScale r)]
  have slopes : c*2 = stepScale r*d := by
    apply same_slope (f r) (step r) _ _ r D
    intro K
    obtain ⟨s, h⟩ := small K
    refine ⟨s, fun q hq => ?_⟩
    have le := Nat.le_mul_of_pos_left q pos
    rw [← lhs, ← rhs]
    exact h _ (by omega)
  have low := init r (Nat.mod_lt _ pos)
  have eq : n = r + D*(n/D) := (Nat.mod_add_div n D).symm
  conv => arg 1; rw [eq, lhs, slopes]
  have right := (congrArg step eq).trans (rhs _)
  rw [right]
  unfold Close at *
  omega

private theorem local_step (f : Nat → Nat) (B : Nat) (h : Bounded f B) (n : Nat) :
    Close (2*f n) (stepScale n*n) (2*B+1) := by
  have bound := h n
  unfold Close step at bound
  unfold Close stepScale
  split <;> split at bound <;> omega

/-- A worst-case error bound after an arbitrary itinerary. The odd
multiplier a is chosen by the trajectory of f itself. -/
theorem envelope (f : Nat → Nat) (B : Nat) (h : Bounded f B) (n t : Nat) :
    ∃ a, a%2 = 1 ∧ a ≤ 3^t ∧
      Close (2^t * run f n t) (a*n) ((2*B+1)*(3^t-2^t)) := by
  induction t generalizing n with
  | zero => exact ⟨1, by decide, by simp, by simp [Close, run]⟩
  | succ t ih =>
    obtain ⟨a, odd, cap, follow⟩ := ih (f n)
    have first := local_step f B h n
    have scale : stepScale n = 1 ∨ stepScale n = 3 := by unfold stepScale; split <;> simp
    refine ⟨a*stepScale n, ?_, ?_, ?_⟩
    · rcases scale with e|e <;> rw [e] <;> omega
    · rw [Nat.pow_succ]; rcases scale with e|e <;> rw [e] <;> omega
    · let E := 2*B+1
      have capE := Nat.mul_le_mul_left E cap
      have recurrence : E*(3^(t+1)-2^(t+1)) = 2*(E*(3^t-2^t)) + E*3^t := by
        have le : 2^t ≤ (3:Nat)^t := Nat.pow_le_pow_left (by decide) _
        rw [Nat.pow_succ, Nat.pow_succ,
          show 3^t*3-2^t*2 = 2*(3^t-2^t)+3^t by omega, Nat.mul_add, Nat.mul_left_comm E 2]
      change Close (2^(t+1)*run f (f n) t) (a * stepScale n * n) (E*(3^(t+1)-2^(t+1)))
      rw [recurrence, Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc a]
      have lo := Nat.mul_le_mul_left a first.1
      have hi := Nat.mul_le_mul_left a first.2
      rw [Nat.mul_add, Nat.mul_left_comm a 2, Nat.mul_comm a (2*B+1)] at lo hi
      unfold Close at follow ⊢
      dsimp [E] at *
      omega

/-- Uniform over all integer gains p. In particular p=1, C=0
bounds the largest possible member of every t-cycle. -/
theorem gain_bound (f : Nat → Nat) (B : Nat) (h : Bounded f B) (n t p C : Nat)
    (pos : 0 < t) (near : Close (run f n t) (p*n) C) :
    n ≤ (2*B+1)*(3^t-2^t) + 2^t*C := by
  obtain ⟨a, odd, _, estimate⟩ := envelope f B h n t
  have ev : (2^t*p)%2 = 0 := by rw [Nat.mul_mod, Nat.two_pow_mod_two_eq_zero.mpr (by omega)]; simp
  have left := Nat.mul_le_mul_left (2^t) near.1
  have right := Nat.mul_le_mul_left (2^t) near.2
  rw [Nat.mul_add, ← Nat.mul_assoc (2^t) p] at left right
  unfold Close at estimate
  rcases show a < 2^t*p ∨ 2^t*p < a by omega with lt|lt
  · have gap := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at gap
    omega
  · have gap := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at gap
    omega

end CollatzBoundedError
