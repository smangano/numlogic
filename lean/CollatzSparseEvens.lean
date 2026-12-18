import CollatzTernaryHistory

/-!
# A positive sparse sum for the even clocks of both machines

The integer identity and the reduction below use only Std. The Diophantine
input, 'Separation', is a hypothesis, not an axiom or a formalized proof of
the p-adic Subspace Theorem. See the accompanying argument in the repository.
-/

namespace CollatzSparseEvens

open CollatzTernaryHistory CollatzDescent CollatzTwoUnit CollatzDyadicGuard

/-- Both odd branches become pure multiplication by 3/2. -/
def shifted (g : Bool) (x : Nat) : Nat :=
  x + if g then (if x%2 = 0 then 7 else 5) else 1

def correction (g : Bool) (x : Nat) : Nat :=
  if g then (if x%4 = 0 then 7 else 3) else 1

theorem shifted_step (g : Bool) (x : Nat) :
    2 * shifted g (machine g x) =
      if x%2 = 0 then shifted g x + correction g x else 3 * shifted g x := by
  cases g <;> simp [shifted, machine, neighbor, step, correction] <;>
    (repeat' first | omega | split)

theorem shifted_bounds (g : Bool) (x : Nat) :
    0 < shifted g x ∧ shifted g x ≤ x+7 ∧
    2 * shifted g (machine g x) ≤ 3 * shifted g x := by
  rw [shifted_step]
  cases g <;> simp [shifted, correction] <;> (repeat' first | omega | split)

def evens (g : Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if x%2 = 0 then 1 else 0) + evens g (machine g x) n

theorem split_evens (g : Bool) (x a b : Nat) :
    evens g x (a+b) = evens g x a + evens g (run (machine g) x a) b := by
  induction a generalizing x with
  | zero => simp [run, evens]
  | succ a ih => rw [Nat.succ_add, evens, ih, evens, run, Nat.add_assoc]

theorem height (g : Bool) (x n : Nat) :
    2^n * shifted g (run (machine g) x n) ≤ 3^n * shifted g x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [run, Nat.pow_succ', Nat.mul_assoc, Nat.pow_succ, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih (machine g x)))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (shifted_bounds _ _).2.2

/-- A small positive coefficient times a product of powers of two and three. -/
def Term (n v : Nat) : Prop :=
  ∃ c i j : Nat, 0 < c ∧ c ≤ 7 ∧ i ≤ n ∧ j ≤ n ∧ v = c * 2^i * 3^j

private theorem doubled {n v : Nat} (h : Term n v) : Term (n+1) (2*v) := by
  obtain ⟨c,i,j,pos,le,hi,hj,rfl⟩ := h
  refine ⟨c, i+1, j, pos, le, by omega, by omega, ?_⟩
  rw [Nat.pow_succ']
  ac_rfl

private theorem twice_sum (vs : List Nat) : (vs.map (2 * ·)).sum = 2 * vs.sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [ih, Nat.mul_add]

/-- Each even clock costs precisely one positive summand. -/
theorem expansion (g : Bool) (x n : Nat) :
    ∃ (s : Nat) (vs : List Nat), s + evens g x n = n ∧ vs.length = evens g x n ∧
      (∀ v ∈ vs, Term n v) ∧
      2^n * shifted g (run (machine g) x n) = 3^s * shifted g x + vs.sum := by
  induction n generalizing x with
  | zero => exact ⟨0, [], rfl, rfl, by simp, by simp [run]⟩
  | succ n ih =>
    obtain ⟨s,vs,hs,len,terms,eq⟩ := ih (machine g x)
    have tail : ∀ v ∈ vs.map (2 * ·), Term (n+1) v := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact doubled (terms u hu)
    have link := shifted_step g x
    rw [evens, run, Nat.pow_succ', Nat.mul_assoc, eq, Nat.mul_add, Nat.mul_left_comm 2 (3^s),
      link]
    split
    · refine ⟨s, (3^s * correction g x) :: vs.map (2 * ·), by omega,
        by simp [len, Nat.add_comm], ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with h | h
        · subst v
          refine ⟨correction g x, 0, s, ?_, ?_, by omega, by omega, ?_⟩
          · unfold correction; split <;> try split
            all_goals omega
          · unfold correction; split <;> try split
            all_goals omega
          · simp [Nat.mul_comm]
        · exact tail v h
      · rw [List.sum_cons, twice_sum, Nat.mul_add, Nat.add_assoc]
    · refine ⟨s+1, vs.map (2 * ·), by omega, by simp [len], tail, ?_⟩
      rw [twice_sum, Nat.pow_succ, Nat.mul_assoc]

/-- Pure number theory. For fixed E and p/q < 1, a high power of two
dividing a positive sparse sum forces its free coefficient to be large.
The paper proof uses the Subspace Theorem. -/
def Separation : Prop :=
  ∀ E p q : Nat, p < q → ∃ N : Nat, ∀ n ≥ N, ∀ (y s : Nat) (vs : List Nat),
    0 < y → s ≤ n → vs.length ≤ E → (∀ v ∈ vs, Term n v) →
    2^n ∣ 3^s * y + vs.sum → 2^(p*n) ≤ y^q

theorem sparse_seed (sep : Separation) (E p q : Nat) (lt : p < q) :
    ∃ N : Nat, ∀ n ≥ N, ∀ (g : Bool) (x : Nat), evens g x n ≤ E →
      2^(p*n) ≤ (shifted g x)^q := by
  obtain ⟨N, bound⟩ := sep E p q lt
  refine ⟨N, fun n hn g x few => ?_⟩
  obtain ⟨s,vs,hs,len,terms,eq⟩ := expansion g x n
  exact bound n hn _ s vs (shifted_bounds _ _).1 (by omega) (by omega) terms
    ⟨_, eq.symm⟩

/-- At clock n the translated state is eventually smaller than 2^(3n/4),
since the fourth power of the actual growth factor is at most 81/16. -/
theorem late_height (g : Bool) (x : Nat) :
    ∃ N, ∀ n ≥ N, (shifted g (run (machine g) x n))^4 < 2^(3*n) := by
  let H := (shifted g x)^4
  have geom (n : Nat) : (n+1) * 81^n ≤ 3 * 128^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases h : n = 0
      · subst n; decide
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
      have h1 := Nat.mul_le_mul_right 128 ih
      have h2 := Nat.mul_le_mul_right (81^n) (show 2 ≤ n+1 by omega)
      rw [Nat.succ_mul (n+1)]
      omega
  refine ⟨3*H, fun n hn => ?_⟩
  have ratio : 81^n * H < 128^n := by
    have le := geom n
    have strict := Nat.mul_lt_mul_of_pos_right (show 3*H < n+1 by omega)
      (by exact Nat.pow_pos (by decide) : 0 < 81^n)
    rw [Nat.mul_assoc, Nat.mul_comm H] at strict
    omega
  have pow := Nat.pow_le_pow_left (height g x n) 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm n 4, Nat.pow_mul 3] at pow
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(4*n))
  rw [← Nat.pow_add, show 4*n + 3*n = 7*n by omega, Nat.pow_mul 2 7]
  exact Nat.lt_of_le_of_lt pow ratio

/-- Every fixed budget of even clocks is eventually exceeded on every
interval [n,2n). This is conditional only on the stated Diophantine input. -/
theorem dyadic (sep : Separation) (g : Bool) (x E : Nat) :
    ∃ N, ∀ n ≥ N, evens g x n + E < evens g x (n+n) := by
  obtain ⟨N, cap⟩ := sparse_seed sep E 3 4 (by decide)
  obtain ⟨M, high⟩ := late_height g x
  refine ⟨N+M, fun n hn => ?_⟩
  rw [split_evens]
  have many : E < evens g (run (machine g) x n) n := by
    apply Nat.lt_of_not_ge
    intro few
    exact Nat.not_le_of_lt (high n (by omega)) (cap n (by omega) g _ few)
  omega

/-- E(n) / log₂(n) tends to infinity, expressed without real numbers. -/
theorem superlog (sep : Separation) (g : Bool) (x K : Nat) :
    ∃ J, ∀ j ≥ J, ∀ n ≥ 2^j, K*j ≤ evens g x n := by
  obtain ⟨N, block⟩ := dyadic sep g x (2*K)
  have acc (t : Nat) : 2*K*t ≤ evens g x (2^(N+t)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have wide : N ≤ 2^(N+t) :=
        Nat.le_trans (Nat.le_add_right N t) (Nat.le_of_lt Nat.lt_two_pow_self)
      have gain := block _ wide
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two, Nat.mul_succ]
      omega
  refine ⟨2*N, fun j hj n hn => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ j by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [split_evens]
  have h := Nat.mul_le_mul_left K (show N+t ≤ 2*t by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm K 2] at h
  exact Nat.le_trans h (Nat.le_trans (acc t) (Nat.le_add_right _ _))

end CollatzSparseEvens
