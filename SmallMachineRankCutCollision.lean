import SmallMachineRankCut

/-!
# Finding two positive cuts with all states equal

One comparison state and one arithmetic carry are recorded for each
of r time steps. Encoding them as r digits in base m*q gives an explicit
bound on the number of cuts needed to repeat the complete record.
-/

namespace SmallMachineRank.Cut

private theorem pair_bound {a b n m : Nat} (ha : a < n) (hb : b < m) :
    a*m + b < n*m := by
  have := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at this
  omega

private theorem pair_unique {a b c d m : Nat} (hb : b < m) (hd : d < m)
    (eq : a*m + b = c*m + d) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy a c with lt | rfl | gt
  · have := pair_bound lt hb
    omega
  · exact ⟨rfl,Nat.add_left_cancel eq⟩
  · have := pair_bound gt hd
    omega

private theorem pigeon (n : Nat) (g : Nat → Nat) (bound : ∀ i, i ≤ n → g i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  induction n generalizing g with
  | zero => have := bound 0 (by omega); omega
  | succ n ih =>
    by_cases same : ∃ i, i ≤ n ∧ g i = g (n+1)
    · obtain ⟨i,hi,e⟩ := same
      exact ⟨i,n+1,by omega,Nat.le_refl _,e⟩
    -- Remove the value at the last index by shifting larger values down.
    have avoid (i : Nat) (hi : i ≤ n) : g i ≠ g (n+1) :=
      fun eq => same ⟨i,hi,eq⟩
    let shift := fun i => if g i < g (n+1) then g i else g i - 1
    have small (i : Nat) (hi : i ≤ n) : shift i < n := by
      have := avoid i hi
      have := bound i (by omega)
      have := bound (n+1) (by omega)
      unfold shift
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih shift small
    refine ⟨i,j,lt,by omega,?_⟩
    have := avoid j le
    have := avoid i (by omega)
    unfold shift at eq
    split at eq <;> split at eq <;> omega

variable {m q : Nat}

private def digit (p : Fin m × Fin q) := p.1.val*q + p.2.val

private theorem digit_bound (p : Fin m × Fin q) : digit p < m*q :=
  pair_bound p.1.isLt p.2.isLt

private def code (u : Nat → Fin m × Fin q) : Nat → Nat
  | 0 => 0
  | r+1 => code u r * (m*q) + digit (u r)

private theorem code_bound (u : Nat → Fin m × Fin q) (r : Nat) :
    code u r < (m*q)^r := by
  induction r with
  | zero => simp [code]
  | succ r ih =>
    rw [code,Nat.pow_succ]
    exact pair_bound ih (digit_bound _)

private theorem code_unique (u v : Nat → Fin m × Fin q) (r : Nat)
    (eq : code u r = code v r) : ∀ k, k < r → u k = v k := by
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    rw [code,code] at eq
    obtain ⟨prev,last⟩ := pair_unique (digit_bound _) (digit_bound _) eq
    intro k hk
    by_cases lt : k < r
    · exact ih prev k lt
    rw [show k = r by omega]
    obtain ⟨a,b⟩ := pair_unique (u r).2.isLt (v r).2.isLt last
    exact Prod.ext (Fin.ext a) (Fin.ext b)

/-- Use cuts starting at 1 so the first input column remains intact. -/
theorem collide {m q r : Nat} (f : Nat → Nat → Fin m × Fin q) :
    ∃ i j : Nat, 0 < i ∧ i < j ∧ j ≤ (m*q)^r + 1 ∧ ∀ k, k < r → f i k = f j k := by
  obtain ⟨i,j,lt,le,eq⟩ := pigeon ((m*q)^r) (fun k => code (f (k+1)) r)
    (fun _ _ => code_bound _ _)
  exact ⟨i+1,j+1,by omega,by omega,by omega,code_unique _ _ _ eq⟩

end SmallMachineRank.Cut
