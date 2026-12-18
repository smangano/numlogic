import Lattice2465Repeat
import Lattice2465Integer

/-!
# Choosing a phase of a cycle with all-even fraction at least 24/65

Compare the positive rational heights `x(t)^41 * 2^(41*t) / 2^(65*a(t))`
by cross multiplication. Heights do not decrease over a full period, so
it suffices to minimize over one lap of the cycle.
-/

namespace Lattice2465

variable {n : Nat}

private theorem periodicX (c : Cycle n) (t : Nat) :
    c.x (t + c.period) = c.x t := by
  obtain ⟨i, hi⟩ := c.attains (t + c.period)
  obtain ⟨j, hj⟩ := c.attains t
  apply Nat.le_antisymm
  · rw [← hi, c.periodic]
    exact c.upper t i
  · rw [← hj, ← c.periodic t]
    exact c.upper _ j

private theorem countMore (c : Cycle n) (s t : Nat) : c.a s ≤ c.a (s+t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [← Nat.add_assoc, c.count]
    omega

/-- Move time zero, restarting the active counter at the new origin. -/
private def rotate (c : Cycle n) (s : Nat) : Cycle n where
  v t := c.v (s+t)
  x t := c.x (s+t)
  active t := c.active (s+t)
  a t := c.a (s+t) - c.a s
  period := c.period
  pos := c.pos
  periodic t := by rw [← Nat.add_assoc, c.periodic]
  count0 := by simp
  count t := by
    have := countMore c s t
    rw [← Nat.add_assoc, c.count]
    omega
  ratio := by
    rw [period_add, Nat.add_sub_cancel_left]
    exact c.ratio
  branch t := c.branch (s+t)
  step t i := c.step (s+t) i
  upper t i := c.upper (s+t) i
  attains t := c.attains (s+t)
  maxstep t := c.maxstep (s+t)
  positive t := c.positive (s+t)

private def num (c : Cycle n) (t : Nat) : Nat := c.x t ^ 41 * 2^(41*t)
private def den (c : Cycle n) (t : Nat) : Nat := 2^(65*c.a t)
private def below (c : Cycle n) (s t : Nat) : Prop :=
  num c s * den c t ≤ num c t * den c s

private theorem denPos (c : Cycle n) (t : Nat) : 0 < den c t :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem chain {c : Cycle n} {s t u : Nat}
    (st : below c s t) (tu : below c t u) : below c s u := by
  apply Nat.le_of_mul_le_mul_right _ (denPos c t)
  calc
    _ = (num c s * den c t) * den c u := by ac_rfl
    _ ≤ (num c t * den c s) * den c u := Nat.mul_le_mul_right _ st
    _ = (num c t * den c u) * den c s := by ac_rfl
    _ ≤ (num c u * den c t) * den c s := Nat.mul_le_mul_right _ tu
    _ = _ := by ac_rfl

private theorem minInitial (c : Cycle n) (k : Nat) :
    ∃ s, ∀ t, t ≤ k → below c s t := by
  induction k with
  | zero =>
    refine ⟨0, fun t ht => ?_⟩
    have : t = 0 := by omega
    subst t
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    rcases Nat.le_total (num c s * den c (k+1)) (num c (k+1) * den c s) with h | h
    · refine ⟨s, fun t ht => ?_⟩
      by_cases same : t = k + 1
      · subst t
        exact h
      exact hs t (by omega)
    · refine ⟨k+1, fun t ht => ?_⟩
      by_cases same : t = k + 1
      · subst t
        exact Nat.le_refl _
      exact chain h (hs t (by omega))

private theorem lapHeight (c : Cycle n) (t : Nat) :
    below c t (t + c.period) := by
  unfold below num den
  rw [periodicX, period_add, Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.pow_add]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) c.ratio
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_of_eq (by ac_rfl))

private theorem minAll (c : Cycle n) : ∃ s, ∀ t, below c s t := by
  obtain ⟨s, hs⟩ := minInitial c c.period
  refine ⟨s, fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t ≤ c.period
    · exact hs t ht
    have h := c.pos
    have step := chain (ih (t-c.period) (by omega)) (lapHeight c (t-c.period))
    rw [Nat.sub_add_cancel (by omega : c.period ≤ t)] at step
    exact step

/-- Following an E tick cannot increase the height. -/
private theorem afterE (c : Cycle n) (s : Nat) (e : c.active s = false) :
    below c (s+1) s := by
  have counter : den c (s+1) = den c s := by simp [den, c.count s, e]
  have h : c.x (s+1) * 2 ≤ c.x s := by
    rw [c.maxstep, e]
    simp
    omega
  unfold below
  rw [counter]
  apply Nat.mul_le_mul_right
  unfold num
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  calc
    _ = (c.x (s+1) * 2)^41 * 2^(41*s) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

/-- A string of E ticks can be skipped at a minimum. The positive maximum
strictly decreases at each such tick, so this reaches an A tick. -/
private theorem minActive (c : Cycle n) : ∃ s, c.active s = true ∧ ∀ t, below c s t := by
  obtain ⟨s, hs⟩ := minAll c
  suffices ∀ k u, c.x u ≤ k → (∀ t, below c u t) →
      ∃ r, c.active r = true ∧ ∀ t, below c r t from this _ s (Nat.le_refl _) hs
  intro k
  induction k with
  | zero =>
    intro u hu _
    have := c.positive u
    omega
  | succ k ih =>
    intro u hu low
    cases e : c.active u with
    | true => exact ⟨u, e, low⟩
    | false =>
      refine ih (u+1) ?_ (fun t => chain (afterE c u e) (low t))
      rw [c.maxstep, e]
      simp
      omega

private theorem prefixAt (c : Cycle n) (s : Nat) (hs : ∀ t, below c s t) (t : Nat) :
    ((rotate c s).x 0)^41 * 2^(65*(rotate c s).a t) ≤
      ((rotate c s).x t)^41 * 2^(41*t) := by
  change (c.x s)^41 * 2^(65*(c.a (s+t) - c.a s)) ≤ (c.x (s+t))^41 * 2^(41*t)
  have h := hs (s+t)
  unfold below num den at h
  have ha : 65*c.a (s+t) = 65*(c.a (s+t)-c.a s) + 65*c.a s := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (countMore c s t)]
  rw [ha, Nat.pow_add, Nat.mul_add 41, Nat.pow_add] at h
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := 41*s)) (denPos c s))
  unfold den
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

/-- At the first A tick the threshold already fails at 1192, which is even.
For every m ≥ 1193 compare (3m + 1)/m with (3·1193 + 1)/1193. -/
private theorem cutoff (m : Nat) (h : m^41 * 2^65 ≤ ((3*m+1)/2 * 2)^41) :
    m ≤ 1191 := by
  by_cases small : m ≤ 1191
  · exact small
  by_cases edge : m = 1192
  · subst m
    exact False.elim ((by decide : ¬ ((1192:Nat)^41 * 2^65 ≤ ((3*1192+1)/2 * 2)^41)) h)
  have pos : 0 < m := by clear h; omega
  have upper : (3*m+1)/2 * 2 * 1193 ≤ (3*1193+1)*m := by clear h; omega
  have raised := Nat.pow_le_pow_left upper 41
  rw [Nat.mul_pow _ 1193, Nat.mul_pow _ m] at raised
  have strict : (3*1193+1)^41 < 1193^41 * 2^65 := by decide
  have lt := Nat.lt_of_le_of_lt raised
    (Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos (n := 41) pos))
  have opp := Nat.mul_le_mul_right (1193^41) h
  exact False.elim ((Nat.not_le_of_lt lt) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) opp))

/-- At the chosen phase the first tick is A, the maximum is bounded,
and each prefix satisfies the height inequality. -/
private theorem goodRotation (c : Cycle n) : ∃ s, Good (rotate c s) := by
  obtain ⟨s, first, low⟩ := minActive c
  let d := rotate c s
  have active : d.active 0 = true := first
  refine ⟨s, active, ?_, prefixAt c s low⟩
  apply cutoff
  rw [Nat.mul_pow _ 2]
  have h : d.x 0 ^ 41 * 2 ^ (65 * d.a (0+1)) ≤ d.x (0+1) ^ 41 * 2 ^ (41 * (0+1)) :=
    prefixAt c s low (0+1)
  rw [d.count, d.count0, d.maxstep, active] at h
  exact h

/-- At the boundary the full-period count identity survives rotation. -/
theorem choosePhase (c : Cycle n) (ratio : ExactRatio c) :
    ∃ d : Cycle n, Good d ∧ ExactRatio d := by
  obtain ⟨s, good⟩ := goodRotation c
  refine ⟨rotate c s, good, ?_⟩
  change 65 * (c.a (s + c.period) - c.a s) = 41 * c.period
  rw [period_add, Nat.add_sub_cancel_left]
  exact ratio

/-- Every nonzero periodic integer tuple with all-even frequency at least
24/65 has a suitable starting phase. All original coordinates are retained. -/
theorem highPhase (z : Fin n → Int) (p : Nat) (hp : 0 < p)
    (closed : orbit z p = z) (ratio : 24*p ≤ 65*evenCount z p) (nz : ∃ i, z i ≠ 0) :
    ∃ (c : Cycle n) (s : Nat), Good c ∧ ∀ t i, (c.v t i : Int) = orbit z (s+t) i := by
  obtain ⟨c, _, _, agrees⟩ := highReduction z p hp closed ratio (.inl nz)
  obtain ⟨s, good⟩ := goodRotation c
  exact ⟨rotate c s, s, good, fun t => agrees (s+t)⟩

end Lattice2465
