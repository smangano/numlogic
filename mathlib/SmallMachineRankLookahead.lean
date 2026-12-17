import SmallMachineRankShiftCount

/-!
# Ranking by a bounded forward scan

Compare the smallest value through one width of shortcut ticks, breaking
ties by its first occurrence. This comparison is a single well-founded
order at every width. If it fails through n ticks, the seed cannot fall
numerically in the first 2n ticks. No estimate for that longer numerical
test is assumed here.
-/
namespace SmallMachineRank.Entropy.Lookahead

open SmallMachineRegular SmallMachineFiveArithmetic

/-- The current orbit value is y at time i. Keep the earliest minimum
when the next tick ties it. -/
private def scan : ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, best => best
  | t+1, y, i, best =>
    let z := rule false y
    scan t z (i+1) (if z < best.1 then (z,i+1) else best)

/-- The least orbit value through the specified scan length and its
first time of occurrence. The budget depends only on input width. -/
def window (b : ℕ → ℕ) (x : ℕ) : ℕ × ℕ := scan (b (width x)) x 0 (x,0)

def rank (x : ℕ) : ℕ × ℕ := window id x

/-- The second argument is ranked below the first. -/
def R (x y : ℕ) : Prop := Prod.Lex (· < ·) (· < ·) (rank y) (rank x)

theorem trans : Trans R := fun _ _ _ _ _ _ h g => Prod.Lex.trans g h

theorem wf : WellFounded (Edge R) :=
  (InvImage.wf rank (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).mono
    (fun _ _ h => h.2.2)

def Best (x i : ℕ) (b : ℕ × ℕ) : Prop :=
  b.2 ≤ i ∧ Nat.repeat (rule false) b.2 x = b.1 ∧
  ∀ j ≤ i, b.1 ≤ Nat.repeat (rule false) j x ∧
    (Nat.repeat (rule false) j x = b.1 → b.2 ≤ j)

private theorem best_step {x i : ℕ} {b : ℕ × ℕ} (h : Best x i b) :
    let z := rule false (Nat.repeat (rule false) i x)
    Best x (i+1) (if z < b.1 then (z,i+1) else b) := by
  let z := Nat.repeat (rule false) (i+1) x
  change Best x (i+1) (if z < b.1 then (z,i+1) else b)
  obtain ⟨bound,hit,first⟩ := h
  split
  · refine ⟨le_rfl,rfl,?_⟩
    intro j hj
    change z ≤ Nat.repeat (rule false) j x ∧ (Nat.repeat (rule false) j x = z → i+1 ≤ j)
    rcases Nat.eq_or_lt_of_le hj with e | l
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    have h := (first j (Nat.le_of_lt_succ l)).1
    omega
  · refine ⟨by omega,hit,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with e | l
    · subst j
      change b.1 ≤ z ∧ (z = b.1 → b.2 ≤ i+1)
      omega
    exact first j (Nat.le_of_lt_succ l)

private theorem best_scan (x t i : ℕ) (b : ℕ × ℕ) (h : Best x i b) :
    Best x (i+t) (scan t (Nat.repeat (rule false) i x) i b) := by
  induction t generalizing i b with
  | zero => exact h
  | succ t ih =>
    rw [scan,show i+(t+1) = (i+1)+t by omega]
    exact ih _ _ (best_step h)

theorem window_spec (b : ℕ → ℕ) (x : ℕ) : Best x (b (width x)) (window b x) := by
  have h : Best x 0 (x,0) := by
    refine ⟨le_rfl,rfl,?_⟩
    intro j hj
    rw [show j = 0 by omega]
    exact ⟨le_rfl,fun _ => le_rfl⟩
  have := best_scan x (b (width x)) 0 (x,0) h
  rw [Nat.zero_add] at this
  exact this

theorem rank_spec (x : ℕ) : Best x (width x) (rank x) := window_spec id x

private theorem start (x : ℕ) :
    (rank x).1 ≤ x ∧ (x = (rank x).1 → (rank x).2 ≤ 0) :=
  (rank_spec x).2.2 0 (Nat.zero_le _)

/-- A positive time of first minimum itself supplies a rank drop.
At that point either the new minimum is smaller or the same value
is already attained at time zero. -/
theorem minimum_drop {x : ℕ} (h : 0 < (rank x).2) :
    R x (Nat.repeat (rule false) (rank x).2 x) := by
  rw [(rank_spec x).2.1,R,Prod.lex_def]
  have := start (rank x).1
  omega

/-- On a failure the rank is exactly the seed paired with zero. -/
theorem rank_on_failure {cut n x : ℕ} (h : x ∈ failures R cut n) :
    rank x = (x,0) := by
  obtain ⟨size,_,miss⟩ := mem_failures.mp h
  obtain ⟨bound,hit,_⟩ := rank_spec x
  have early : (rank x).2 = 0 := by
    by_contra! ne
    exact miss _ (Nat.pos_of_ne_zero ne) (size ▸ bound) (minimum_drop (Nat.pos_of_ne_zero ne))
  rw [early] at hit
  exact Prod.ext hit.symm early

/-- For an n-bit failure the last test, at time n, examines the
minimum on at least n further ticks because no width has been lost
at that point. -/
theorem two_widths {cut n x : ℕ} (h : x ∈ failures R cut n)
    (j : ℕ) (hj : j ≤ 2*n) : x ≤ Nat.repeat (rule false) j x := by
  obtain ⟨size,_,miss⟩ := mem_failures.mp h
  have initial (i : ℕ) (hi : i ≤ n) : x ≤ Nat.repeat (rule false) i x := by
    have le := ((rank_spec x).2.2 i (by omega)).1
    rw [rank_on_failure h] at le
    exact le
  by_cases short : j ≤ n
  · exact initial j short
  let y := Nat.repeat (rule false) n x
  have far : j-n ≤ width y := by
    have : width x ≤ width y := width_mono (initial n le_rfl)
    omega
  have still : x ≤ (rank y).1 := by
    by_contra! lt
    apply miss n (by omega) le_rfl
    rw [R,Prod.lex_def,rank_on_failure h]
    exact Or.inl lt
  have le := still.trans (((rank_spec y).2.2 (j-n) far).1)
  unfold y at le
  rwa [← repeat_add,Nat.add_sub_of_le (by omega : n ≤ j)] at le

/-- Failure to rank lower implies failure to go strictly below half
the seed in the shorter clock n + floor(n/8). -/
theorem no_halving {cut n x : ℕ} (h : x ∈ failures R cut n)
    (j : ℕ) (hj : j ≤ n+n/8) : x ≤ 2*Nat.repeat (rule false) j x := by
  have := two_widths h j (by omega)
  omega

/-- Original positive sources in [1,2^n] which do not drop below half.
The endpoint 2^n is included so this is an interval of exactly 2^n
consecutive positive integers. -/
noncomputable def halfMisses (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2^n)).filter (fun x =>
    ∀ j ≤ n+n/8, x ≤ 2*Nat.repeat (rule false) j x)

/-- Any upper bound for the original-source halving failures transfers
to the lookahead order, with no multiplicative or additive loss. -/
theorem failure_count (cut n : ℕ) :
    (failures R cut n).card ≤ (halfMisses n).card := by
  classical
  apply Finset.card_le_card
  intro x h
  have pos : cut < x := (mem_failures.mp h).2.1 0 (Nat.zero_le _)
  have small := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,small.le⟩,no_halving h⟩

end SmallMachineRank.Entropy.Lookahead
