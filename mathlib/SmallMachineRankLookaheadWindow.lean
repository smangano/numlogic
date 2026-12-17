import SmallMachineRankLookahead

/-!
# How many ticks does a variable scan test?

The comparison takes the least value in the next b(width) ticks,
including the current value and breaking ties by the earliest time.
The external test still compares the next n iterates to the seed.

For a nondecreasing scan length bounded by the width, failure forces
numerical survival through n + b(n). If increasing width by one adds at
most one tick, the exact endpoint uses the width of the nth iterate.
-/
namespace SmallMachineRank.Entropy.Lookahead
open SmallMachineRegular SmallMachineFiveArithmetic

/-- Use the minimum in each seed's own window. At b = id this is R. -/
def order (b : ℕ → ℕ) (x y : ℕ) : Prop :=
  Prod.Lex (· < ·) (· < ·) (window b y) (window b x)

theorem order_trans (b : ℕ → ℕ) : Trans (order b) :=
  fun _ _ _ _ _ _ h g => Prod.Lex.trans g h

theorem order_wf (b : ℕ → ℕ) : WellFounded (Edge (order b)) :=
  (InvImage.wf (window b) (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)).mono
    (fun _ _ h => h.2.2)

/-- On a miss, no point in any inspected window can go below the seed.
In particular, a later first minimum in the initial window would force
a drop by its own occurrence time. -/
theorem window_safe_at {b : ℕ → ℕ} {cut n x : ℕ} (short : b n ≤ n)
    (h : x ∈ failures (order b) cut n) (i : ℕ) (hi : i ≤ n)
    (k : ℕ) (hk : k ≤ b (width (Nat.repeat (rule false) i x))) :
    x ≤ Nat.repeat (rule false) (i+k) x := by
  obtain ⟨size,_,miss⟩ := mem_failures.mp h
  obtain ⟨len,hit,_⟩ := window_spec b x
  have first : (window b x).2 = 0 := by
    by_contra! ne
    rw [size] at len
    apply miss _ (Nat.pos_of_ne_zero ne) (len.trans short)
    rw [hit,order,Prod.lex_def]
    have base := (window_spec b (window b x).1).2.2 0 (Nat.zero_le _)
    simp only [Nat.repeat] at base
    omega
  rw [first,Nat.repeat] at hit
  have at_i : x ≤ (window b (Nat.repeat (rule false) i x)).1 := by
    by_cases zero : i = 0
    · subst i; exact hit.le
    by_contra! low
    apply miss i (Nat.pos_of_ne_zero zero) hi
    rw [order,Prod.lex_def]
    exact Or.inl (low.trans_eq hit)
  rw [repeat_add]
  exact at_i.trans (((window_spec b _).2.2 k hk).1)

theorem window_safe {b : ℕ → ℕ} (short : ∀ n, b n ≤ n)
    {cut n x : ℕ} (h : x ∈ failures (order b) cut n) (i : ℕ) (hi : i ≤ n)
    (k : ℕ) (hk : k ≤ b (width (Nat.repeat (rule false) i x))) :
    x ≤ Nat.repeat (rule false) (i+k) x :=
  window_safe_at (short n) h i hi k hk

/-- The first n steps inspect their own values. The nth iterate
therefore has at least n bits and sees at least b(n) more ticks. -/
theorem window_cover {b : ℕ → ℕ} (mono : Monotone b) (short : ∀ n, b n ≤ n)
    {cut n x : ℕ} (h : x ∈ failures (order b) cut n)
    (j : ℕ) (hj : j ≤ n + b n) : x ≤ Nat.repeat (rule false) j x := by
  have initial (i : ℕ) (hi : i ≤ n) : x ≤ Nat.repeat (rule false) i x :=
    window_safe short h i hi 0 (Nat.zero_le _)
  by_cases early : j ≤ n
  · exact initial j early
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
  have size := (mem_failures.mp h).1
  exact window_safe short h n le_rfl k ((Nat.le_of_add_le_add_left hj).trans
    (mono (size.ge.trans (width_mono (initial n le_rfl)))))

/-- Numerical survival through every inspected time implies failure,
including cases where a later iterate ties the seed. -/
private theorem miss_of_safe {b : ℕ → ℕ} {cut n x : ℕ}
    (size : width x = n) (hc : cut < x)
    (safe : ∀ i ≤ n, ∀ k ≤ b (width (Nat.repeat (rule false) i x)),
      x ≤ Nat.repeat (rule false) (i+k) x) : x ∈ failures (order b) cut n := by
  refine mem_failures.mpr ⟨size,fun i hi => hc.trans_le (safe i hi 0 (Nat.zero_le _)),?_⟩
  have bound (i : ℕ) (hi : i ≤ n) :
      x ≤ (window b (Nat.repeat (rule false) i x)).1 := by
    obtain ⟨len,hit,_⟩ := window_spec b (Nat.repeat (rule false) i x)
    have g := safe i hi _ len
    rwa [repeat_add,hit] at g
  have base : x ≤ (window b x).1 := bound 0 (Nat.zero_le _)
  have start := (window_spec b x).2.2 0 (Nat.zero_le _)
  simp only [Nat.repeat] at start
  intro i _ hi
  have := bound i hi
  rw [order,Prod.lex_def]
  omega

/-- A single uniform upper bound m on the inspected lengths suffices.
It need only hold along the first n ticks of this particular orbit. -/
theorem window_miss {b : ℕ → ℕ} {cut n x m : ℕ} (size : width x = n) (hc : cut < x)
    (bound : ∀ i ≤ n, b (width (Nat.repeat (rule false) i x)) ≤ m)
    (surv : ∀ j ≤ n + m, x ≤ Nat.repeat (rule false) j x) :
    x ∈ failures (order b) cut n :=
  miss_of_safe size hc (fun i hi _ hk => surv _ (Nat.add_le_add hi (hk.trans (bound i hi))))

/-- If the window length changes by at most one per bit, the final
window has the latest endpoint. No estimate on the orbit is needed. -/
theorem window_iff {b : ℕ → ℕ} (mono : Monotone b) (short : ∀ n, b n ≤ n)
    (step : ∀ k, b (k+1) ≤ b k + 1) {cut n x : ℕ} (size : width x = n) (hc : cut < x) :
    x ∈ failures (order b) cut n ↔
      ∀ j ≤ n + b (width (Nat.repeat (rule false) n x)), x ≤ Nat.repeat (rule false) j x := by
  constructor
  · intro h j hj
    by_cases early : j ≤ n
    · exact window_safe short h j early 0 (Nat.zero_le _)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
    exact window_safe short h n le_rfl k (Nat.le_of_add_le_add_left hj)
  · intro surv
    apply miss_of_safe size hc
    have endpoint : Monotone (fun i => i + b (width (Nat.repeat (rule false) i x))) := by
      apply monotone_nat_of_le_succ
      intro i
      have len := (mono (collatz_unit (Nat.repeat (rule false) i x)).2).trans (step _)
      simp only [Nat.repeat]
      omega
    intro i hi k hk
    exact surv (i+k) ((Nat.add_le_add_left hk i).trans (endpoint hi))

/-- Exact numerical test for the original full-width rank. -/
theorem failure_iff {cut n x : ℕ} (size : width x = n) (hc : cut < x) :
    x ∈ failures R cut n ↔
      ∀ j ≤ n + width (Nat.repeat (rule false) n x), x ≤ Nat.repeat (rule false) j x :=
  window_iff monotone_id (fun _ => le_rfl) (fun _ => le_rfl) size hc

end SmallMachineRank.Entropy.Lookahead
