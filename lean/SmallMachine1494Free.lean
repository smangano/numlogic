import SmallMachine1494Exchange

/-!
# Machine 1494 with the lowest bit free

A choice before each update acts on the remaining integer by one of two
maps. Dropping any further number of low bits preserves admissible paths,
although a prescribed projected path need not lift. As a consequence, a
finite bound from seed 2 alone would give a uniform additive bound on the
width of every ordinary orbit. This file does not assume such a bound.
-/

namespace SmallMachine1494Free
open SmallMachineSlow SmallMachine1494Exchange

def g (q : State) (y : Nat) := scan 1494 q y / 2

def Step (y z : Nat) : Prop := z = g 0 y ∨ z = g 1 y

instance (y z : Nat) : Decidable (Step y z) := by unfold Step; infer_instance

private theorem hf : Flushes 1494 := by decide +kernel

theorem g_eq (q : State) (y : Nat) :
    g q y = scan 1494 (next 1494 q (low y)) (y/2) := by
  rw [g, scan_step hf]
  have : out 1494 q (low y) < 2 := Nat.mod_lt _ (by decide)
  omega

/-- Choosing the low bit of 2y+b chooses the state of the high scan. -/
theorem choose_tick (y : Nat) (b : Bit) :
    tick 1494 (2*y + b.val) / 2 = g ⟨b.val, by omega⟩ y := by
  have h : low (2*y + b.val) = b := Fin.ext (by unfold low; simp)
  rw [tick_step hf, h, show (2*y + b.val)/2 = y by omega]
  have e : ∀ i : Bit, next 1494 0 i = (⟨i.val, by omega⟩ : State) := by decide +kernel
  rw [e]; rfl

/-- The two successors have opposite parity. -/
theorem different (y : Nat) : low (g 0 y) ≠ low (g 1 y) := by
  have emit (q : State) (x : Nat) : (scan 1494 q x) % 2 = out 1494 q (low x) := by
    rw [scan_step hf]
    have : out 1494 q (low x) < 2 := Nat.mod_lt _ (by decide)
    omega
  intro same
  have eq := congrArg Fin.val same
  change g 0 y % 2 = g 1 y % 2 at eq
  rw [g_eq, g_eq 1, emit, emit] at eq
  exact (by decide +kernel : ∀ a b : Bit,
    out 1494 (next 1494 0 a) b ≠ out 1494 (next 1494 1 a) b) _ _ eq

/-- From C the discarded emission leaves the same state as from A on
zero and as from B on one. C therefore adds no third successor. -/
theorem admissible (q : State) (x : Nat) : Step x (g q x) := by
  have cases : ∀ s : State, ∀ b : Bit,
      next 1494 s b = next 1494 0 b ∨ next 1494 s b = next 1494 1 b := by
    decide +kernel
  rw [Step, g_eq, g_eq 0, g_eq 1]
  rcases cases q (low x) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

theorem Step.drop {x y : Nat} (p : Step x y) : Step (x/2) (y/2) := by
  have h (q : State) : Step (x/2) (g q x / 2) := by
    rw [g_eq]
    exact admissible _ _
  rcases p with e | e <;> rw [e] <;> exact h _

theorem Step.project {x y : Nat} (p : Step x y) (n : Nat) :
    Step (x/2^n) (y/2^n) := by
  induction n with
  | zero => simpa using p
  | succ n ih => simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ] using ih.drop

theorem project_tick (x n : Nat) : Step (x/2^n) (tick 1494 x / 2^n) :=
  (admissible 0 x).project n

/-- There is no two-step lift of 1 → 0 → 1, even allowing either low
bit at every vertex. Subsequent paths from zero can have other lengths. -/
theorem no_lift : Step 1 0 ∧ Step 0 1 ∧
    ¬ ∃ x y z, x/2 = 1 ∧ y/2 = 0 ∧ z/2 = 1 ∧ Step x y ∧ Step y z := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨x,y,z,hx,hy,hz,p,q⟩
  have vy : y = 0 := by
    apply Classical.byContradiction
    intro hn
    have : y = 1 := by omega
    subst y
    rcases (show x = 2 ∨ x = 3 by omega) with rfl | rfl
    · exact (by decide +kernel : ¬Step 2 1) p
    · exact (by decide +kernel : ¬Step 3 1) p
  subst y
  rcases (show z = 2 ∨ z = 3 by omega) with rfl | rfl
  · exact (by decide +kernel : ¬Step 0 2) q
  · exact (by decide +kernel : ¬Step 0 3) q

/-- The reachable high parts, allowing the free choice again at the end. -/
def High (y : Nat) := Reach 1 0 1 2 (2*y)

theorem high_zero : High 0 := by
  have r : Reach 1 0 1 2 3 := Reach.refl.choose (by decide)
  rw [High, show 2*0 = tick 1494 3 by decide +kernel]
  exact r.tick

theorem High.step {y z : Nat} (h : High y) (p : Step y z) : High z := by
  have advance (b : Bit) : High (g ⟨b.val, by omega⟩ y) := by
    have r : Reach 1 0 1 2 (2*y + b.val) :=
      Reach.choose h (by omega)
    exact r.tick.choose (by rw [choose_tick, Nat.mul_div_cancel_left _ (by decide : 0 < 2)])
  rcases p with rfl | rfl
  · exact advance 0
  · exact advance 1

/-- At a fixed cut n the same high-part predicate works at every width.
This reader can discard all n low bits and start with one state. -/
def reader (n : Nat) : Reader n Unit where
  state := fun _ => ()
  finish := fun _ => High

def Bounded (d : Nat) := ∀ y, High y → y < 2^d

theorem safe {d : Nat} (bound : Bounded d) (n : Nat) :
    (reader n).Safe n (n+d) where
  cut := by omega
  starts x small := by
    change High (x/2^n)
    rw [Nat.div_eq_of_lt small]
    exact high_zero
  closed x h := High.step h (project_tick x n)
  bound x h := by
    rw [Nat.add_comm, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (bound _ h)

theorem bounded_iff : (∃ d, Bounded d) ↔ ¬Unbounded := by
  constructor
  · rintro ⟨d,h⟩ unbounded
    obtain ⟨x,p,big⟩ := unbounded (d+1)
    have hx : High (x/2) := p.choose (by omega)
    have := h _ hx
    rw [Nat.pow_succ] at big
    omega
  · intro h
    obtain ⟨d,hd⟩ := Classical.not_forall.mp h
    exact ⟨d, fun y hy => by
      apply Classical.byContradiction
      intro hn
      exact hd ⟨2*y,hy,by omega⟩⟩


/-- Zero reaches seed 2 when exchanges are allowed. So even a reader
required to cover just the zero seed must separate parity in the unbounded
case. No assumption about the size of its state set is needed. -/
theorem from_zero : Reach 1 0 1 0 2 := by
  have r : Reach 1 0 1 0 1 := Reach.refl.choose (by decide)
  exact r.tick.choose (by decide +kernel)

theorem parity_at_all_widths {Q : Type} {R : Reader 1 Q} {n c : Nat}
    (h : Unbounded) (safeR : R.Safe n c) : R.state 0 ≠ R.state 1 := by
  obtain ⟨x,p,big⟩ := h c
  exact (from_zero.trans p).forces (by decide) (by decide) (Nat.two_pow_pos n)
    big (Nat.le_refl _) (Nat.le_refl _) safeR

/-- Exact equivalence at the single cut. No restriction on working
memory at other cuts or the implementation of the high-word predicate. -/
theorem parity_iff : Unbounded ↔
    ∀ (n c : Nat) (R : Reader 1 Unit), ¬ R.Safe n c := by
  constructor
  · exact fun h _ _ _ s => parity_at_all_widths h s rfl
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨d,bd⟩ := bounded_iff.mpr hn
    exact h 1 (1+d) (reader 1) (safe bd 1)

/-- Uniform bound even for a fixed pair of exchanges below the cut. -/
theorem pair_bound {d a b x y k n : Nat} (bd : Bounded d)
    (small : x < 2^n) (hk : k ≤ n) (ha : a < 2^k) (hb : b < 2^k)
    (p : Reach k a b x y) : y < 2^(n+d) := by
  have same (h : Nat) : (a + 2^k*h) / 2^n = (b + 2^k*h) / 2^n := by
    rw [show n = k + (n-k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  apply (safe bd n).bound
  induction p with
  | refl => exact (safe bd n).starts x small
  | tick _ ih => exact (safe bd n).closed _ ih
  | @swap h _ ih =>
    change High ((b + 2^k*h) / 2^n)
    rw [← same]
    exact ih
  | @swapBack h _ ih =>
    change High ((a + 2^k*h) / 2^n)
    rw [same]
    exact ih

/-- In particular, growth at ANY fixed cut from ANY fixed start would
force unbounded control at cut one from seed 2. -/
theorem transfer {k a b x : Nat} (ha : a < 2^k) (hb : b < 2^k)
    (h : ∀ c : Nat, ∃ y, Reach k a b x y ∧ 2^c ≤ y) : Unbounded := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨d,bd⟩ := bounded_iff.mpr hn
  obtain ⟨y,p,big⟩ := h (max k x+d)
  have small : x < 2^(max k x) :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) Nat.lt_two_pow_self
  exact Nat.not_lt_of_ge big (pair_bound bd small (Nat.le_max_left _ _) ha hb p)

/-- One constant d suffices simultaneously for all seeds and times. -/
theorem ordinary_bound {d n x : Nat} (bd : Bounded d)
    (small : x < 2^n) (t : Nat) : run 1494 x t < 2^(n+d) := by
  apply (safe bd n).bound
  induction t with
  | zero => exact (safe bd n).starts x small
  | succ t ih => exact (safe bd n).closed _ ih

theorem ordinary_repeats (h : ¬Unbounded) (x : Nat) :
    ∃ i j, i < j ∧ run 1494 x i = run 1494 x j := by
  obtain ⟨d,bd⟩ := bounded_iff.mpr h
  apply Classical.byContradiction
  intro never
  have free : NoRepeat 1494 x := fun i j lt eq => never ⟨i,j,lt,eq⟩
  obtain ⟨t,ht⟩ := free.escapes (2^(x+d))
  exact Nat.not_lt_of_ge (Nat.le_of_lt (ht t (Nat.le_refl _)))
    (ordinary_bound bd Nat.lt_two_pow_self t)

end SmallMachine1494Free
