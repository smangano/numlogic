import SmallMachinePump

/-!
# Three permutations of finite inputs

For tables 11286, 23643 and 28724 the parity of the number of output
ones determines the discarded input bit. Each state then decodes one
output bit at a time. The unique state with parity label zero emits
only zeros on a zero tail. This makes every finite output attainable,
so the missing-value escape argument cannot apply to any of these tables.

Injectivity also rules out a transient followed by a cycle. From each
seed the forward orbit either returns to the seed or escapes.
-/

namespace SmallMachinePermutation
open SmallMachineSlow SmallMachinePump

/-- In addition to the local parity identities, require that the
zero-label states can produce the empty output. -/
def Complete (c : Nat) (p : State → Nat) : Prop :=
  Recoverable c p ∧ (∀ q : State, p q = 0 → flush c q = 0)

instance (c : Nat) (p : State → Nat) : Decidable (Complete c p) := by
  unfold Complete
  infer_instance

variable {c : Nat} {p : State → Nat}

theorem parity_lt (x : Nat) : parity x < 2 := by
  rw [parity_step]
  exact Nat.mod_lt _ (by decide)

theorem label_lt (h : Complete c p) (q : State) : p q < 2 := by
  rw [← h.1.2.2.1 q]
  exact parity_lt _

private theorem choose_bit (f : Bit → Nat) (bound : ∀ b, f b < 2)
    (inj : ∀ b d, f b = f d → b = d) (y : Nat) (hy : y < 2) :
    ∃ b, f b = y := by
  have := bound 0
  have := bound 1
  have ne : f 0 ≠ f 1 := fun e => (by decide : (0 : Bit) ≠ 1) (inj 0 1 e)
  by_cases h : f 0 = y
  · exact ⟨0,h⟩
  · exact ⟨1,by omega⟩

private theorem cons_low (b : Bit) (x : Nat) :
    low (b.val + 2*x) = b := by
  apply Fin.ext
  change (b.val + 2*x)%2 = b.val
  omega

/-- The image of a state consists exactly of outputs of the prescribed
parity. The induction decodes from the low end until the output is zero. -/
theorem Complete.image (h : Complete c p) (y : Nat) (q : State) :
    (∃ x, scan c q x = y) ↔ parity y = p q := by
  constructor
  · rintro ⟨x, rfl⟩
    exact h.1.scan_parity _ _
  · induction y using Nat.strongRecOn generalizing q with
    | ind y ih =>
      intro tag
      by_cases hz : y = 0
      · subst y
        have zero : parity 0 = 0 := by rw [parity, if_pos rfl]
        exact ⟨0, (scan_zero c q).trans (h.2 q (tag.symm.trans zero))⟩
      obtain ⟨b,hb⟩ := choose_bit (out c q) (fun _ => Nat.mod_lt _ (by decide))
        (h.1.2.1 q) (y%2) (by omega)
      have high : parity (y/2) = p (next c q b) := by
        have row := h.1.2.2.2.1 q b
        have := label_lt h (next c q b)
        have := parity_lt (y/2)
        rw [parity_step] at tag
        omega
      obtain ⟨x,hx⟩ := ih (y/2) (by omega) _ high
      refine ⟨b.val + 2*x, ?_⟩
      rw [scan_step h.1.1, cons_low, show (b.val + 2*x)/2 = x by omega, hx, hb]
      exact Nat.mod_add_div _ _

theorem Complete.bijection (h : Complete c p) :
    Function.Injective (tick c) ∧ Function.Surjective (tick c) := by
  refine ⟨fun {x y} => h.1.injective x y, ?_⟩
  intro y
  obtain ⟨b,hb⟩ := choose_bit (fun b => p (next c 0 b)) (fun _ => label_lt h _)
    h.1.2.2.2.2 (parity y) (parity_lt y)
  obtain ⟨x,hx⟩ := (h.image y (next c 0 b)).mpr hb.symm
  refine ⟨b.val + 2*x, ?_⟩
  rw [tick_step h.1.1, cons_low, show (b.val + 2*x)/2 = x by omega, hx]

def Triple (c : Nat) : Prop := c = 11286 ∨ c = 23643 ∨ c = 28724

/-- The state called A in the common table is the sole zero-label state. -/
def label (c : Nat) (q : State) : Nat :=
  if q.val = (if c = 11286 then 0 else if c = 23643 then 1 else 2) then 0 else 1

theorem complete (hc : Triple c) : Complete c (label c) := by
  rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem bijection (hc : Triple c) :
    Function.Injective (tick c) ∧ Function.Surjective (tick c) :=
  (complete hc).bijection

/-- An injective orbit repeats exactly when it returns to its initial
value. Thus checking the seed itself suffices at every positive time. -/
theorem escapes_iff (hc : Triple c) (x : Nat) :
    Escapes c x ↔ ∀ n, 0 < n → run c x n ≠ x := by
  constructor
  · intro esc n hn e
    obtain ⟨t, ht⟩ := esc x
    have loop (k : Nat) : run c x (k*n) = x := by
      induction k with
      | zero => simp [run]
      | succ k ih => rw [Nat.succ_mul, run_add, ih, e]
    have late : t ≤ t*n := Nat.le_mul_of_pos_right _ hn
    have := ht (t*n) late
    rw [loop] at this
    exact (Nat.lt_irrefl _) this
  · intro never
    apply NoRepeat.escapes
    intro i
    induction i with
    | zero => exact fun j hj => Ne.symm (never j hj)
    | succ i ih =>
      rintro (_ | j) hj
      · omega
      · rw [run, run]
        exact fun e => ih j (by omega) ((bijection hc).1 e)


/-! ## Exact correction to multiplication by three -/

/-- Number the common states by A = 0, B = 1, C = 2. -/
def weight (c : Nat) (q : State) : Nat :=
  if c = 23643 then (if q = 0 then 1 else if q = 1 then 0 else 2)
  else if c = 28724 then 2 - q.val
  else q.val

def mark (c : Nat) (q : State) (b : Bit) : Nat :=
  if weight c q = 2 then b.val else 0

/-- Retain just the input ones read in state C. -/
def correction (c : Nat) (q : State) (x : Nat) : Nat :=
  if x = 0 then 0
  else mark c q (low x) + 2 * correction c (next c q (low x)) (x/2)
termination_by x
decreasing_by omega

theorem scan_formula (hc : Triple c) (x : Nat) (q : State) :
    scan c q x + 4 * correction c q x = 3*x + weight c q := by
  have tail : ∀ q, flush c q = weight c q := by
    rcases hc with rfl | rfl | rfl <;> decide
  have row_eq : ∀ (q : State) (b : Bit),
      out c q b + 2 * weight c (next c q b) + 4 * mark c q b =
        3*b.val + weight c q := by
    rcases hc with rfl | rfl | rfl <;> decide
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases z : x = 0
    · subst x
      rw [scan_zero, correction, if_pos rfl, tail]
      omega
    · have := ih (x/2) (by omega) (next c q (low x))
      have := row_eq q (low x)
      have lo : (low x).val = x%2 := rfl
      rw [scan_step (complete hc).1.1, correction, if_neg z]
      omega

/-- Without a correction site the tick is precisely rounded multiplication
by 3/2 with an offset depending on the starting state. -/
theorem tick_formula (hc : Triple c) (x : Nat) :
    tick c x = (3*x + weight c 0)/2 - 2 * correction c 0 x := by
  have := scan_formula hc x 0
  unfold tick
  omega

/-- A marked input returns the scan to A. Neither of the next two
positions can then be marked, independently of their bits. -/
theorem separated (hc : Triple c) :
    ∀ (q : State) (b d e : Bit), mark c q b = 1 →
      mark c (next c q b) d = 0 ∧ mark c (next c (next c q b) d) e = 0 := by
  rcases hc with rfl | rfl | rfl <;> decide

/-! ## Obstruction to strict growth after a fixed number of ticks -/

private theorem covers_lower (xs : List Nat) (n : Nat) (cover : ∀ i < n, i ∈ xs) :
    n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have hn := cover n (Nat.lt_succ_self n)
    have rest := ih (xs.erase n) (fun i hi =>
      (List.mem_erase_of_ne (Nat.ne_of_lt hi)).mpr (cover i (by omega)))
    rw [List.length_erase_of_mem hn] at rest
    have := List.length_pos_of_mem hn
    omega

/-- An onto map has arbitrarily large inputs on which it does not
increase. Among the first M+1 targets, at least one has no predecessor
among the first M inputs. -/
theorem surjective_nonincrease {f : Nat → Nat} (onto : Function.Surjective f) (M : Nat) :
    ∃ y, M ≤ y ∧ f y ≤ y := by
  let xs := (List.range M).map f
  have missing : ∃ i, i ≤ M ∧ i ∉ xs := by
    apply Classical.byContradiction
    intro h
    have cover : ∀ i < M+1, i ∈ xs := by
      intro i hi
      apply Classical.byContradiction
      intro hn
      exact h ⟨i, by omega, hn⟩
    have len := covers_lower xs (M+1) cover
    simp [xs] at len
    omega
  obtain ⟨i, hi, absent⟩ := missing
  obtain ⟨y, hy⟩ := onto i
  have large : M ≤ y := by
    apply Classical.byContradiction
    intro h
    exact absent (List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), hy⟩)
  exact ⟨y, large, by omega⟩

private theorem run_onto (hc : Triple c) (n : Nat) :
    Function.Surjective (fun x => run c x n) := by
  induction n with
  | zero => exact fun y => ⟨y, rfl⟩
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ := (bijection hc).2 y
    obtain ⟨x, hx⟩ := ih z
    exact ⟨x, congrArg (tick c) hx |>.trans hz⟩

/-- Every proposed pair of comparison times fails on arbitrarily large
inputs, even if the first comparison is delayed by j ticks. -/
theorem no_uniform_growth (hc : Triple c) (j k N : Nat) :
    ∃ x, N ≤ x ∧ run c x (j+k) ≤ run c x j := by
  have bound (n : Nat) : ∃ M, ∀ x < n, run c x j < M := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨max M (run c n j + 1), fun x hx => ?_⟩
      by_cases e : x = n
      · subst x; omega
      · have := hM x (by omega)
        omega
  obtain ⟨M,hM⟩ := bound N
  obtain ⟨y,hy,small⟩ := surjective_nonincrease (run_onto hc k) M
  obtain ⟨x,hx⟩ := run_onto hc j y
  change run c x j = y at hx
  refine ⟨x, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    have := hM x (by omega)
    omega
  · rw [run_add, hx]
    exact small

end SmallMachinePermutation
