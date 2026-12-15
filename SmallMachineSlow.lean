import Std

/-!
# Divergence of all five slow three-state examples

Finite bit streams are natural numbers, with the least significant wire
first. The encoding agrees with `claude-machines/show.py`. Four tables
have a linear lower bound on the output in each state. For the fifth,
the parity of the output Hamming weight recovers the dropped input bit.
-/

namespace SmallMachineSlow

abbrev State := Fin 3
abbrev Bit := Fin 2

/-- Each base-six digit stores twice the next state plus the output bit. -/
def row (c : Nat) (q : State) (b : Bit) : Nat := c / 6^(2*q.val+b.val) % 6

def next (c : Nat) (q : State) (b : Bit) : State :=
  ⟨row c q b / 2, by unfold row; omega⟩

def out (c : Nat) (q : State) (b : Bit) : Nat := row c q b % 2
def low (x : Nat) : Bit := ⟨x % 2, by omega⟩

/-- In these machines two zero wires suffice to flush the state. -/
def flush (c : Nat) (q : State) : Nat := out c q 0 + 2 * out c (next c q 0) 0

/-- The zero-input recurrence ensures that the two-bit flush agrees with
the infinite scan, including at all subsequent zero wires. -/
def Flushes (c : Nat) : Prop :=
  ∀ q : State, flush c q = out c q 0 + 2 * flush c (next c q 0)

instance (c : Nat) : Decidable (Flushes c) := by unfold Flushes; infer_instance

def scan (c : Nat) (q : State) (x : Nat) : Nat :=
  if x = 0 then flush c q
  else out c q (low x) + 2 * scan c (next c q (low x)) (x/2)
termination_by x
decreasing_by omega

theorem scan_zero (c : Nat) (q : State) : scan c q 0 = flush c q := by
  rw [scan, if_pos rfl]

theorem scan_step {c : Nat} (hf : Flushes c) (q : State) (x : Nat) :
    scan c q x = out c q (low x) + 2 * scan c (next c q (low x)) (x/2) := by
  by_cases h : x = 0
  · subst x
    rw [scan_zero, Nat.zero_div, scan_zero]
    exact hf q
  · rw [scan, if_neg h]

def tick (c x : Nat) : Nat := scan c 0 x / 2

theorem tick_step {c : Nat} (hf : Flushes c) (x : Nat) :
    tick c x = scan c (next c 0 (low x)) (x/2) := by
  unfold tick
  rw [scan_step hf]
  have h : out c 0 (low x) < 2 := Nat.mod_lt _ (by decide)
  omega

def run (c x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick c (run c x t)

def NoRepeat (c x : Nat) : Prop :=
  ∀ i j, i < j → run c x i ≠ run c x j

/-- The orbit eventually leaves each finite bank of wires for good. -/
def Escapes (c x : Nat) : Prop :=
  ∀ bound, ∃ t, ∀ s, t ≤ s → bound < run c x s

theorem NoRepeat.escapes {c x : Nat} (h : NoRepeat c x) : Escapes c x := by
  have avoids (k : Nat) : ∃ t, ∀ s, t ≤ s → run c x s ≠ k := by
    by_cases hit : ∃ i, run c x i = k
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨i+1, fun s hs => Ne.symm (h i s hs)⟩
    · exact ⟨0, fun s _ e => hit ⟨s,e⟩⟩
  intro bound
  induction bound with
  | zero =>
    obtain ⟨t, ht⟩ := avoids 0
    exact ⟨t, fun s hs => Nat.pos_of_ne_zero (ht s hs)⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := avoids (k+1)
    obtain ⟨u, hu⟩ := ih
    refine ⟨max t u, fun s hs => ?_⟩
    have := ht s (by omega)
    have := hu s (by omega)
    omega

/-! ## A six-row test for strict numerical increase -/

/-- A credit `w` certifies `scan q x ≥ 2*x + w q`. The initial
credit must cover at least one unit after dropping the low wire. -/
def Increases (c : Nat) (w : State → Nat) : Prop :=
  Flushes c ∧ 2 ≤ w 0 ∧
  (∀ q : State, w q ≤ flush c q) ∧
  (∀ (q : State) (b : Bit), 2*b.val + w q ≤ out c q b + 2*w (next c q b))

instance (c : Nat) (w : State → Nat) : Decidable (Increases c w) := by
  unfold Increases
  infer_instance

theorem Increases.bound {c : Nat} {w : State → Nat} (h : Increases c w)
    (x : Nat) (q : State) : 2*x + w q ≤ scan c q x := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      rw [scan_zero, Nat.mul_zero, Nat.zero_add]
      exact h.2.2.1 q
    · have hi := ih (x/2) (by omega) (next c q (low x))
      have hr := h.2.2.2 q (low x)
      have hl : (low x).val = x % 2 := rfl
      rw [scan_step h.1]
      omega

theorem Increases.strict {c : Nat} {w : State → Nat} (h : Increases c w)
    (x : Nat) : x < tick c x := by
  have := h.bound x 0
  have := h.2.1
  unfold tick
  omega

theorem Increases.noRepeat {c : Nat} {w : State → Nat} (h : Increases c w)
    (x : Nat) : NoRepeat c x := by
  suffices ∀ i j, i < j → run c x i < run c x j from
    fun i j hij => Nat.ne_of_lt (this i j hij)
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij
    rw [run]
    have step := h.strict (run c x j)
    by_cases he : i = j
    · subst i; exact step
    · exact Nat.lt_trans (ih (by omega)) step

def credit (q : State) : Nat := 2 - q.val

theorem increasing_certificate (c : Nat)
    (hc : c = 20918 ∨ c = 20924 ∨ c = 21566 ∨ c = 21567) :
    Increases c credit := by
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem increasing_escapes (c : Nat)
    (hc : c = 20918 ∨ c = 20924 ∨ c = 21566 ∨ c = 21567) (x : Nat) :
    Escapes c x :=
  ((increasing_certificate c hc).noRepeat x).escapes

/-! ## Recovering the dropped bit from parity -/

/-- Parity of the number of true bits, folded from low to high. -/
def parity (x : Nat) : Nat :=
  if x = 0 then 0 else (x%2 + parity (x/2)) % 2
termination_by x
decreasing_by omega

theorem parity_step (x : Nat) : parity x = (x%2 + parity (x/2)) % 2 := by
  by_cases hx : x = 0
  · subst x
    have h : parity 0 = 0 := by rw [parity, if_pos rfl]
    rw [Nat.zero_div, h]
  · rw [parity, if_neg hx]

/-- Each state emits distinct bits on distinct inputs. The labels `p`
track the parity emitted from each state and distinguish the branches
taken on the first input bit. -/
def Recoverable (c : Nat) (p : State → Nat) : Prop :=
  Flushes c ∧
  (∀ (q : State) (b d : Bit), out c q b = out c q d → b = d) ∧
  (∀ q : State, parity (flush c q) = p q) ∧
  (∀ (q : State) (b : Bit), (out c q b + p (next c q b)) % 2 = p q) ∧
  (∀ b d : Bit, p (next c 0 b) = p (next c 0 d) → b = d)

instance (c : Nat) (p : State → Nat) : Decidable (Recoverable c p) := by
  unfold Recoverable
  infer_instance

theorem Recoverable.scan_parity {c : Nat} {p : State → Nat} (h : Recoverable c p)
    (x : Nat) (q : State) : parity (scan c q x) = p q := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      rw [scan_zero]
      exact h.2.2.1 q
    · have hi := ih (x/2) (by omega) (next c q (low x))
      have hn : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
      have e := scan_step h.1 q x
      have lo : scan c q x % 2 = out c q (low x) := by omega
      have up : scan c q x / 2 = scan c (next c q (low x)) (x/2) := by omega
      rw [parity_step, lo, up, hi]
      exact h.2.2.2.1 q (low x)

theorem Recoverable.scan_injective {c : Nat} {p : State → Nat} (h : Recoverable c p)
    (q : State) (x y : Nat) (eq : scan c q x = scan c q y) : x = y := by
  by_cases hz : x+y = 0
  · omega
  · rw [scan_step h.1 q x, scan_step h.1 q y] at eq
    have hx : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have hy : out c q (low y) < 2 := Nat.mod_lt _ (by decide)
    have bit := h.2.1 q (low x) (low y) (by omega)
    rw [bit] at eq
    have hi := h.scan_injective (next c q (low y)) (x/2) (y/2) (by omega)
    have lo : x % 2 = y % 2 := congrArg Fin.val bit
    omega
termination_by x+y
decreasing_by omega

theorem Recoverable.injective {c : Nat} {p : State → Nat} (h : Recoverable c p)
    (x y : Nat) (eq : tick c x = tick c y) : x = y := by
  rw [tick_step h.1, tick_step h.1] at eq
  have tag := congrArg parity eq
  rw [h.scan_parity, h.scan_parity] at tag
  have bit := h.2.2.2.2 _ _ tag
  rw [bit] at eq
  have hi := h.scan_injective _ _ _ eq
  have lo : x % 2 = y % 2 := congrArg Fin.val bit
  omega

/-- A set of states with a positive flush. Along any path of zero
outputs the scan stays in the set. Both first-bit branches must enter it. -/
def OmitsZero (c : Nat) (live : State → Bool) : Prop :=
  Flushes c ∧
  (∀ b : Bit, live (next c 0 b) = true) ∧
  (∀ q : State, live q = true → 0 < flush c q) ∧
  (∀ (q : State) (b : Bit), live q = true → out c q b = 0 → live (next c q b) = true)

instance (c : Nat) (live : State → Bool) : Decidable (OmitsZero c live) := by
  unfold OmitsZero
  infer_instance

theorem OmitsZero.positive {c : Nat} {live : State → Bool} (h : OmitsZero c live)
    (x : Nat) : 0 < tick c x := by
  have aux (y : Nat) (q : State) (hq : live q = true) : 0 < scan c q y := by
    induction y using Nat.strongRecOn generalizing q with
    | ind y ih =>
      by_cases hz : y = 0
      · subst y
        rw [scan_zero]
        exact h.2.2.1 q hq
      · rw [scan_step h.1]
        by_cases ho : out c q (low y) = 0
        · have := ih (y/2) (by omega) _ (h.2.2.2 _ _ hq ho)
          omega
        · omega
  rw [tick_step h.1]
  exact aux _ _ (h.2.1 _)

theorem Recoverable.noRepeat {c : Nat} {p : State → Nat} {live : State → Bool}
    (h : Recoverable c p) (hz : OmitsZero c live) : NoRepeat c 0 := by
  intro i
  induction i with
  | zero =>
    rintro (_ | j) hj
    · omega
    · rw [run, run]
      exact Nat.ne_of_lt (hz.positive _)
  | succ i ih =>
    rintro (_ | j) hj
    · omega
    · rw [run, run]
      exact fun eq => ih j (by omega) (h.injective _ _ eq)

theorem parity_certificate : Recoverable 29127 (fun q => q.val % 2) := by
  decide +kernel

theorem positive_certificate : OmitsZero 29127 (fun q => q != 2) := by
  decide

theorem parity_escapes : Escapes 29127 0 :=
  (parity_certificate.noRepeat positive_certificate).escapes

end SmallMachineSlow
