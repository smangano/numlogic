import SmallMachineBound

/-!
# Scanner 10134 conserves triples and bounds their separation

Words are read low end first. Before the first emission is discarded,
the scanner replaces a zero by Z = 0 and three bits 1bc by U = 101 or
V = 111. Deleting one bit and scanning again changes the tiling. The
unfinished input to the parser records whether a triple is still owed.
-/

namespace SmallMachine10134
open SmallMachineSlow SmallMachineBound

theorem flushes : Flushes 10134 := by decide +kernel

def raw (x : Nat) := scan 10134 0 x

theorem raw_zero : raw 0 = 0 := by decide +kernel

theorem raw_even (x : Nat) (h : x%2 = 0) :
    raw x = 2 * raw (x/2) := by
  unfold raw
  rw [scan_step flushes, show low x = 0 from Fin.ext h]
  exact Nat.zero_add _

theorem raw_odd (x : Nat) (h : x%2 = 1) :
    raw x = (if x/2%2 = 0 then 7 else 5) + 8 * raw (x/8) := by
  have stateB : ∀ b : Bit, next 10134 1 b = 2 ∧ out 10134 1 b = 1 - b.val :=
    by decide +kernel
  have stateC : ∀ b : Bit, next 10134 2 b = 0 ∧ out 10134 2 b = 1 :=
    by decide +kernel
  unfold raw
  rw [scan_step flushes, show low x = 1 from Fin.ext h]
  change 1 + 2 * scan 10134 1 (x/2) = _
  rw [scan_step flushes, (stateB _).1, (stateB _).2, scan_step flushes,
      (stateC _).1, (stateC _).2, show x/2/2/2 = x/8 by omega]
  have : (low (x/2)).val = x/2%2 := rfl
  split <;> omega

inductive Tile where
  | Z | U | V
  deriving DecidableEq, Repr

open Tile

def value : List Tile → Nat
  | [] => 0
  | Z :: ts => 2 * value ts
  | U :: ts => 5 + 8 * value ts
  | V :: ts => 7 + 8 * value ts

def parse (x : Nat) : List Tile :=
  if x = 0 then []
  else if x%2 = 0 then Z :: parse (x/2)
  else (if x/2%2 = 0 then V else U) :: parse (x/8)
termination_by x
decreasing_by all_goals omega

theorem value_parse (x : Nat) : value (parse x) = raw x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [parse]
    split
    · subst x; exact raw_zero.symm
    split
    · rename_i h
      rw [raw_even x h, value, ih _ (by omega)]
    · rw [raw_odd x (by omega)]
      split <;> rw [value, ih _ (by omega)]

/-- The unprocessed low bits are empty, 1, 11 or 10 in scan order. -/
inductive Pending where
  | p | q | r | s
  deriving DecidableEq, Repr

open Pending

def prepend : Pending → Nat → Nat
  | p, n => n
  | q, n => 1 + 2*n
  | r, n => 3 + 4*n
  | s, n => 1 + 4*n

/-- The empty-list cases finish the partial triple with zeros. -/
def resume : Pending → List Tile → List Tile
  | p, [] => []
  | q, [] => [V]
  | r, [] => [U]
  | s, [] => [V]
  | p, Z :: ts => Z :: resume p ts
  | p, U :: ts => V :: resume p ts
  | p, V :: ts => U :: resume p ts
  | q, Z :: ts => resume s ts
  | q, U :: ts => U :: resume q ts
  | q, V :: ts => U :: resume q ts
  | r, Z :: ts => U :: resume p ts
  | r, U :: ts => U :: Z :: resume q ts
  | r, V :: ts => U :: resume r ts
  | s, Z :: ts => V :: resume p ts
  | s, U :: ts => V :: Z :: resume q ts
  | s, V :: ts => V :: resume r ts

def retile : List Tile → List Tile
  | [] => []
  | Z :: ts => resume p ts
  | U :: ts => Z :: resume q ts
  | V :: ts => resume r ts

/-- Each of the twelve entries is checked against the whole scan on
an arbitrary remaining high word, including all four endings. -/
theorem value_resume (ts : List Tile) (a : Pending) :
    value (resume a ts) = raw (prepend a (value ts)) := by
  induction ts generalizing a with
  | nil => cases a <;> decide +kernel
  | cons t ts ih =>
    cases a <;> cases t <;> simp only [resume, value, ih, prepend]
    · rw [raw_even (2 * _) (by omega), show 2 * value ts / 2 = value ts by omega]
    · rw [raw_odd (5 + _) (by omega), if_pos (by omega),
          show (5 + 8 * value ts) / 8 = value ts by omega]
    · rw [raw_odd (7 + _) (by omega), if_neg (by omega),
          show (7 + 8 * value ts) / 8 = value ts by omega]
    · congr 1; omega
    all_goals
      conv => rhs; rw [raw_odd _ (by omega)]
      first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      try conv => rhs; arg 2; arg 2; rw [raw_even _ (by omega)]
      congr 4 <;> omega

theorem value_retile (ts : List Tile) :
    value (retile ts) = raw (value ts / 2) := by
  cases ts with
  | nil => exact raw_zero.symm
  | cons t ts =>
    cases t <;> simp only [retile, value, value_resume, prepend]
    · congr 1; omega
    · conv => rhs; rw [raw_even _ (by omega)]
      congr 2; omega
    · congr 1; omega

def triples : List Tile → Nat
  | [] => 0
  | Z :: ts => triples ts
  | U :: ts | V :: ts => triples ts + 1

/-- A nonempty pending prefix is owed exactly one output triple. -/
theorem triples_resume (ts : List Tile) (a : Pending) :
    triples (resume a ts) = triples ts + (if a = p then 0 else 1) := by
  induction ts generalizing a with
  | nil => cases a <;> rfl
  | cons t ts ih =>
    cases a <;> cases t <;> simp [resume, triples, ih]

theorem triples_retile (ts : List Tile) : triples (retile ts) = triples ts := by
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> simp [retile, triples, triples_resume]

/-- A Z tile must have a triple somewhere above it. This excludes
arbitrarily many invisible zeros at the high end. -/
def Canonical : List Tile → Prop
  | [] => True
  | Z :: ts => 0 < triples ts ∧ Canonical ts
  | U :: ts | V :: ts => Canonical ts

theorem canonical_parse (x : Nat) :
    Canonical (parse x) ∧ (0 < x → 0 < triples (parse x)) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [parse]
    split
    · subst x; simp [Canonical]
    split
    · obtain ⟨hc, ht⟩ := ih (x/2) (by omega)
      have := ht (by omega)
      simp [Canonical, triples, hc, this]
    · have := (ih (x/8) (by omega)).1
      split <;> simp [Canonical, triples, this]

private theorem canonical_resume (ts : List Tile) (h : Canonical ts) (a : Pending) :
    Canonical (resume a ts) := by
  induction ts generalizing a with
  | nil => cases a <;> trivial
  | cons t ts ih =>
    cases t <;> cases a <;>
      simp [resume, Canonical, triples_resume] at h ⊢ <;> solve
        | exact ih h _
        | exact ih h.2 _
        | exact ⟨h.1, ih h.2 _⟩

theorem canonical_retile (ts : List Tile) (h : Canonical ts) : Canonical (retile ts) := by
  cases ts with
  | nil => trivial
  | cons t ts =>
    cases t <;> simp [retile, Canonical, triples_resume] at h ⊢
    · exact canonical_resume _ h.2 _
    · exact canonical_resume _ h _
    · exact canonical_resume _ h _

private theorem pos_of_triple (ts : List Tile) (h : 0 < triples ts) : 0 < value ts := by
  induction ts with
  | nil => exact False.elim ((Nat.lt_irrefl 0) h)
  | cons t ts ih =>
    cases t <;> simp [value, triples] at h ⊢ <;> first | exact ih h | omega

theorem unique {ts us : List Tile} (ht : Canonical ts) (hu : Canonical us)
    (h : value ts = value us) : ts = us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      cases u <;> simp [value, Canonical] at h hu <;> try omega
      have := pos_of_triple us hu.1
      omega
  | cons t ts ih =>
    cases us with
    | nil =>
      cases t <;> simp [value, Canonical] at h ht
      have := pos_of_triple ts ht.1
      omega
    | cons u us =>
      cases t <;> cases u <;> simp only [value, Canonical] at h ht hu <;> try omega
      · rw [ih ht.2 hu.2 (by omega)]
      · rw [ih ht hu (by omega)]
      · rw [ih ht hu (by omega)]

/-- Stronger than equality of numerical values. The tile lists agree,
including all gaps and the boundary at the highest bit. -/
theorem parse_tick (x : Nat) : parse (tick 10134 x) = retile (parse x) := by
  apply unique (canonical_parse _).1 (canonical_retile _ (canonical_parse _).1)
  rw [value_parse, value_retile, value_parse]
  rfl

/-- Longest Z run, including d zeros immediately before this suffix. -/
def gap (d : Nat) : List Tile → Nat
  | [] => d
  | Z :: ts => gap (d+1) ts
  | U :: ts | V :: ts => max d (gap 0 ts)

theorem le_gap (d : Nat) (ts : List Tile) : d ≤ gap d ts := by
  induction ts generalizing d with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases t with
    | Z => exact Nat.le_trans (Nat.le_succ _) (ih (d+1))
    | U | V => exact Nat.le_max_left _ _

/-- After a return to p, old zero runs are copied. While pending,
every new zero is followed by a triple before another zero can appear.
Thus only in p must the preceding output gap j be bounded by the
preceding input gap i. -/
theorem gap_resume {m : Nat} (hm : 1 ≤ m) (ts : List Tile) (a : Pending)
    (i j : Nat) (hi : gap i ts ≤ m) (hj : j ≤ m) (hp : a = p → j ≤ i) :
    gap j (resume a ts) ≤ m := by
  induction ts generalizing a i j with
  | nil => cases a <;> simp [resume, gap, hj]
  | cons t ts ih =>
    cases a <;> cases t <;> simp [resume, gap, Nat.max_le] at hi hp ⊢
    · have hi' := Nat.le_trans (le_gap (i+1) ts) hi
      exact ih p (i+1) (j+1) hi (by omega) (by omega)
    · exact ⟨hj, ih p 0 0 hi.2 (by omega) (by simp)⟩
    · exact ⟨hj, ih p 0 0 hi.2 (by omega) (by simp)⟩
    · exact ih s (i+1) j hi hj (by simp)
    · exact ⟨hj, ih q 0 0 hi.2 (by omega) (by simp)⟩
    · exact ⟨hj, ih q 0 0 hi.2 (by omega) (by simp)⟩
    · exact ⟨hj, ih p (i+1) 0 hi (by omega) (by simp)⟩
    · exact ⟨hj, ih q 0 1 hi.2 hm (by simp)⟩
    · exact ⟨hj, ih r 0 0 hi.2 (by omega) (by simp)⟩
    · exact ⟨hj, ih p (i+1) 0 hi (by omega) (by simp)⟩
    · exact ⟨hj, ih q 0 1 hi.2 hm (by simp)⟩
    · exact ⟨hj, ih r 0 0 hi.2 (by omega) (by simp)⟩

theorem gap_retile {m : Nat} (hm : 1 ≤ m) (ts : List Tile) (ht : gap 0 ts ≤ m) :
    gap 0 (retile ts) ≤ m := by
  cases ts with
  | nil => exact Nat.zero_le _
  | cons t ts =>
    cases t <;> simp [gap, retile] at ht ⊢
    · exact gap_resume hm ts p 1 0 ht (by omega) (by simp)
    · exact gap_resume hm ts q 0 1 ht hm (by simp)
    · exact gap_resume hm ts r 0 0 ht (by omega) (by simp)

/-- An initial run of d zeros and the next triple fit in one block of
m + 3 bits. The higher suffix has already been bounded separately. -/
private theorem block_lt {d m n v : Nat} (hd : d ≤ m) (hv : v < 2^(n*(3+m)))
    {b : Nat} (hb : b < 8) : 2^d * (b + 8*v) < 2^((n+1)*(3+m)) := by
  calc
    _ ≤ 2^m * (b + 8*v) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)
    _ < 2^m * (8 * 2^(n*(3+m))) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    _ = _ := by
      rw [show (n+1)*(3+m) = m+(3+n*(3+m)) by rw [Nat.add_mul, Nat.one_mul]; omega,
          Nat.pow_add, Nat.pow_add 2 3]

/-- Multiplication by 2^d accounts for preceding zeros. Even a string
of trailing zero tiles represents the same zero above the last triple. -/
theorem value_lt {m d : Nat} (ts : List Tile) (h : gap d ts ≤ m) :
    2^d * value ts < 2^(triples ts * (3+m)) := by
  induction ts generalizing d with
  | nil => simp [value, triples]
  | cons t ts ih =>
    cases t with
    | Z =>
      rw [gap] at h
      have step := ih h
      rw [Nat.pow_succ, Nat.mul_assoc] at step
      exact step
    | U | V =>
      rw [gap, Nat.max_le] at h
      have step := ih h.2
      rw [Nat.pow_zero, Nat.one_mul] at step
      rw [triples, value]
      exact block_lt h.1 step (by decide)

theorem count_invariant (x t : Nat) :
    triples (parse (run 10134 x t)) = triples (parse x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, parse_tick, triples_retile, ih]

theorem gap_bound (x t : Nat) :
    gap 0 (parse (run 10134 x t)) ≤ max 1 (gap 0 (parse x)) := by
  induction t with
  | zero => exact Nat.le_max_right _ _
  | succ t ih =>
    rw [run, parse_tick]
    exact gap_retile (Nat.le_max_left _ _) _ ih

/-- This bounds the whole output before dropping the first emission,
including when x = 0. The exponent depends only on the starting word. -/
theorem raw_bound (x t : Nat) :
    raw (run 10134 x t) < 2^(triples (parse x) * (3 + max 1 (gap 0 (parse x)))) := by
  have h := value_lt _ (gap_bound x t)
  rw [Nat.pow_zero, Nat.one_mul, count_invariant, value_parse] at h
  exact h

theorem bounded (x : Nat) : ∃ b, ∀ t, run 10134 x t ≤ b := by
  refine ⟨max x (2^(triples (parse x) * (3 + max 1 (gap 0 (parse x))))), ?_⟩
  intro t
  cases t with
  | zero => exact Nat.le_max_left _ _
  | succ t =>
    have h := raw_bound x t
    rw [run]
    change raw (run 10134 x t) / 2 ≤ _
    omega

theorem cycles : Cycles 10134 :=
  ⟨flushes, fun x => repeat_of_bounded (bounded x)⟩

end SmallMachine10134
