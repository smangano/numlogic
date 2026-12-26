import SmallMachineGrowth
import SmallMachineBound

/-!
# The word dynamics of table 1494

Formalization of Claude's argument in §6 of `notes/1494-columns.md`.
In the column above the input, pass the list of scanner states through
a cell initially holding zero. Add the newly started scanner A at the
right and discard all initial A's. We include the final scanner A in
the column convention here, even though `start` omits it.

A word represents the row obtained by feeding it zeros and dropping
the low bit. We prove the exact one-step identity and the equivalence
of boundedness for each word and its row. The converse uses all prefix
rows, since a small final row alone need not come from a short word.
-/

namespace SmallMachine1494Psi
open SmallMachineSlow SmallMachineGrowth SmallMachineBound
open SmallMachinePump (run_add)

def raw (w : List State) : List State := (feed 1494 w 0).1 ++ [0]
def strip (w : List State) : List State := w.dropWhile (· == 0)
def psi (w : List State) : List State := strip (raw w)
def row (w : List State) : Nat := stack 1494 w 0 / 2

def raws (w : List State) : Nat → List State
  | 0 => w
  | t+1 => raw (raws w t)

def orbit (w : List State) : Nat → List State
  | 0 => w
  | t+1 => psi (orbit w t)

theorem raws_succ (w : List State) (t : Nat) :
    raws w (t+1) = raw (raws w t) := rfl

theorem raws_add (w : List State) (s t : Nat) :
    raws w (s+t) = raws (raws w s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, raws_succ, ih, raws_succ]

theorem length_raw (w : List State) : (raw w).length = w.length + 1 := by
  have len (b : Nat) : (feed 1494 w b).1.length = w.length := by
    induction w generalizing b with
    | nil => rfl
    | cons q w ih => simp only [feed, List.length_cons, ih]
  simp only [raw, List.length_append, len, List.length_singleton]

theorem length_raws (w : List State) (t : Nat) :
    (raws w t).length = w.length + t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [raws_succ, length_raw, ih, Nat.add_assoc]

theorem psi_strip (w : List State) : psi (strip w) = psi w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    by_cases h : q = 0
    · subst q
      change psi (strip w) = strip (0 :: raw w)
      exact ih
    · have e : strip (q :: w) = q :: w := by simp [strip, h]
      rw [e]

theorem strip_raws (w : List State) (t : Nat) :
    strip (raws w t) = orbit (strip w) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, ← ih, psi_strip]
    rfl

theorem stack_strip (w : List State) :
    stack 1494 (strip w) 0 = stack 1494 w 0 := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    by_cases h : q = 0
    · subst q
      rw [show strip (0 :: w) = strip w by rfl, ih, stack, scan_zero]
      rfl
    · simp only [show strip (q :: w) = q :: w by simp [strip, h]]

private theorem flushes : Flushes 1494 := by decide +kernel

private theorem shifted (w : List State) :
    stack 1494 (feed 1494 w 0).1 0 = stack 1494 w 0 / 2 := by
  have e := stack_step flushes w 0
  have b := feed_bit 1494 w 0 (by decide)
  simp only [Nat.zero_mod, Nat.zero_div] at e
  omega

theorem row_raw (w : List State) : row (raw w) = tick 1494 (row w) := by
  rw [row, raw, stack_append, shifted]
  rfl

theorem row_raws (w : List State) (t : Nat) : row (raws w t) = run 1494 (row w) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [raws_succ, row_raw, ih, run]

theorem row_psi (w : List State) : row (psi w) = tick 1494 (row w) := by
  rw [psi, row, stack_strip]
  exact row_raw w

theorem row_orbit (w : List State) (t : Nat) : row (orbit w t) = run 1494 (row w) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, row_psi, ih, run]

theorem take_raw (w : List State) (k : Nat) (hk : k ≤ w.length) :
    (raw w).take k = (feed 1494 (w.take k) 0).1 := by
  have len : (feed 1494 w 0).1.length = w.length := by
    have := length_raw w
    simpa [raw] using this
  rw [raw, List.take_append_of_le_length (by omega)]
  clear len
  generalize (0 : Nat) = b
  induction k generalizing w b with
  | zero => simp only [List.take_zero, feed]
  | succ k ih =>
    cases w with
    | nil => simp at hk
    | cons q w =>
      simp only [List.take_succ_cons, feed]
      exact congrArg _ (ih w (Nat.le_of_succ_le_succ hk) _)

theorem stack_take_raws (w : List State) (t k : Nat) (hk : k ≤ w.length) :
    stack 1494 ((raws w t).take k) 0 = stack 1494 (w.take k) 0 / 2^t := by
  induction t with
  | zero => simp [raws]
  | succ t ih =>
    rw [raws_succ, take_raw _ _ (by rw [length_raws]; omega), shifted, ih,
      Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem length_strip_le (w : List State) : (strip w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons q w ih =>
    by_cases h : q = 0
    · subst q
      exact Nat.le_succ_of_le ih
    · simp [strip, h]

/-- If every one of the first k scans has zero output, then these
letters are all A and will disappear on stripping. -/
theorem stripped_prefix (w : List State) (k : Nat) (hk : k ≤ w.length)
    (zero : ∀ i ≤ k, stack 1494 (w.take i) 0 = 0) :
    (strip w).length + k ≤ w.length := by
  induction k generalizing w with
  | zero => exact length_strip_le w
  | succ k ih =>
    cases w with
    | nil => simp at hk
    | cons q w =>
      have first : scan 1494 q 0 = 0 := zero 1 (by omega)
      rw [scan_zero] at first
      have quiet : ∀ a : State, flush 1494 a = 0 → a = 0 := by decide +kernel
      have tail (i : Nat) (hi : i ≤ k) : stack 1494 (w.take i) 0 = 0 := by
        have e := zero (i+1) (by omega)
        rw [List.take_succ_cons, stack, scan_zero, first] at e
        exact e
      have bound := ih w (Nat.le_of_succ_le_succ hk) tail
      rw [quiet q first]
      exact Nat.succ_le_succ bound

/-- As new columns are processed an old prefix row only shrinks. The
only new prefix is the full word and gives the next integer row. -/
theorem prefix_rows_bounded (w : List State) {b : Nat}
    (init : ∀ k ≤ w.length, stack 1494 (w.take k) 0 ≤ b)
    (bound : ∀ t, 2 * run 1494 (row w) t + 1 ≤ b)
    (t k : Nat) (hk : k ≤ (raws w t).length) :
    stack 1494 ((raws w t).take k) 0 ≤ b := by
  induction t generalizing k with
  | zero => exact init k hk
  | succ t ih =>
    by_cases h : k ≤ (raws w t).length
    · rw [raws_succ, take_raw _ _ h, shifted]
      have := ih k h
      omega
    · rw [List.take_of_length_le (by rw [raws_succ, length_raw]; omega)]
      have e := bound (t+1)
      rw [← row_raws, row] at e
      omega

/-- Bound all prefix rows by 2^m. Processing m more columns erases
the whole current word, leaving at most the m new letters. -/
theorem strip_bound (w : List State) (m : Nat)
    (bound : ∀ t, ∀ k ≤ (raws w t).length, stack 1494 ((raws w t).take k) 0 < 2^m)
    (t : Nat) : (strip (raws w t)).length ≤ w.length + m := by
  by_cases ht : t < m
  · exact Nat.le_trans (length_strip_le _) (by rw [length_raws]; omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt ht)
  rw [raws_add]
  let v := raws w s
  have erased := stripped_prefix (raws v m) v.length (by rw [length_raws v m]; omega)
    (fun i hi => by
      rw [stack_take_raws v m i hi]
      exact Nat.div_eq_of_lt (bound s i hi))
  rw [length_raws v m] at erased
  change (strip (raws v m)).length ≤ _
  omega

private theorem scan_lt (a : State) (x n : Nat) (h : x < 2^n) :
    scan 1494 a x < 2^(n+2) := by
  induction n generalizing x a with
  | zero =>
    rw [show x = 0 by simp at h; exact h, scan_zero]
    exact (by decide +kernel : ∀ q : State, flush 1494 q < 4) a
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have v := ih (next 1494 a (low x)) (x/2) (by omega)
    have small : out 1494 a (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step flushes, show n+1+2 = n+2+1 by omega, Nat.pow_succ]
    omega

theorem stack_lt (w : List State) (x n : Nat) (h : x < 2^n) :
    stack 1494 w x < 2^(n+2*w.length) := by
  induction w generalizing x n with
  | nil => simpa [stack] using h
  | cons q w ih =>
    rw [stack, List.length_cons, show n + 2 * (w.length + 1) = n + 2 + 2*w.length by omega]
    exact ih _ _ (scan_lt q x n h)

def Bounded (w : List State) : Prop := ∃ b, ∀ t, (orbit w t).length ≤ b

def Repeats (x : Nat) : Prop := ∃ i j, i < j ∧ run 1494 x i = run 1494 x j

private theorem bound_of_repeat {x : Nat} (h : Repeats x) :
    ∃ b, ∀ t, run 1494 x t ≤ b := by
  obtain ⟨i,j,hij,eq⟩ := h
  obtain ⟨b,hb⟩ := finite_max (run 1494 x) j
  refine ⟨b, ?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < j
    · exact hb t h
    have e := ih (i + (t - j)) (by omega)
    rwa [run_add, eq, ← run_add, Nat.add_sub_of_le (by omega : j ≤ t)] at e

/-- Equivalence for a single arbitrary word, including words that no
real input realizes as a complete column. -/
theorem bounded_iff_repeats (w : List State) : Bounded w ↔ Repeats (row w) := by
  constructor
  · rintro ⟨b,hb⟩
    apply repeat_of_bounded
    refine ⟨2^(0+2*b), ?_⟩
    intro t
    rw [← row_orbit, row]
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans
      (Nat.le_of_lt (stack_lt (orbit w t) 0 0 (by decide)))
      (Nat.pow_le_pow_right (by decide) (by have := hb t; omega)))
  · intro h
    obtain ⟨b,hb⟩ := bound_of_repeat h
    obtain ⟨p,hp⟩ := finite_max (fun k => stack 1494 (w.take k) 0) (w.length+1)
    let m := max p (2*b+1)
    have bound (t k : Nat) (hk : k ≤ (raws w t).length) :
        stack 1494 ((raws w t).take k) 0 < 2^m := by
      apply Nat.lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := m))
      apply prefix_rows_bounded w _ _ t k hk
      · intro i hi
        exact Nat.le_trans (hp i (by omega)) (Nat.le_max_left _ _)
      · intro j
        have := hb j
        unfold m
        omega
    refine ⟨w.length + m, ?_⟩
    intro t
    cases t with
    | zero => exact Nat.le_add_right _ _
    | succ t =>
      have := strip_bound w m bound (t+1)
      rw [strip_raws] at this
      have same (s : Nat) : orbit (strip w) (s+1) = orbit w (s+1) := by
        induction s with
        | zero => exact psi_strip w
        | succ s ih => rw [orbit, ih, ← orbit]
      rwa [same] at this

/-- Read the actual integer orbit using the complete column, including
the new scanner A at the bottom. The represented row is at tick n+1. -/
theorem row_column {x n : Nat} (hx : x < 2^n) :
    row (start 1494 x n ++ [0]) = run 1494 x (n+1) := by
  have e := start_eq flushes x 0 n
  rw [Nat.mul_zero, Nat.add_zero, Nat.div_eq_of_lt hx, Nat.zero_add] at e
  rw [row, stack_append, run, e]
  rfl

theorem repeats_tail_iff (x n : Nat) : Repeats (run 1494 x n) ↔ Repeats x := by
  constructor
  · rintro ⟨i,j,hij,e⟩
    exact ⟨n+i,n+j,by omega,by rw [run_add, run_add, e]⟩
  · intro h
    obtain ⟨b,hb⟩ := bound_of_repeat h
    exact repeat_of_bounded ⟨b,fun t => by rw [← run_add]; exact hb _⟩

theorem bounded_column_iff {x n : Nat} (hx : x < 2^n) :
    Bounded (start 1494 x n ++ [0]) ↔ Repeats x := by
  rw [bounded_iff_repeats, row_column hx, repeats_tail_iff]

/-- Claude's §6 equivalence. It does not assert either side. -/
theorem cycles_iff_words : Cycles 1494 ↔ ∀ w, Bounded w := by
  constructor
  · exact fun h w => (bounded_iff_repeats w).mpr (h.2 (row w))
  · intro h
    exact ⟨flushes, fun x => (bounded_column_iff (Nat.lt_two_pow_self (n := x))).mp (h _)⟩

end SmallMachine1494Psi
