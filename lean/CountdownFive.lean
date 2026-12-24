import Std

/-!
# The five-state countdown example

Boolean words run from low bit to high bit. The empty word represents zero.
The scanner receives zeros forever after the input ends. Two extra bits
suffice to capture the whole output. See `notes/countdown-block-probe.md`.
-/

namespace CountdownFive

abbrev Bits := List Bool

def Canonical (x : Bits) : Prop := x = [] ∨ x.getLast? = some true

def trim (x : Bits) : Bits := (x.reverse.dropWhile Bool.not).reverse

theorem canonical_trim (x : Bits) : Canonical (trim x) := by
  unfold trim Canonical
  generalize x.reverse = w
  induction w with
  | nil => exact .inl rfl
  | cons b w ih =>
    cases b
    · exact ih
    · right
      rw [List.getLast?_reverse]
      rfl

theorem trim_of_canonical {x : Bits} (hx : Canonical x) : trim x = x := by
  rcases hx with rfl | h
  · rfl
  obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp [trim]

theorem trim_zero (x : Bits) : trim (x ++ [false]) = trim x := by
  simp [trim]

theorem trim_pad (x : Bits) (n : Nat) :
    trim (x ++ List.replicate n false) = trim x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc, trim_zero, ih]

theorem count_trim (x : Bits) : (trim x).count true = x.count true := by
  have aux (w : Bits) : (w.dropWhile Bool.not).count true = w.count true := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [List.dropWhile, ih]
  simp [trim, aux]

theorem empty_iff {x : Bits} (hx : Canonical x) : x = [] ↔ x.count true = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    rcases hx with e | last
    · exact e
    obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp at h

inductive State where
  | A | B | C | P | Q
  deriving DecidableEq

open State

/-- Next state and emitted bit. -/
def cell : State → Bool → State × Bool
  | A, false => (A, false)
  | A, true  => (B, false)
  | B, false => (C, false)
  | B, true  => (P, false)
  | C, b     => (C, b)
  | P, b     => (Q, b)
  | Q, false => (C, true)
  | Q, true  => (P, true)

def weight : State → Nat
  | A => 0
  | B | C => 1
  | P | Q => 2

theorem balance (s : State) (b : Bool) :
    weight (cell s b).1 + (cell s b).2.toNat = weight s + b.toNat := by
  cases s <;> cases b <;> rfl

def raw (s : State) : Bits → Bits
  | [] => [(cell s false).2, (cell (cell s false).1 false).2]
  | b :: xs => (cell s b).2 :: raw (cell s b).1 xs

/-- Any longer zero extension only adds silent output after the two flush bits. -/
theorem raw_pad (s : State) (x : Bits) (n : Nat) :
    raw s (x ++ List.replicate n false) = raw s x ++ List.replicate n false := by
  have one (q : State) (w : Bits) : raw q (w ++ [false]) = raw q w ++ [false] := by
    induction w generalizing q with
    | nil => cases q <;> rfl
    | cons b w ih => simp [raw, ih]
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc, one, ih, List.append_assoc]

def tick (x : Bits) : Bits := trim (raw A x).tail

theorem tick_pad (x : Bits) (n : Nat) : tick (x ++ List.replicate n false) = tick x := by
  have ne : raw A x ≠ [] := by cases x <;> simp [raw]
  rw [tick, raw_pad, List.tail_append_of_ne_nil ne, trim_pad, tick]

theorem canonical_tick (x : Bits) : Canonical (tick x) := canonical_trim _

@[simp] theorem tick_empty : tick [] = [] := rfl

-- Once A has been left, exactly one unit of weight remains in C after the flush.
private theorem raw_live (s : State) (hs : s ≠ A) (x : Bits) :
    (raw s x).count true + 1 = x.count true + weight s := by
  induction x generalizing s with
  | nil => cases s <;> first | contradiction | rfl
  | cons b xs ih =>
    have live : (cell s b).1 ≠ A := by cases s <;> cases b <;> simp_all [cell]
    have h := ih _ live
    have e := balance s b
    rw [raw, List.count_cons, List.count_cons]
    generalize (cell s b).2 = out at *
    cases b <;> cases out <;> simp [Bool.toNat] at e ⊢ <;> omega

private theorem raw_start (x : Bits) : (raw A x).count true = x.count true - 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simpa [raw, cell] using ih
    | true =>
      have h := raw_live B (by decide) xs
      simp [weight] at h
      simp [raw, cell, h]

/-- Dropping the always-zero first emission preserves the raw count. -/
theorem count_tick (x : Bits) : (tick x).count true = x.count true - 1 := by
  rw [tick, count_trim, ← raw_start]
  cases x with
  | nil => rfl
  | cons b xs => cases b <;> simp [raw, cell]

def run : Nat → Bits → Bits
  | 0, x => x
  | n+1, x => run n (tick x)

theorem canonical_run {x : Bits} (hx : Canonical x) (n : Nat) : Canonical (run n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (canonical_tick _)

theorem count_run (n : Nat) (x : Bits) : (run n x).count true = x.count true - n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [run, ih, count_tick]; omega

/-- Exact stopping time, including the empty input. -/
theorem reaches_zero_iff {x : Bits} (hx : Canonical x) (n : Nat) :
    run n x = [] ↔ x.count true ≤ n := by
  rw [empty_iff (canonical_run hx n), count_run, Nat.sub_eq_zero_iff_le]

theorem width_deadline {x : Bits} (hx : Canonical x) : run x.length x = [] :=
  (reaches_zero_iff hx _).mpr List.count_le_length

/-- The terminal test allows any positive return period. -/
def Cyclic (x : Bits) : Prop := ∃ d : Nat, 0 < d ∧ run d x = x

theorem cyclic_iff {x : Bits} (hx : Canonical x) : Cyclic x ↔ x = [] := by
  constructor
  · rintro ⟨d, hd, ret⟩
    have h := count_run d x
    rw [ret] at h
    exact (empty_iff hx).mpr (by omega)
  · rintro rfl
    exact ⟨1, by decide, rfl⟩

/-! ## The two block transfers from the SAT witness -/

def zeros (n : Nat) : Bits := List.replicate n false

/-- V = 11 when b is true, Z = 01 when b is false. -/
def pairs (b : Bool) : Nat → Bits
  | 0 => []
  | n+1 => b :: true :: pairs b n

theorem pairs_length (b : Bool) (n : Nat) : (pairs b n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs, ih, Nat.mul_succ]

theorem pairs_last (b : Bool) (n : Nat) : (pairs b (n+1)).getLast? = some true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (b :: true :: pairs b (n+1)).getLast? = _
    rw [List.getLast?_cons, List.getLast?_cons, ih]
    rfl

theorem count_pairs (n : Nat) : (pairs false n).count true = n := by
  induction n <;> simp_all [pairs]

theorem canonical_end (x : Bits) (b : Bool) (n : Nat) :
    Canonical (x ++ pairs b (n+1)) :=
  .inr (by rw [List.getLast?_append, pairs_last]; rfl)

private theorem raw_zeros (n : Nat) (x : Bits) :
    raw A (zeros n ++ x) = zeros n ++ raw A x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih

private theorem copy_pairs (b : Bool) (n : Nat) (x : Bits) :
    raw P (pairs b n ++ x) = pairs b n ++ raw P x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w => b :: true :: w) ih

private theorem flush_pairs (n : Nat) : raw P (pairs false n) = pairs false (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun w => false :: true :: w) ih

/-- With 2a+b ticks left the marker falls immediately after the 11 pairs. -/
def path (a b : Nat) : Bits := zeros b ++ (pairs true a ++ pairs false b)

theorem canonical_path (a b : Nat) : Canonical (path a b) := by
  cases b with
  | zero =>
    cases a with
    | zero => exact .inl rfl
    | succ a => simpa [path, pairs] using canonical_end [] true a
  | succ b =>
    unfold path
    rw [← List.append_assoc]
    exact canonical_end _ _ _

private theorem zeros_snoc (n : Nat) (w : Bits) :
    zeros n ++ false :: w = zeros (n+1) ++ w := by
  simp [zeros, List.replicate_succ']

/-- U^b V^(a+1) Z^b becomes U^(b+1) V^a Z^(b+1). -/
theorem transfer₁ (a b : Nat) : tick (path (a+1) b) = path a (b+1) := by
  have h : raw A (path (a+1) b) = false :: path a (b+1) := by
    rw [path, raw_zeros]
    change zeros b ++ false :: false :: raw P (pairs true a ++ pairs false b) = _
    rw [copy_pairs, flush_pairs, zeros_snoc, zeros_snoc]
    rfl
  rw [tick, h, List.tail_cons, trim_of_canonical (canonical_path _ _)]

/-- The real trajectory from 2(a+b) ones, after b ticks. -/
theorem path_run (a b : Nat) : run b (pairs true (a+b)) = path a b := by
  have last (n : Nat) (x : Bits) : run (n+1) x = tick (run n x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (tick x)
  induction b generalizing a with
  | zero => simp [run, path, pairs, zeros]
  | succ b ih =>
    rw [last, show a + (b+1) = a+1+b by omega, ih, transfer₁]

private theorem copy_after_B (n : Nat) :
    raw B (pairs false n) = pairs false n ++ [false, false] := by
  have copy (x : Bits) : raw C x = x ++ [false, false] := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (List.cons b) ih
  cases n with
  | zero => rfl
  | succ n => exact congrArg (fun w => false :: true :: w) (copy (pairs false n))

/-- U^(i+1) Y^k Z^(r+1) becomes U^i Y^(k+1) Z^r, with Y = 00.
The last surviving Z keeps the result canonical. -/
theorem transfer₂ (i k r : Nat) (hr : 0 < r) :
    tick (zeros (i+1) ++ (zeros (2*k) ++ pairs false (r+1))) =
      zeros i ++ (zeros (2*(k+1)) ++ pairs false r) := by
  rw [tick, raw_zeros, raw_zeros]
  change trim (zeros i ++ (zeros (2*k) ++ false :: false :: raw B (pairs false r))) = _
  rw [copy_after_B, zeros_snoc, zeros_snoc, Nat.mul_succ]
  have can : Canonical (zeros i ++ (zeros (2*k+2) ++ pairs false r)) := by
    rw [← List.append_assoc]
    cases r with
    | zero => omega
    | succ r => exact canonical_end _ _ _
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (zeros i) (zeros _)
    (pairs false r)]
  exact (trim_pad _ 2).trans (trim_of_canonical can)

end CountdownFive
