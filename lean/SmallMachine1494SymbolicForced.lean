import SmallMachine1494Symbolic

/-!
# Checking compulsory factors at arbitrary height thresholds

Each cell gives the high row, filter state, a known suffix of the
labels read so far and one destination hint per control. Unless a
transition rejects or completes the pattern, its hint must point to
a listed cell with the actual next row and filter state and a suffix
of the known labels. Neither the generator nor its choice of suffixes
is trusted. The earlier four-level tests in SymbolicBound are special
cases of this argument.
-/

namespace SmallMachine1494Symbolic.Forced
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

/-- (high row, filter state, suffix, branch 0 index, branch 1 index). -/
abbrev Cell := Nat × Nat × List Tag × Nat × Nat

/-- Optional compact hint format, starting at the least significant end.
Each 128-bit cell uses 48 bits for the row, 16 for the state, 16 for
the length of a prefix of the pattern, and 24 for each destination.
All claims are checked after decoding. -/
def packed (pat : List Tag) (data i : Nat) : Cell :=
  let c := data >>> (128*i)
  (c % 2^48, (c >>> 48) % 2^16, pat.take ((c >>> 64) % 2^16),
    (c >>> 80) % 2^24, (c >>> 104) % 2^24)

private def all : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | i+1, f => f i && all i f

private def edge (step : Nat → Tag → Nat) (dead : Nat) (pat : List Tag)
    (n : Nat) (cells : Nat → Cell) (c : Cell) (b : Bit) : Bool :=
  let t := tag (low c.1) b
  let q := step c.2.1 t
  let known := c.2.2.1 ++ [t]
  let j := if b.val == 0 then c.2.2.2.1 else c.2.2.2.2
  let dest := cells j
  q == dead || pat.isSuffixOf known ||
    (j < n && dest.1 == g (state b) c.1 && dest.2.1 == q && dest.2.2.1.isSuffixOf known)

/-- The first cell is the initial configuration. A destination index
is ignored only for transitions that reject or finish the pattern. -/
def check (step : Nat → Tag → Nat) (dead H : Nat) (pat : List Tag)
    (n : Nat) (cells : Nat → Cell) : Bool :=
  let start := cells 0
  0 < n && start.1 == 0 && start.2.1 == 0 && start.2.2.1 == [] &&
    all n (fun i =>
      let c := cells i
      c.1 < H && edge step dead pat n cells c 0 && edge step dead pat n cells c 1)

private theorem all_sound {n : Nat} {f : Nat → Bool} (h : all n f = true)
    (i : Nat) (lt : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    by_cases eq : i = n
    · exact eq.symm ▸ h.1
    exact ih h.2 (by omega)

variable {step : Nat → Tag → Nat} {dead H n : Nat} {pat : List Tag} {cells : Nat → Cell}

private theorem read_edge {c : Cell} {t : Tag} (source : low c.1 = parity t)
    (ok : edge step dead pat n cells c (choice t) = true) :
    step c.2.1 t = dead ∨ pat.isSuffixOf (c.2.2.1 ++ [t]) = true ∨
      ∃ j, j < n ∧ (cells j).1 = g (state (choice t)) c.1 ∧
        (cells j).2.1 = step c.2.1 t ∧
        (cells j).2.2.1.isSuffixOf (c.2.2.1 ++ [t]) = true := by
  have recover : ∀ a : Tag, tag (parity a) (choice a) = a := by decide +kernel
  simp only [edge, source, recover, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  rcases ok with (bad | hit) | ⟨⟨⟨lt, value⟩, eq⟩, suffix⟩
  · exact .inl bad
  · exact .inr (.inl hit)
  · exact .inr (.inr ⟨_, lt, value, eq, suffix⟩)

private theorem reject (absorbing : ∀ t, step dead t = dead) (w : List Tag) :
    w.foldl step dead = dead := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [List.foldl_cons, absorbing t, ih]

/-- Any path from zero reaching the threshold and passing the supplied
filter must contain the pattern. This argument needs only an absorbing
dead state, not an interpretation of the filter as a lift test. -/
theorem forces (absorbing : ∀ t, step dead t = dead)
    (checked : check step dead H pat n cells = true) {w : List Tag} {z : Nat}
    (path : Path 0 w z) (big : H ≤ z) (ok : w.foldl step 0 ≠ dead) :
    ∃ x y, w = x ++ pat ++ y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨pos, row⟩, start⟩, empty⟩, table⟩ := checked
  suffices aux : ∀ i, i < n → Path (cells i).1 w z → w.foldl step (cells i).2.1 ≠ dead →
      ∃ x y, (cells i).2.2.1 ++ w = x ++ pat ++ y by
    simpa only [empty, List.nil_append] using
      aux 0 pos (row.symm ▸ path) (start.symm ▸ ok)
  clear path ok
  induction w with
  | nil =>
    intro i hi h _
    have below := all_sound table i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at below
    rw [Path] at h
    exact False.elim ((Nat.not_lt_of_ge big) (h ▸ below.1.1))
  | cons t w ih =>
    intro i hi h live
    have both := all_sound table i hi
    simp only [Bool.and_eq_true] at both
    have good : edge step dead pat n cells (cells i) (choice t) = true := by
      rcases (by decide +kernel : ∀ b : Bit, b = 0 ∨ b = 1) (choice t) with e | e
      · rw [e]; exact both.1.2
      · rw [e]; exact both.2
    rw [Path] at h
    rw [List.foldl_cons] at live
    rcases read_edge h.1 good with bad | hit | ⟨j, hj, val, eq, suffix⟩
    · rw [bad, reject absorbing] at live
      exact False.elim (live rfl)
    · obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.mp hit
      exact ⟨x, w, by rw [hx, List.append_assoc]; rfl⟩
    · obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.mp suffix
      obtain ⟨a, b, hab⟩ := ih j hj (val.symm ▸ h.2) (eq.symm ▸ live)
      refine ⟨x ++ a, b, ?_⟩
      rw [show (cells i).2.2.1 ++ t :: w = ((cells i).2.2.1 ++ [t]) ++ w by simp,
        ← hx, List.append_assoc, hab]
      simp [List.append_assoc]

-- A single cell suffices for the first departure from zero. The filter
-- below never rejects, so this example applies to every such path.
example {w : List Tag} {z : Nat} (path : Path 0 w z) (big : 1 ≤ z) :
    ∃ x y, w = x ++ [1] ++ y := by
  let stay : Nat → Tag → Nat := fun q _ => q
  have checked : check stay 1 1 [1] 1 (packed [1] 0) = true := by
    unfold stay
    decide +kernel
  have live : w.foldl stay 0 = 0 := by
    clear path
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact forces (fun _ => rfl) checked path big (by rw [live]; decide)

-- Replacing the claimed factor by 0 leaves the departure unaccounted for.
example : check (fun q _ => q) 1 1 [0] 1 (packed [0] 0) = false := by
  decide +kernel

end SmallMachine1494Symbolic.Forced
