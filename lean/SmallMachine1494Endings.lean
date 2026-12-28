import SmallMachine1494Merging

/-!
# Arbitrary strip widths and the 291 endings for fifteen cells of 1494

This generalizes Claude’s four-cell suffix split in SmallMachine1494Boundary.
At width m+d, the first m observations traverse d+1 complete cells.
The remaining d observations form a fresh triangle on the d bits left
there. Its high bit need not be one. We enumerate all such triangles,
merging duplicate words after each new bit.
-/

namespace SmallMachine1494.Endings
open SmallMachineSlow SmallMachineGrowth

def extend (w : List State) (b : Bit) := through (w ++ [0]) b

def strip (w : List State) (bs : List Bit) := bs.foldl through w

theorem strip_length (w : List State) (bs : List Bit) : (strip w bs).length = w.length := by
  unfold strip
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, Boundary.through_length]

/-- The list after d extensions by arbitrary bits, including high zeros. -/
def endings : Nat → List (List State)
  | 0 => [[]]
  | d+1 => ((endings d).flatMap fun v => [extend v 0, extend v 1]).eraseDups

theorem mem_succ (v : List State) (d : Nat) :
    v ∈ endings (d+1) ↔ ∃ u ∈ endings d, ∃ b, v = extend u b := by
  rw [endings, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ⟨u, hu, 0, h⟩
    · exact ⟨u, hu, 1, h⟩
  · rintro ⟨u, hu, b, rfl⟩
    refine ⟨u, hu, ?_⟩
    rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b with rfl | rfl <;> simp

private theorem feed_append (u v : List State) (b : Nat) :
    (feed 1494 (u ++ v) b).1 =
      (feed 1494 u b).1 ++ (feed 1494 v (feed 1494 u b).2).1 := by
  induction u generalizing b with
  | nil => rfl
  | cons q u ih => simp only [List.cons_append, feed, ih]

private theorem start_step (x n : Nat) :
    start 1494 x (n+1) = extend (start 1494 x n) (low (x / 2^n)) := by
  rw [extend, through, feed_append]
  rfl

private theorem start_length (x n : Nat) : (start 1494 x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start_step, extend, Boundary.through_length, List.length_append, ih]; rfl

private theorem start_pad (x n y : Nat) :
    start 1494 (x + 2^n*y) n = start 1494 x n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [start_step, start_step x, Nat.pow_succ, Nat.mul_assoc, ih,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    have eq : low (x / 2^n + 2*y) = low (x / 2^n) :=
      Fin.ext (Nat.add_mul_mod_self_left ..)
    rw [eq]

theorem start_mem (x d : Nat) : start 1494 x d ∈ endings d := by
  induction d with
  | zero => exact List.mem_cons_self
  | succ d ih => exact (mem_succ _ _).mpr ⟨_, ih, _, start_step x d⟩

/-- Exactness for arbitrary *padded* inputs of d bits. -/
theorem mem_iff (v : List State) (d : Nat) :
    v ∈ endings d ↔ ∃ x < 2^d, start 1494 x d = v := by
  refine ⟨?_, ?_⟩
  · induction d generalizing v with
    | zero =>
      intro h
      simp [endings] at h
      exact ⟨0, by decide, h.symm⟩
    | succ d ih =>
      intro h
      obtain ⟨u, hu, b, rfl⟩ := (mem_succ _ _).mp h
      obtain ⟨x, hx, rfl⟩ := ih _ hu
      refine ⟨x + 2^d*b.val, ?_, ?_⟩
      · rw [Nat.pow_succ]
        rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b with rfl | rfl <;> simp <;> omega
      · rw [start_step, start_pad, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hx, Nat.zero_add,
          show low b.val = b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]
  · rintro ⟨x, _, rfl⟩
    exact start_mem x d

theorem endings_nodup (d : Nat) : (endings d).Nodup := by
  cases d with
  | zero => simp [endings]
  | succ d => rw [endings]; exact eraseDups_nodup _

/-- Split the running scanners into two parts. The older scans pass
their last bit to the younger scans, whose triangle grows by one bit. -/
private theorem extend_split {x n : Nat} {u v : List State}
    (h : start 1494 x n = u ++ v) :
    ∃ b c : Bit, start 1494 x (n+1) = through u b ++ extend v c := by
  rw [start_step, h, extend, List.append_assoc]
  let b := low (x / 2^n)
  exact ⟨b, ⟨_, feed_bit 1494 u b.val b.isLt⟩, feed_append u (v ++ [0]) b.val⟩

/-- Any width m+d supplies a valid m-letter input to a (d+1)-cell strip.
The ending need not be independent of that input. We only use coverage. -/
theorem split_at (x m d : Nat) :
    ∃ (w : List State) (bs : List Bit) (v : List State),
      SmallMachine1494Gap.Valid none w ∧ w.length = m ∧ bs.length = d+1 ∧ v ∈ endings d ∧
      start 1494 x (m+d) = strip w bs ++ v := by
  induction d with
  | zero =>
    cases m with
    | zero => exact ⟨[], [0], [], trivial, rfl, rfl, List.mem_cons_self, rfl⟩
    | succ m =>
      refine ⟨start 1494 x m ++ [0], [low (x / 2^m)], [],
        SmallMachine1494Gap.valid_column x m, ?_, rfl, List.mem_cons_self, ?_⟩
      · rw [List.length_append, start_length]; rfl
      · rw [List.append_nil]; exact start_step x m
  | succ d ih =>
    obtain ⟨w, bs, v, valid, hw, hbs, hv, e⟩ := ih
    obtain ⟨b, c, step⟩ := extend_split e
    refine ⟨w, bs ++ [b], extend v c, valid, hw, ?_, (mem_succ _ _).mpr ⟨v, hv, c, rfl⟩, ?_⟩
    · rw [List.length_append, hbs]; rfl
    · rw [strip, List.foldl_append]; exact step

/-- All possible fourteen-letter triangles, allowing leading zero bits. -/
def tails : List (List State) := endings 14

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tails_length : tails.length = 291 := by decide +kernel

theorem tails_nodup : tails.Nodup := endings_nodup 14

theorem split_column (x m : Nat) :
    ∃ (w : List State) (bs : List Bit) (v : List State),
      SmallMachine1494Gap.Valid none w ∧ w.length = m ∧ bs.length = 15 ∧ v ∈ tails ∧
      start 1494 x (m+14) = strip w bs ++ v :=
  split_at x m 14

end SmallMachine1494.Endings
