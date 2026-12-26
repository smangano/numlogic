import SmallMachine1494LateRecord
import SmallMachineCopyRaw

/-!
# Repeated blocks below a width record on 1494

Read the *output* of the raw scanner from low bits to high.  A zero resets
the state, and a one advances it modulo three.  Repeating a block of length
divisible by three thus repeats the same scanner state at every boundary
after the first copy.  Every surviving input block is identical and nonzero
if the output block was nonzero.

Undoing a shifted tick costs one copy, but moves the upper edge of the
remaining copies one bit higher.  After sufficiently many inverse steps this
would put a one at or above the record height.  This gives a restriction on
the final row alone, valid for every choice of the discarded bits.
-/

namespace SmallMachine1494RecordBlocks
open SmallMachineSlow SmallMachine1494Top SmallMachine1494Reserve
open SmallMachine1494LateRecord
open SmallMachineCopyRaw (hf scan_prefix)

/-- The state after reading m raw output bits of y, starting at s. -/
private def finish : Nat → Nat → State → State
  | 0, _, s => s
  | m+1, y, s => finish m (y/2) (if y%2 = 0 then 0 else s+1)

private theorem finish_mod (m y : Nat) (s : State) :
    finish m (y % 2^m) s = finish m y s := by
  induction m generalizing y s with
  | zero => rfl
  | succ m ih =>
    rw [finish, finish, Nat.pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod, ih]

private theorem scan_drop (m x : Nat) (s : State) :
    scan 1494 s x / 2^m =
      scan 1494 (finish m (scan 1494 s x) s) (x / 2^m) := by
  induction m generalizing x s with
  | zero => simp [finish]
  | succ m ih =>
    have step : ∀ (q : State) (a : Bit), next 1494 q a =
        if out 1494 q a = 0 then 0 else q+1 := by decide +kernel
    have small : out 1494 s (low x) < 2 := Nat.mod_lt _ (by decide)
    have a : scan 1494 s x / 2 = scan 1494 (next 1494 s (low x)) (x/2) := by
      rw [scan_step hf]; omega
    have b : scan 1494 s x % 2 = out 1494 s (low x) := by
      rw [scan_step hf]; omega
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
      finish, b, ← step, a, ih]

private theorem finish_cases (m y : Nat) :
    (∀ s t, finish m y s = finish m y t) ∨
    (∀ s, (finish m y s).val = (s.val+m)%3) := by
  induction m generalizing y with
  | zero => right; intro s; simp [finish, Nat.mod_eq_of_lt s.isLt]
  | succ m ih =>
    by_cases h : y % 2 = 0
    · left; intro s t; simp [finish,h]
    rcases ih (y/2) with same | shift
    · left; intro s t; rw [finish,finish]; apply same
    · right; intro s
      have add : (s+1).val = (s.val+1)%3 :=
        (by decide : ∀ r : State, (r+1).val = (r.val+1)%3) s
      rw [finish, if_neg h, shift, add, Nat.mod_add_mod]
      congr 1
      omega

private theorem finish_repeat {m : Nat} (triple : m%3 = 0) (b : Nat) (s : State) :
    finish m b (finish m b s) = finish m b s := by
  rcases finish_cases m b with same | shift
  · exact same _ _
  · apply Fin.ext
    rw [shift, Nat.add_mod, triple, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (Fin.isLt _)

/-- A nonempty closed pass with a nonzero output block cannot have
an all-zero input block. -/
private theorem closed_nonzero {m x b : Nat} {s : State}
    (pos : 0 < m) (nz : b ≠ 0) (outEq : scan 1494 s x % 2^m = b)
    (closed : finish m b s = s) : x % 2^m ≠ 0 := by
  intro z
  have out0 : scan 1494 s 0 % 2^m = b := by
    rw [← outEq]
    exact (scan_prefix _ _ _ _).mpr (by rw [z,Nat.zero_mod])
  have nz0 : scan 1494 s 0 ≠ 0 := by
    intro e
    rw [e,Nat.zero_mod] at out0
    exact nz out0.symm
  have loop := scan_drop m 0 s
  rw [← finish_mod m (scan 1494 s 0), out0, closed, Nat.zero_div] at loop
  exact Nat.ne_of_lt (Nat.div_lt_self (Nat.pos_of_ne_zero nz0)
    (Nat.one_lt_two_pow (Nat.ne_of_gt pos))) loop

/-- The k consecutive m-bit chunks at the low end of y all equal b.
The top copy can include padded zero bits. -/
def Copies (m b : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, y => y % 2^m = b ∧ Copies m b k (y / 2^m)

/-- Starting at a fixed state of the output block, all copies are kept. -/
private theorem closed_copies {m b : Nat} {s : State}
    (closed : finish m b s = s) (k x : Nat) (h : Copies m b k (scan 1494 s x)) :
    Copies m (x % 2^m) k x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    rw [Copies] at h ⊢
    obtain ⟨first, rest⟩ := h
    rw [scan_drop m, ← finish_mod m (scan 1494 s x), first, closed] at rest
    refine ⟨rfl, ?_⟩
    cases k with
    | zero => trivial
    | succ k =>
      have first' := (show scan 1494 s (x / 2^m) % 2^m = b ∧ _ from rest).1
      have eq := (scan_prefix m s _ _).mp (first.trans first'.symm)
      rw [eq]
      exact ih _ rest

/-- A repeated nonzero block, starting at offset l from the low end. -/
def Blocks (y l m k : Nat) : Prop :=
  ∃ b, b ≠ 0 ∧ Copies m b k (y / 2^l)

theorem Blocks.back {x l m k : Nat} (h : Blocks (tick 1494 x) l m (k+1))
    (pos : 0 < m) (triple : m%3 = 0) :
    Blocks x (l+1+m) m k := by
  obtain ⟨b,nz,h⟩ := h
  unfold tick at h
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', scan_drop, Copies] at h
  obtain ⟨first,rest⟩ := h
  let s := finish (l+1) (scan 1494 0 x) 0
  let z := x / 2^(l+1)
  change scan 1494 s z % 2^m = b at first
  change Copies m b k (scan 1494 s z / 2^m) at rest
  rw [scan_drop, ← finish_mod m (scan 1494 s z), first] at rest
  have loop := finish_repeat triple b s
  cases k with
  | zero => exact ⟨1,by decide, trivial⟩
  | succ k =>
    have eq := (show scan 1494 (finish m b s) (z / 2^m) % 2^m = b ∧ _ from rest).1
    refine ⟨z / 2^m % 2^m, closed_nonzero pos nz eq loop, ?_⟩
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    exact closed_copies loop _ _ rest

/-- The highest copy contains a one. -/
theorem Blocks.height {x l m k : Nat} (h : Blocks x l m (k+1)) :
    l + k*m < width x := by
  induction k generalizing l with
  | zero =>
    obtain ⟨b,nz,h⟩ := h
    rw [Copies] at h
    have first := h.1
    apply Nat.lt_of_not_ge
    intro short
    rw [Nat.zero_mul, Nat.add_zero] at short
    rw [Nat.div_eq_of_lt (width_le_iff.mp short), Nat.zero_mod] at first
    exact nz first.symm
  | succ k ih =>
    obtain ⟨b,nz,h⟩ := h
    rw [Copies, Nat.div_div_eq_div_mul, ← Nat.pow_add] at h
    have prev := ih (l := l+m) ⟨b,nz,h.2⟩
    rw [Nat.succ_mul]
    omega

/-- After undoing i ticks the highest surviving chunk begins i bits higher. -/
theorem Blocks.past {x s i l m k : Nat}
    (h : Blocks (run 1494 x (s+i)) l m (k+1)) (hi : i ≤ k)
    (pos : 0 < m) (triple : m%3 = 0) :
    l + k*m + i < width (run 1494 x s) := by
  induction i generalizing k l with
  | zero => exact h.height
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.add_succ, run] at h
      have earlier := ih (h.back pos triple) (by omega)
      rw [Nat.succ_mul]
      omega

/-- A late record forbids sufficiently long repetitions in its high bits.
In particular, skip d bits from the top and take k+1 successive m-bit
blocks. If d+m−1 ticks of history are available, at most d+m−1 copies
of any one nonzero block are possible. -/
theorem record_bound {x n l m k : Nat} (rec : Record x n)
    (h : Blocks (run 1494 x (n+1)) l m (k+1))
    (pos : 0 < m) (triple : m%3 = 0) (extra : 0 < k) :
    l + k*m + min k (n+1) + 1 < width (run 1494 x (n+1)) := by
  let i := min k (n+1)
  have past : Blocks (run 1494 x (n+1-i+i)) l m (k+1) := by
    rwa [Nat.sub_add_cancel (show i ≤ n+1 from Nat.min_le_right _ _)]
  have before := past.past (Nat.min_le_left _ _) pos triple
  have strict := (envelope_lt_iff _ _ _).mp rec (n+1-i) (by unfold i; omega)
  exact Nat.lt_of_le_of_lt before strict

theorem record_copies {x n l m k d : Nat} (rec : Record x n)
    (h : Blocks (run 1494 x (n+1)) l m k)
    (pos : 0 < m) (triple : m%3 = 0)
    (top : width (run 1494 x (n+1)) = l + k*m + d)
    (late : d+m ≤ n+2) : k < d+m := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases small : k = 0
    · omega
    have bound := record_bound rec h pos triple (by omega)
    rw [top,Nat.succ_mul k m] at bound
    omega

/-! The zero block needs a separate argument. Track the first one just
above a run of zeros. Reading a single zero in the output clears the
scanner state, so the remaining zeros and that one are copied unchanged. -/

/-- At the low end of y, k zeros followed by a one. -/
def Marker : Nat → Nat → Prop
  | 0, y => y % 2 = 1
  | k+1, y => y % 2 = 0 ∧ Marker k (y / 2)

private theorem scan_after_zero {s : State} {x : Nat} (h : scan 1494 s x % 2 = 0) :
    scan 1494 s x / 2 = scan 1494 0 (x / 2) := by
  have step := scan_drop 1 x s
  rw [finish, if_pos h] at step
  exact step

private theorem marker_copy {k y : Nat} (h : Marker k (scan 1494 0 y)) :
    Marker k y := by
  induction k generalizing y with
  | zero =>
    rw [Marker, scan_step hf] at h
    have eq : out 1494 0 (low y) = y%2 :=
      (by decide : ∀ a : Bit, out 1494 0 a = a.val) (low y)
    rw [Marker]
    omega
  | succ k ih =>
    rw [Marker] at h ⊢
    have first := h.1
    rw [scan_step hf] at first
    have eq : out 1494 0 (low y) = y%2 :=
      (by decide : ∀ a : Bit, out 1494 0 a = a.val) (low y)
    refine ⟨by omega, ih ?_⟩
    have rest := h.2
    rwa [scan_after_zero h.1] at rest

theorem Marker.back {k x l : Nat} (h : Marker (k+1) (tick 1494 x / 2^l)) :
    Marker k (x / 2^(l+2)) := by
  unfold tick at h
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', scan_drop, Marker] at h
  have rest := h.2
  rw [scan_after_zero h.1, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at rest
  apply marker_copy
  exact rest

theorem Marker.height {k x l : Nat} (h : Marker k (x / 2^l)) :
    l+k < width x := by
  induction k generalizing l with
  | zero =>
    rw [Marker] at h
    apply Nat.lt_of_not_ge
    intro short
    rw [Nat.add_zero] at short
    rw [Nat.div_eq_of_lt (width_le_iff.mp short)] at h
    contradiction
  | succ k ih =>
    rw [Marker, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h
    have prev := ih h.2
    omega

theorem Marker.past {x s i l k : Nat}
    (h : Marker k (run 1494 x (s+i) / 2^l)) (hi : i ≤ k) :
    l+k+i < width (run 1494 x s) := by
  induction i generalizing k l with
  | zero => exact h.height
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.add_succ s i, run] at h
      have earlier := ih h.back (by omega)
      omega

/-- A one at depth d from the top cannot be followed downwards by d
zeros once d previous rows are strictly narrower. When d = 0 even one
following zero is impossible. -/
theorem record_zeros {x n l k d : Nat} (rec : Record x n)
    (h : Marker k (run 1494 x (n+1) / 2^l))
    (top : width (run 1494 x (n+1)) = l+k+1+d) (late : d ≤ n+1) :
    k = 0 ∨ k < d := by
  by_cases zero : k = 0
  · exact Or.inl zero
  let i := min k (n+1)
  have past : Marker k (run 1494 x (n+1-i+i) / 2^l) := by
    rwa [Nat.sub_add_cancel (show i ≤ n+1 from Nat.min_le_right _ _)]
  have before := past.past (Nat.min_le_left _ _)
  have strict := (envelope_lt_iff _ _ _).mp rec (n+1-i) (by unfold i; omega)
  right
  unfold i at *
  omega

end SmallMachine1494RecordBlocks
