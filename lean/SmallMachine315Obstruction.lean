import SmallMachine315Absorption
import SmallMachine315Cuts
import SmallMachine315Memory

/-!
# Ranking obstructions arbitrarily far from the cycles of 315

A strict decrease is required only at sources more than k ticks from a
periodic point. For each fixed finite memory we give one orbit that
reaches a cycle and defeats every choice of its mark function. The tick
where descent fails may depend on that function.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

/-- A cycle is reached in at most k ticks. Time zero is allowed. -/
def Within (k x : Nat) : Prop := ∃ t, t ≤ k ∧ Periodic (run 315 x t)

/-- A single comparison detects the entire allowed terminal region. -/
theorem within_iff (k x : Nat) : Within k x ↔ run 315 x (k+2) = run 315 x k := by
  rw [← periodic_at]
  constructor
  · rintro ⟨t, ht, e⟩
    exact periodic_later e ht
  · exact fun e => ⟨k, Nat.le_refl _, e⟩

/-- A real tick outside the allowed terminal region where R fails to drop. -/
def Failure (k x : Nat) (R : Nat → Nat) : Prop :=
  ∃ t, ¬Within k (run 315 x t) ∧ R (run 315 x t) ≤ R (tick 315 (run 315 x t))

/-- The first 12h−2−k ticks must each consume at least one unit of rank. -/
private theorem budget {k h r n : Nat} {R : Nat → Nat} (hh : 0 < h)
    (hn : n+k ≤ 12*h-2) (ok : ¬Failure k (Z h r) R) :
    R (run 315 (Z h r) n) + n ≤ R (Z h r) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have outside : ¬Within k (run 315 (Z h r) n) := by
      rintro ⟨t, ht, periodic⟩
      rw [← run_add] at periodic
      have := (first_entry _ _ _ hh).mp periodic
      omega
    have less : R (tick 315 (run 315 (Z h r) n)) < R (run 315 (Z h r) n) :=
      Nat.lt_of_not_ge fun e => ok ⟨n, outside, e⟩
    have := ih (by omega)
    rw [run]
    omega

/-- The count argument needs only the bound by binary width on positive inputs.
The same starting point defeats every such score, without any memory limit. -/
theorem count_obstruction (k : Nat) :
    ∃ x, 0 < x ∧ (∃ t, Periodic (run 315 x t)) ∧
      ∀ R : Nat → Nat, (∀ y, 0 < y → R y ≤ y.log2 + 1) → Failure k x R := by
  let h := k+22
  have hh : 0 < h := by omega
  refine ⟨Z h 0, Z_pos _ _, ⟨12*h-2, (first_entry _ _ _ hh).mpr (by omega)⟩, ?_⟩
  intro R bound
  apply Classical.byContradiction
  intro ok
  have small := bound _ (Z_pos h 0)
  rw [Z_width] at small
  have := budget (n := 12*h-2-k) hh (by omega) ok
  omega

/-- A common high part moving up by at least one bit forces a larger integer,
unless that high part vanishes. -/
private theorem small_of_shift {x y d e : Nat} (he : d < e)
    (same : x / 2^d = y / 2^e) (decrease : y < x) : x < 2^d := by
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  apply Nat.lt_of_not_ge
  intro large
  have one : 1 ≤ x / 2^d := (Nat.le_div_iff_mul_le pos).mpr (by simpa using large)
  have upper : x < (x / 2^d + 1) * 2^d :=
    (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lower : (x / 2^d) * 2^e ≤ y := by
    rw [same]
    exact Nat.div_mul_le_self _ _
  have middle : (x / 2^d + 1) * 2^d ≤ (x / 2^d) * 2^e := by
    calc
      _ ≤ (x / 2^d * 2) * 2^d := Nat.mul_le_mul_right _ (by omega)
      _ = (x / 2^d) * 2^(d+1) := by rw [Nat.pow_succ', Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  omega

/-- For any finite state space and any fixed allowance, a single positive
orbit reaches a cycle and defeats all Boolean marking rules for this update.
Each mark may inspect the whole remaining word. Only information about bits
already consumed is restricted to the finite state. -/
theorem mask_obstruction {Q : Type} (δ : Q → Bit → Q) (q : Q)
    (finite : ∃ l : List Q, ∀ a, a ∈ l) (k : Nat) :
    ∃ x, 0 < x ∧ (∃ t, Periodic (run 315 x t)) ∧
      ∀ mark : Q → Nat → Bool, Failure k x (mask δ mark q) := by
  obtain ⟨r, s, j, hj, states⟩ := sync δ q uBlock vBlock wBlock finite
  let a := repeatWord uBlock r ++ vBlock ++ repeatWord wBlock (s+j)
  let b := repeatWord uBlock (r+j) ++ vBlock ++ repeatWord wBlock s
  have shift : a.length < b.length := by
    simp only [a, b, List.length_append, repeatWord_length]
    change r*8 + 8 + (s+j)*6 < (r+j)*8 + 8 + s*6
    omega
  -- Choose the high word last. Neither cut depends on its length.
  have powpos : 0 < (2 : Nat)^a.length := Nat.pow_pos (by decide)
  let n := k + 2^a.length
  let h := n+(s+j)+1
  let x := Z h (4*r)
  have hh : 0 < h := by omega
  have left : x = put a (topWord n) := Z_cut n (s+j) r
  have right : run 315 x (12*j) = put b (topWord n) := by
    unfold x
    rw [show h = n+s+1+j by omega, absorption_iter, ← Nat.mul_add]
    exact Z_cut n s (r+j)
  refine ⟨x, Z_pos _ _, ⟨12*h-2, (first_entry _ _ _ hh).mpr (by omega)⟩, ?_⟩
  intro mark
  apply Classical.byContradiction
  intro ok
  have matchHigh : mask δ mark q x / 2^a.length =
      mask δ mark q (run 315 x (12*j)) / 2^b.length := by
    rw [right, left, mask_cut _ _ _ _ _ (topWord_pos n), mask_cut _ _ _ _ _ (topWord_pos n)]
    exact congrArg (fun state => mask δ mark state (topWord n)) states
  have atCut := budget (n := 12*j) hh (by omega) ok
  have small := small_of_shift shift matchHigh (by unfold x; omega)
  have far := budget (n := 2^a.length) hh (by omega) ok
  unfold x at small
  omega

/-- In particular the three states of 315 itself cannot supply such a mask. -/
theorem scanner_obstruction (k : Nat) :
    ∃ x, 0 < x ∧ (∃ t, Periodic (run 315 x t)) ∧
      ∀ mark : State → Nat → Bool, Failure k x (mask (next 315) mark 0) :=
  mask_obstruction (next 315) 0 ⟨List.finRange 3, List.mem_finRange⟩ k

end SmallMachine315
