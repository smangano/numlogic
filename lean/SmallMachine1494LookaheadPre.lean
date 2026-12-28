import SmallMachine1494LookaheadRows

/-!
# Correctness of the packed predecessor operation

The d low boundary bits identify exactly one of the first 2^d positions.
Splitting a nonempty block after its first tag reduces the predecessor
test to the single-tag table with a shared intervening boundary.
-/

namespace SmallMachine1494Symbolic.Delay.Packed
open SmallMachineSlow SmallMachine1494Lift

theorem pack_surj {d i : Nat} (lt : i < 2^d) : ∃ s, pack d s = i := by
  induction d generalizing i with
  | zero =>
    rw [Nat.pow_zero] at lt
    exact ⟨fun _ => 0, by rw [pack]; omega⟩
  | succ d ih =>
    rw [Nat.pow_succ] at lt
    obtain ⟨t,ht⟩ := ih (show i/2 < 2^d by omega)
    let s : Boundary := fun | 0 => low i | n+1 => t n
    refine ⟨s, ?_⟩
    change 2 * pack d t + i % 2 = i
    rw [ht]
    omega

/-- A zero-length crossing fixes the visible boundary bits. -/
theorem pack_nil {d : Nat} {s t : Boundary} (h : Cross d s [] t) :
    pack d s = pack d t := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih =>
    obtain ⟨w,left,eq,rest⟩ := h
    cases w with
    | nil =>
      change t 0 = s 0 at left
      rw [pack,pack,ih rest,left]
    | cons => simp [project] at eq

theorem pre_spec (d : Nat) (w : List Tag) (m : Nat) (s : Boundary) :
    Mem d (pre d w m) s ↔ ∃ t, Cross d s w t ∧ Mem d m t := by
  induction w generalizing s with
  | nil =>
    refine ⟨fun ok => ⟨s, Cross.nil d s, ok⟩, ?_⟩
    rintro ⟨t,cross,ok⟩
    change m.testBit (pack d s) = true
    rw [pack_nil cross]
    exact ok
  | cons p w ih =>
    have head : Mem d (pre d (p :: w) m) s ↔
        ∃ t, Cross d s [p] t ∧ Mem d (pre d w m) t := by
      change Mem d (rows d 1 (pre d w m) p) s ↔ _
      simpa only [Nat.one_mul,Nat.add_zero,Mem] using
        rows_spec d 1 (pre d w m) p s Nat.zero_lt_one
    rw [head]
    constructor
    · rintro ⟨t,left,rest⟩
      obtain ⟨r,right,ok⟩ := (ih t).mp rest
      exact ⟨r,left.append right,ok⟩
    · rintro ⟨r,cross,ok⟩
      obtain ⟨t,left,right⟩ := Cross.split (u := [p]) (v := w) cross
      exact ⟨t,left,(ih t).mpr ⟨r,right,ok⟩⟩

end SmallMachine1494Symbolic.Delay.Packed
