import Source
import Orbit
import ScoreBridge

/-!
# Spelling the source and distinguishing the resulting endpoints

All interior fields are fixed-width words. The positive header supplies
the leading bit, so zeros inside the fields are retained.
-/

namespace Collatz.Arctic.Heads

def start (g c h m d F τ v : ℕ) : ℕ := c + 2^g*(h + 2^m*(d + 2^g*(τ*2^F + v)))

theorem spelling (g c h m d F τ v : ℕ) (hc : c < 2^g) (hh : h < 2^m) (hd : d < 2^g)
    (ht : 1 ≤ τ) (hv : v < 2^F) :
    0 < start g c h m d F τ v ∧
    binTail (start g c h m d F τ v) =
      binTail τ ++ bitsMSB F v ++ bitsMSB g d ++ bitsMSB m h ++ bitsMSB g c := by
  have positive : 0 < τ := ht
  have top : 0 < τ*2^F + v := by positivity
  have buf : 0 < d + 2^g*(τ*2^F + v) := by positivity
  have mid : 0 < h + 2^m*(d + 2^g*(τ*2^F + v)) := by positivity
  unfold start
  constructor
  · positivity
  rw [binTail_add_mul g c _ mid hc, binTail_add_mul m h _ buf hh, binTail_add_mul g d _ top hd,
    add_comm (τ*2^F), mul_comm τ, binTail_add_mul F v τ ht hv]

/-- Any desired suffix fits in the low field by padding at the high end. -/
theorem padded (g : ℕ) (w : Word) (hw : IsDigits w) (hg : w.length ≤ g) :
    ∃ c < 2^g, ∃ pad : Word, IsDigits pad ∧ bitsMSB g c = pad ++ w := by
  let pad := bitsMSB (g - w.length) 0
  have digits : IsDigits pad := bitsMSB_isDigits _ _
  have len : (pad ++ w).length = g := by
    rw [List.length_append,show pad.length = _ from bitsMSB_length _ _,Nat.sub_add_cancel hg]
  have mem : pad ++ w ∈ wordsOfLen g := mem_wordsOfLen_of len (isDigits_append digits hw)
  rw [← image_bitsMSB] at mem
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp mem
  exact ⟨c,Finset.mem_range.mp hc,pad,digits,eq⟩

/-- A fixed tick cannot merge different choices of the high free field. -/
theorem inject_finish (F τ e Q p g : ℕ) (hq : 0 < Q) :
    Function.Injective (finish F τ e Q p g) := by
  intro x y eq
  unfold finish high at eq
  have h := Nat.mul_left_cancel (Nat.two_pow_pos g) (Nat.add_left_cancel eq)
  exact Nat.add_left_cancel (Nat.mul_left_cancel hq (Nat.add_left_cancel h))

end Collatz.Arctic.Heads
