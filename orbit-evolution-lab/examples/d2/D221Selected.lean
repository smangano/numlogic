-- Generated from the D2.21 public search, before any external completion.
import D221Reader

namespace D221
open SmallMachineSlow D220

def finite : Reader where
  edge q b := if 2*q+b = 0 then (2, 0) else if 2*q+b = 1 then (1, 1) else if 2*q+b = 2 then (0, 0) else if 2*q+b = 3 then (0, 1) else (2, 0)
  start r := if r = 1 then 0 else if r = 2 then 1 else 0
  padding := 0

theorem finite_gain (x : Nat) (hx : onBlock x) :
    score finite (insertB x) = score finite x + 2 := by
  unfold onBlock at hx
  rcases hx with h | h
  · have put : insertB x = 32*(x/4)+14 := by simp [insertB, h]
    rw [put, score, score, h]
    have prefix_gain := read_pack finite 1 3 3 0 2 (x/4) (by decide +kernel)
    rw [show (32*(x/4)+14)%4 = 2 by omega,
        show (32*(x/4)+14)/4 = 2^3*(x/4)+3 by omega]
    exact prefix_gain
  · have put : insertB x = 32*(x/4)+21 := by simp [insertB, h]
    rw [put, score, score, h]
    have prefix_gain := read_pack finite 0 3 5 1 2 (x/4) (by decide +kernel)
    rw [show (32*(x/4)+21)%4 = 1 by omega,
        show (32*(x/4)+21)/4 = 2^3*(x/4)+5 by omega]
    exact prefix_gain

theorem finite_depth (bound : Bounded (score finite)) (x : Nat) (hx : onBlock x) :
    ∃ K : Nat, ∀ t k y : Nat, onBlock y →
      run D216.code x t = Depth.iter insertB k y → k ≤ K :=
  depth_of_score (score finite) 2 (by decide) finite_gain bound x hx

def padded : Reader where
  edge q b := if 2*q+b = 0 then (2, 0) else if 2*q+b = 1 then (1, 1) else if 2*q+b = 2 then (0, 1) else if 2*q+b = 3 then (0, 1) else (2, 0)
  start r := if r = 1 then 0 else if r = 2 then 1 else 0
  padding := 2

theorem stops : ∀ i : Fin 2, (path padded i.val padded.padding 0).1 = 2 := by
  decide +kernel

theorem padded_gain (x : Nat) (hx : onBlock x) :
    score padded (insertB x) = score padded x + 3 := by
  unfold onBlock at hx
  rcases hx with h | h
  · have put : insertB x = 32*(x/4)+14 := by simp [insertB, h]
    rw [put, score, score, h]
    have prefix_gain := read_pack padded 1 3 3 0 3 (x/4) (by decide +kernel)
    rw [show (32*(x/4)+14)%4 = 2 by omega,
        show (32*(x/4)+14)/4 = 2^3*(x/4)+3 by omega]
    exact prefix_gain
  · have put : insertB x = 32*(x/4)+21 := by simp [insertB, h]
    rw [put, score, score, h]
    have prefix_gain := read_pack padded 0 3 5 1 3 (x/4) (by decide +kernel)
    rw [show (32*(x/4)+21)%4 = 1 by omega,
        show (32*(x/4)+21)/4 = 2^3*(x/4)+5 by omega]
    exact prefix_gain

theorem padded_depth (bound : Bounded (score padded)) (x : Nat) (hx : onBlock x) :
    ∃ K : Nat, ∀ t k y : Nat, onBlock y →
      run D216.code x t = Depth.iter insertB k y → k ≤ K :=
  depth_of_score (score padded) 3 (by decide) padded_gain bound x hx

end D221
