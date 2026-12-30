import OELPriceAgreement

open OELPrice SmallMachineSlow
def guided : Reader := ⟨[1, 2, 3, 4, 5, 5, 1, 4, 3, 2, 1, 2], [1, 3, 2, 1, 1, 1, 2, 3, 1, 1, 1, 3], [0, 0, 1, 0, 0, 0]⟩
def random : Reader := ⟨[1, 2, 3, 4, 0, 5, 1, 4, 3, 2, 1, 2], [1, 3, 3, 1, 1, 1, 1, 2, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0]⟩
def ordered : Reader := ⟨[1, 2, 3, 0, 4, 4, 1, 0, 3, 2], [2, 1, 1, 2, 1, 1, 3, 1, 1, 3], [0, 0, 1, 0, 0]⟩
def M14 : Reader := ⟨[1, 2, 3, 0, 4, 4, 1, 0, 3, 2], [2, 1, 1, 2, 1, 1, 3, 1, 1, 3], [0, 0, 1, 0, 0]⟩
def compact : Reader := ⟨[1, 2, 3, 4, 0, 0, 1, 4, 3, 2], [1, 3, 2, 1, 1, 1, 2, 3, 1, 1], [0, 0, 1, 0, 0]⟩
def pairs : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 0), (5, 5)]

theorem guided_random (x : Nat) : price guided 0 x = price random 0 x :=
  Matching.equal (show Matching guided random pairs by decide +kernel) x

theorem guided_compact (x : Nat) : price guided 0 x = price compact 0 x :=
  Matching.equal (show Matching guided compact
    [(0,0), (1,1), (2,2), (3,3), (4,4), (5,0)] by decide +kernel) x

theorem ordered_old : ordered = M14 := rfl

theorem reversed :
    price guided 0 1 = 4 ∧ price guided 0 2 = 2 ∧
    price M14 0 1 = 2 ∧ price M14 0 2 = 4 := by decide +kernel

theorem shift_test :
    tick 315 68 = 102 ∧ price guided 0 68 = 14 ∧
    price M14 0 (tick 315 68) = 10 := by decide +kernel
