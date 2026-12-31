-- Concrete comparisons use the tick directly, without column certificates.
import SmallMachineSlow
open SmallMachineSlow
namespace D222cWitnesses
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem omit14247at1 :
    (∀ j : Fin 14, j.val ≠ 1 → run 14247 14336 j.val < 2^14) ∧
    2^14 ≤ run 14247 14336 1 ∧ run 14247 14336 1 < 2^15 := by decide +kernel

theorem omit14247at2 :
    (∀ j : Fin 14, j.val ≠ 2 → run 14247 4096 j.val < 2^14) ∧
    2^14 ≤ run 14247 4096 2 ∧ run 14247 4096 2 < 2^15 := by decide +kernel

theorem omit14247at3 :
    (∀ j : Fin 14, j.val ≠ 3 → run 14247 2816 j.val < 2^14) ∧
    2^14 ≤ run 14247 2816 3 ∧ run 14247 2816 3 < 2^15 := by decide +kernel

theorem omit14247at4 :
    (∀ j : Fin 14, j.val ≠ 4 → run 14247 14016 j.val < 2^14) ∧
    2^14 ≤ run 14247 14016 4 ∧ run 14247 14016 4 < 2^15 := by decide +kernel

theorem omit14247at5 :
    (∀ j : Fin 14, j.val ≠ 5 → run 14247 7008 j.val < 2^14) ∧
    2^14 ≤ run 14247 7008 5 ∧ run 14247 7008 5 < 2^15 := by decide +kernel

theorem omit14247at6 :
    (∀ j : Fin 14, j.val ≠ 6 → run 14247 15304 j.val < 2^16) ∧
    2^16 ≤ run 14247 15304 6 ∧ run 14247 15304 6 < 2^17 := by decide +kernel

theorem omit14247at7 :
    (∀ j : Fin 14, j.val ≠ 7 → run 14247 7300 j.val < 2^16) ∧
    2^16 ≤ run 14247 7300 7 ∧ run 14247 7300 7 < 2^17 := by decide +kernel

theorem omit14247at8 :
    (∀ j : Fin 14, j.val ≠ 8 → run 14247 3016 j.val < 2^16) ∧
    2^16 ≤ run 14247 3016 8 ∧ run 14247 3016 8 < 2^17 := by decide +kernel

theorem omit14247at9 :
    (∀ j : Fin 14, j.val ≠ 9 → run 14247 9104 j.val < 2^16) ∧
    2^16 ≤ run 14247 9104 9 ∧ run 14247 9104 9 < 2^17 := by decide +kernel

theorem omit14247at10 :
    (∀ j : Fin 14, j.val ≠ 10 → run 14247 52256 j.val < 2^16) ∧
    2^16 ≤ run 14247 52256 10 ∧ run 14247 52256 10 < 2^17 := by decide +kernel

theorem omit14247at11 :
    (∀ j : Fin 14, j.val ≠ 11 → run 14247 18496 j.val < 2^16) ∧
    2^16 ≤ run 14247 18496 11 ∧ run 14247 18496 11 < 2^17 := by decide +kernel

theorem omit14247at12 :
    (∀ j : Fin 14, j.val ≠ 12 → run 14247 10184 j.val < 2^16) ∧
    2^16 ≤ run 14247 10184 12 ∧ run 14247 10184 12 < 2^17 := by decide +kernel

theorem omit14247at13 :
    (∀ j : Fin 14, j.val ≠ 13 → run 14247 50064 j.val < 2^16) ∧
    2^16 ≤ run 14247 50064 13 ∧ run 14247 50064 13 < 2^17 := by decide +kernel

theorem miss14247at1 :
    3 < 2^2 ∧ 2^2 ≤ run 14247 3 1 := by decide +kernel

theorem miss14247at2 :
    4 < 2^3 ∧ 2^3 ≤ run 14247 4 2 := by decide +kernel

theorem miss14247at3 :
    4 < 2^3 ∧ 2^3 ≤ run 14247 4 3 := by decide +kernel

theorem miss14247at4 :
    8 < 2^4 ∧ 2^4 ≤ run 14247 8 4 := by decide +kernel

theorem miss14247at5 :
    8 < 2^5 ∧ 2^5 ≤ run 14247 8 5 := by decide +kernel

theorem miss14247at6 :
    9 < 2^6 ∧ 2^6 ≤ run 14247 9 6 := by decide +kernel

theorem miss14247at7 :
    89 < 2^7 ∧ 2^7 ≤ run 14247 89 7 := by decide +kernel

theorem miss14247at8 :
    132 < 2^8 ∧ 2^8 ≤ run 14247 132 8 := by decide +kernel

theorem miss14247at9 :
    132 < 2^9 ∧ 2^9 ≤ run 14247 132 9 := by decide +kernel

theorem miss14247at10 :
    544 < 2^10 ∧ 2^10 ≤ run 14247 544 10 := by decide +kernel

theorem miss14247at11 :
    1152 < 2^11 ∧ 2^11 ≤ run 14247 1152 11 := by decide +kernel

theorem miss14247at12 :
    2112 < 2^12 ∧ 2^12 ≤ run 14247 2112 12 := by decide +kernel

theorem miss14247at13 :
    7300 < 2^13 ∧ 2^13 ≤ run 14247 7300 13 := by decide +kernel

theorem miss14247at14 :
    48260 < 2^16 ∧ 2^16 ≤ run 14247 48260 14 := by decide +kernel

theorem miss14247at15 :
    830075225425480 < 2^50 ∧ 2^50 ≤ run 14247 830075225425480 15 := by decide +kernel

theorem miss14247at16 :
    162948 < 2^18 ∧ 2^18 ≤ run 14247 162948 16 := by decide +kernel

theorem miss14247at17 :
    716902415977334344 < 2^60 ∧ 2^60 ≤ run 14247 716902415977334344 17 := by decide +kernel

end D222cWitnesses
