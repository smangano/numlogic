import SmallMachineExtension1494Windows
import SmallMachine1494Gap

/-!
# Shared endings and the gap rule on 1494

If the last non-A letters of two prefixes have different ages modulo
three, a common next event cannot satisfy the gap rule in both columns.
Apply this to the 18-letter prefixes in `prefix_obstruction`.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Gap

/-- The last mark in w has k copies of A after it. -/
def LastAt (w : List State) (k : Nat) : Prop :=
  ∃ (p : List State) (i : State), i ≠ 0 ∧ w = p ++ i :: List.replicate k 0

private theorem LastAt.next {x n k : Nat} {w s : List State} {a : State}
    (hw : LastAt w k) (hx : start 1494 x n = w ++ a :: s) (ha : a ≠ 0) :
    (k + 1) % 3 = a.val := by
  obtain ⟨p, i, hi, rfl⟩ := hw
  rw [List.append_assoc, List.cons_append] at hx
  rcases gap_rule hx hi ha with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact e

private theorem LastAt.wait {w : List State} {k : Nat} (hw : LastAt w k) :
    LastAt (w ++ [0]) (k + 1) := by
  obtain ⟨p, i, hi, rfl⟩ := hw
  exact ⟨p, i, hi, by rw [List.append_assoc, List.cons_append, List.replicate_succ']⟩

/-- Distinct last-mark ages modulo three force an all-A common ending. -/
theorem quiet_of_spacing {x z n : Nat} {u v s : List State} {i j : Nat}
    (hx : start 1494 x n = u ++ s) (hz : start 1494 z n = v ++ s)
    (hu : LastAt u i) (hv : LastAt v j) (ne : i%3 ≠ j%3) :
    ∀ a ∈ s, a = 0 := by
  induction s generalizing u v i j with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a = 0
    · subst a
      have tail := ih (u := u ++ [0]) (v := v ++ [0])
        (by simpa using hx) (by simpa using hz) hu.wait hv.wait (by omega)
      exact List.forall_mem_cons.mpr ⟨rfl, tail⟩
    · have first := hu.next hx ha
      have second := hv.next hz ha
      omega

/-- The two 18-letter prefixes are each reachable, but can share no
ending containing B or C, at any width. -/
theorem quiet18 {x z n : Nat} {s : List State}
    (hx : start 1494 x n = u18 ++ s) (hz : start 1494 z n = v18 ++ s) :
    ∀ a ∈ s, a = 0 := by
  have left : LastAt u18 0 := ⟨u18.take 17, 2, by decide, rfl⟩
  have right : LastAt v18 1 := ⟨v18.take 16, 1, by decide, rfl⟩
  exact quiet_of_spacing hx hz left right (by decide)

end SmallMachine1494.Extensions
