import SmallMachine1494Merging15

/-!
# Counting words by the mass at their endpoint

Each state letter has one successor in the deterministic strip automaton.
The step inequality bounds the sum of the three successor masses. For
any starting node this bounds how many words can end at a node carrying
at least one unit of mass, represented by `scale` in the integer certificate.
-/

namespace SmallMachine1494.Improved
open SmallMachineSlow

private theorem path_cover_from (edge : Nat → State → Nat) (mass : Nat → Nat) (scale : Nat)
    (step : ∀ s, 10000 * (mass (edge s 0) + mass (edge s 1) + mass (edge s 2)) ≤
      15159 * mass s) (m s : Nat) :
    ∃ ws : List (List State), ws.length * scale * 10000^m ≤ mass s * 15159^m ∧
      ∀ w : List State, w.length = m → scale ≤ mass (w.foldl edge s) → w ∈ ws := by
  induction m generalizing s with
  | zero =>
    by_cases live : scale ≤ mass s
    · refine ⟨[[]], by simpa using live, ?_⟩
      intro w len _
      simp [List.eq_nil_of_length_eq_zero len]
    · refine ⟨[], by simp, ?_⟩
      intro w len h
      rw [List.eq_nil_of_length_eq_zero len] at h
      exact False.elim (live h)
  | succ m ih =>
    obtain ⟨us, hu, cu⟩ := ih (edge s 0)
    obtain ⟨vs, hv, cv⟩ := ih (edge s 1)
    obtain ⟨ws, hw, cw⟩ := ih (edge s 2)
    let words := us.map (0 :: ·) ++ vs.map (1 :: ·) ++ ws.map (2 :: ·)
    refine ⟨words, ?_, ?_⟩
    · let total := mass (edge s 0) + mass (edge s 1) + mass (edge s 2)
      have add : words.length * scale * 10000^m ≤ total * 15159^m := by
        simp only [words, List.length_append, List.length_map, total, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add hu hv) hw
      calc
        _ = 10000 * (words.length * scale * 10000^m) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 10000 * (total * 15159^m) := Nat.mul_le_mul_left _ add
        _ = 10000 * total * 15159^m := (Nat.mul_assoc ..).symm
        _ ≤ 15159 * mass s * 15159^m := Nat.mul_le_mul_right _ (step s)
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    · rintro (_ | ⟨a,w⟩) len live
      · contradiction
      have len' := Nat.succ.inj len
      rcases (by decide +kernel : ∀ b : State, b = 0 ∨ b = 1 ∨ b = 2) a with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (cu w len' live)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (cv w len' live)))
      · exact List.mem_append_right _ (List.mem_map_of_mem (cw w len' live))

/-- The estimate for words starting at node 1, with the scale cancelled. -/
theorem path_cover (edge : Nat → State → Nat) (mass : Nat → Nat) (scale : Nat)
    (pos : 0 < scale) (start_le : 100 * mass 1 ≤ 15565 * scale)
    (step : ∀ s, 10000 * (mass (edge s 0) + mass (edge s 1) + mass (edge s 2)) ≤
      15159 * mass s) (m : Nat) :
    ∃ ws : List (List State), 100 * ws.length * 10000^m ≤ 15565 * 15159^m ∧
      ∀ w : List State, w.length = m → scale ≤ mass (w.foldl edge 1) → w ∈ ws := by
  obtain ⟨ws, bound, cover⟩ := path_cover_from edge mass scale step m 1
  refine ⟨ws, ?_, cover⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 100 * (ws.length * scale * 10000^m) := by ac_rfl
    _ ≤ 100 * (mass 1 * 15159^m) := Nat.mul_le_mul_left _ bound
    _ = 100 * mass 1 * 15159^m := (Nat.mul_assoc ..).symm
    _ ≤ 15565 * scale * 15159^m := Nat.mul_le_mul_right _ start_le
    _ = _ := by ac_rfl

end SmallMachine1494.Improved
