import SmallMachine1494SymbolicColoring

/-!
# Five live colors and one dead state

Two adjacent hubs (0, 1) are adjacent to all five vertices of an odd
cycle (2, 3, 4, 5, 6). Only the listed adjacencies are needed. The
seven cuts use three compulsory words, with no assumption that their
occurrences coincide. All edge checks use the depth-four filter.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

private def left : Fin 7 → List Tag
  | 0 => [2,3,3]
  | 1 => [2,1,0]
  | 2 => [1,2]
  | 3 => [1,2,3]
  | 4 => [2,3,3,2,3,2]
  | 5 => [2,1]
  | _ => [2,3,3,2]

private def right : Fin 7 → List Tag
  | 0 => [2,3,2,1,0,2]
  | 1 => [2,0,2,3,0]
  | 2 => [3,3,2,3]
  | 3 => [3,2,3]
  | 4 => [1,0,2]
  | 5 => [0,2,0,2,3,0]
  | _ => [3,2,1,0,2]

/-- With four colors, two vertices avoiding the same three distinct
colors must agree. -/
private theorem remaining (a b c x y : Fin 4) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) : x = y := by
  omega

private theorem odd_ring (c : Fin 7 → Fin 4)
    (edge : ∀ i j, run4 0 (left i ++ right j) = 6 → c i ≠ c j) : False := by
  have hubs := edge 0 1 (by decide +kernel)
  have h20 := edge 2 0 (by decide +kernel)
  have h21 := (edge 1 2 (by decide +kernel)).symm
  have h30 := edge 3 0 (by decide +kernel)
  have h31 := edge 3 1 (by decide +kernel)
  have h40 := edge 4 0 (by decide +kernel)
  have h41 := edge 4 1 (by decide +kernel)
  have h50 := edge 5 0 (by decide +kernel)
  have h51 := (edge 1 5 (by decide +kernel)).symm
  have h60 := edge 6 0 (by decide +kernel)
  have h61 := edge 6 1 (by decide +kernel)
  -- Going two steps around the ring must preserve color.
  have e24 := remaining _ _ _ _ _ hubs h30 h31 h20 h21 (edge 2 3 (by decide +kernel))
    h40 h41 (edge 3 4 (by decide +kernel)).symm
  have e46 := remaining _ _ _ _ _ hubs h50 h51 h40 h41 (edge 4 5 (by decide +kernel))
    h60 h61 (edge 6 5 (by decide +kernel))
  exact edge 2 6 (by decide +kernel) (e24.trans e46)

/-- A single genuine path reaching 32 and passing the four-level
test contains seven cuts that admit no proper four-coloring. -/
theorem seven_on_each : ∃ u v : Fin 7 → List Tag,
    (∀ w z, Path 0 w z → 32 ≤ z → run4 0 w ≠ 6 → ∀ i, (u i ++ v i) <:+: w) ∧
    (∀ c : Fin 7 → Fin 4, (∀ i j, run4 0 (u i ++ v j) = 6 → c i ≠ c j) → False) := by
  refine ⟨left, right, ?_, odd_ring⟩
  intro w z path high ok i
  have which : ∀ j : Fin 7,
      left j ++ right j = [2,3,3,2,3,2,1,0,2] ∨
      left j ++ right j = [2,1,0,2,0,2,3,0] ∨
      left j ++ right j = [1,2,3,3,2,3] := by decide +kernel
  have found : ∃ x y, w = x ++ (left i ++ right i) ++ y := by
    rcases which i with h | h | h
    · rw [h]; exact mandatory233232102 path high ok
    · rw [h]; exact mandatory21020230 path high ok
    · rw [h]; exact mandatory123323 path high ok
  obtain ⟨x,y,eq⟩ := found
  exact ⟨x,y,eq.symm⟩

/-- The reader may depend on k. Only one accepted k-lift chain and
the k-level test on factors of accepted words are required. -/
theorem Recognizer.Passes.at_least_six {m k : Nat} {A : Recognizer m}
    (p : A.Passes k) (hk : 5 ≤ k) : 6 ≤ m := by
  obtain ⟨u,v,required,impossible⟩ := seven_on_each
  obtain ⟨w,s⟩ := p.1
  obtain ⟨mem,z,path,big⟩ := s.endpoint
  have high : 32 ≤ z := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) big
  have factor : Factors A.accepts w := ⟨[],[],by simpa⟩
  have ok := depth4_accepted ((p.2 w factor).of_le (by omega))
  have occur (i : Fin 7) : Factors A.accepts (u i ++ v i) := by
    obtain ⟨x,y,eq⟩ := required w z path high ok i
    exact ⟨x,y,eq.symm ▸ mem⟩
  by_cases small : m ≤ 5
  · obtain ⟨c,h⟩ := p.color_cuts (by omega) small u v occur
    exact (impossible c h).elim
  · omega

end SmallMachine1494Symbolic
