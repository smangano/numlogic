import SmallMachineExtension1494Forbidden
import SmallMachine1494Gap

/-!
# A mixed last disagreement on 1494

If equal child prefixes leave bits 1 and 0, the first parent's prefix
ends in C. The gap rule and two short restrictions on the other child then
force a forbidden CBBA or terminal CBB in that parent.
-/

namespace SmallMachine1494.Extensions
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Gap

/-- An equal output letter accompanying bits 1 and 0 has to be A.
On the side leaving bit 1 this requires an incoming C. -/
private theorem forced_C {p q : List State} {j k : Nat}
    (h : (feed 1494 p j).1 = (feed 1494 q k).1)
    (hp : (feed 1494 p j).2 = 1) (hq : (feed 1494 q k).2 = 0) :
    (p = [] ∧ j = 1 ∧ k = 0) ∨ ∃ u, p = u ++ [2] := by
  induction p generalizing q j k with
  | nil =>
    cases q with
    | nil => exact Or.inl ⟨rfl, hp, hq⟩
    | cons => simp [feed] at h
  | cons a p ih =>
    cases q with
    | nil => simp [feed] at h
    | cons c q =>
      simp only [feed, List.cons.injEq] at h
      right
      rcases ih h.2 hp hq with ⟨rfl, ha, hc⟩ | ⟨u, rfl⟩
      · have table : ∀ (r t : State) (b d : Bit),
            next 1494 r b = next 1494 t d →
            out 1494 r b = 1 → out 1494 t d = 0 → r = 2 := by decide +kernel
        rw [table _ _ _ _ h.1 ha hc]
        exact ⟨[], rfl⟩
      · exact ⟨a :: u, rfl⟩

private theorem adjacent {x n : Nat} {p s : List State} {i j : State}
    (h : start 1494 x n = p ++ i :: j :: s) (hi : i ≠ 0) (hj : j ≠ 0) : j = 1 := by
  have gap := gap_rule (u := p) (v := s) (k := 0) h hi hj
  simpa using gap

/-- At a B/C mismatch we need to rule out only a common B or AC
immediately afterwards. -/
def LocalTail (s : List State) : Prop :=
  s.head? ≠ some 1 ∧ s.take 2 ≠ [0,2]

/-- A mark opposite A cannot be the last disagreement of the two
parents under the stated child conditions. -/
theorem mixed_end {x z n : Nat} {p q s : List State} {b : Bit} {i : State}
    (hi : i ≠ 0) (hx : start 1494 x n = p ++ i :: s)
    (hz : start 1494 z n = q ++ (0 : State) :: s)
    (h : (feed 1494 p b.val).1 = (feed 1494 q b.val).1)
    (hp : (feed 1494 p b.val).2 = 1) (hq : (feed 1494 q b.val).2 = 0)
    (tail : i = 1 → LocalTail (feed 1494 (s ++ [0]) 1).1) : False := by
  rcases forced_C h hp hq with ⟨_, h1, h0⟩ | ⟨u, rfl⟩
  · omega
  rw [List.append_assoc, List.singleton_append] at hx
  have he := adjacent hx (by decide) hi
  subst i
  specialize tail rfl
  cases s with
  | nil =>
    exact tail.1 rfl
  | cons a s =>
    have ha : a ≠ 0 := by
      intro eq
      subst a
      exact tail.1 rfl
    have e : a = 1 := adjacent (p := u ++ [2]) (i := 1) (s := s)
      (by simpa using hx) (by decide) ha
    subst a
    cases s with
    | nil => exact no_cbb_end x n u hx
    | cons d s =>
      have hd : d = 0 := by
        by_cases h0 : d = 0
        · exact h0
        have e : d = 1 := adjacent (p := u ++ [2,1]) (i := 1) (s := s)
          (by simpa using hx) (by decide) h0
        subst d
        exact (tail.2 rfl).elim
      subst d
      exact no_cbba x n u s (by simpa using hx)

end SmallMachine1494.Extensions
