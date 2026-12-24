import SmallMachineConservation
import SmallMachineConservationClimb

/-!
# The one-state reader for 1494 and 14031

The two reachable scanner loops at B read 11 and 001, writing 01 and
111 respectively. Their costs have opposite signs unless the two bit
payments agree. The loops are in the product graph after the first
emission has been dropped, not cycles of the integer map.
-/
namespace SmallMachineConservation
open SmallMachineSlow (Bit State tick)
open SmallMachineRegular (width)
noncomputable section
variable {Q R : Type}

variable [Subsingleton R] (P : Reader R)

private theorem two_loops (S : Scanner Q) (A B C : Q) (φ : Vertex Q R → ℝ)
    (h : EdgeIneq S P φ)
    (entry : S.step S.start 1 = A ∨ S.step S.start 1 = B)
    (a1 : S.step A 1 = B) (ea1 : S.emit A 1 = 1)
    (b1 : S.step B 1 = A) (eb1 : S.emit B 1 = 0)
    (b0 : S.step B 0 = C) (eb0 : S.emit B 0 = 1)
    (c0 : S.step C 0 = A) (ec0 : S.emit C 0 = 1) :
    P.pay P.start 0 = P.pay P.start 1 := by
  let v (q : Q) : Vertex Q R := some (q, P.start, P.start)
  have single (b : Bit) : P.step P.start b = P.start := Subsingleton.elim _ _
  have move (q : Q) (b : Bit) : (product S P).step (v q) b = v (S.step q b) := by
    simp only [product, v, single]
  have follow (q : Q) (hr : Reachable S P (v q)) (b : Bit) :
      Reachable S P (v (S.step q b)) := by
    obtain ⟨w, hw⟩ := hr
    exact ⟨w ++ [b], by rw [Graph.walk_append, hw, Graph.walk, Graph.walk, move]⟩
  have start : Reachable S P (v (S.step S.start 1)) := by
    exact ⟨[1], by simp only [Graph.walk, product, v, single]⟩
  have rb : Reachable S P (v B) := by
    rcases entry with e | e
    · rw [e] at start
      rw [← a1]
      exact follow A start 1
    · rwa [e] at start
  have ra : Reachable S P (v A) := b1 ▸ follow B rb 1
  have rc : Reachable S P (v C) := b0 ▸ follow B rb 0
  have edge (q : Q) (hr : Reachable S P (v q)) (b : Bit) :
      φ (v q) ≤ P.pay P.start b - P.pay P.start (S.emit q b) + φ (v (S.step q b)) := by
    rw [← move]
    exact h _ hr b
  have ab := edge A ra 1
  have ba := edge B rb 1
  have bc := edge B rb 0
  have ca := edge C rc 0
  rw [a1, ea1] at ab
  rw [b1, eb1] at ba
  rw [b0, eb0] at bc
  rw [c0, ec0] at ca
  linarith

theorem pay_eq_1494 (φ : Vertex State R → ℝ)
    (h : EdgeIneq (target 1494 (by decide)) P φ) :
    P.pay P.start 0 = P.pay P.start 1 :=
  two_loops P _ 0 1 2 φ h (.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem pay_eq_14031 (φ : Vertex State R → ℝ)
    (h : EdgeIneq (target 14031 (by decide)) P φ) :
    P.pay P.start 0 = P.pay P.start 1 :=
  two_loops P _ 2 0 1 φ h (.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

/-- A one-state reader pays one weight for zeros, another for ones
and a constant end charge. Equal weights give the linear form with ψ = 0. -/
theorem one_state_exclusion [Finite Q] (S : Scanner Q)
    (force : ∀ φ, EdgeIneq S P φ → P.pay P.start 0 = P.pay P.start 1)
    (x y : ℕ) (gain : width x < width y) (orbit : S.tick x = y) :
    ¬ ((∀ z, P.value (S.tick z) ≤ P.value z) ∧ P.CoversWidth) := by
  apply no_price_of_climb S P (B := fun _ => True) (fun _ _ _ => trivial)
  · intro φ h _
    refine ⟨P.pay P.start 0, fun _ => 0, ?_⟩
    intro r _
    rw [Subsingleton.elim r P.start, Fin.forall_fin_two]
    simp [force φ h]
  · exact ⟨[], x, y, 1, trivial, trivial, trivial, Subsingleton.elim _ _, gain, orbit⟩

/-- 1494 takes binary 10 to 111 in one tick. -/
theorem no_one_state_1494 :
    ¬ ((∀ x, P.value (tick 1494 x) ≤ P.value x) ∧ P.CoversWidth) :=
  one_state_exclusion P (target 1494 (by decide)) (pay_eq_1494 P) 2 7
    (by decide +kernel) (by change tick 1494 2 = 7; decide +kernel)

/-- 14031 takes binary 11 to 111 in one tick. -/
theorem no_one_state_14031 :
    ¬ ((∀ x, P.value (tick 14031 x) ≤ P.value x) ∧ P.CoversWidth) :=
  one_state_exclusion P (target 14031 (by decide)) (pay_eq_14031 P) 3 7
    (by decide +kernel) (by change tick 14031 3 = 7; decide +kernel)

end
end SmallMachineConservation
