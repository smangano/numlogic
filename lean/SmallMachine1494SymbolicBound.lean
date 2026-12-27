import SmallMachine1494SymbolicSplice
import SmallMachine1494SymbolicStages

/-!
# A lower bound on the size of a symbolic lift certificate

Independently of the SAT solver, every certificate contains a genuine
path to at least 32. Its four-level test stays live. Three small inductive
invariants force three particular factors of every such word. The table
entries are (current row, four-level test state, a known suffix). Neither
longest suffixes nor completeness of the tables are assumed.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Free SmallMachine1494Lift

private abbrev Cell := Nat × Nat × List Tag

private def Check (pat : List Tag) (cells : List Cell) : Prop :=
  (0, 0, []) ∈ cells ∧
  ∀ z ∈ cells, z.1 < 32 ∧ ∀ t : Tag, low z.1 = parity t →
    step4 z.2.1 t = 6 ∨ pat.isSuffixOf (z.2.2 ++ [t]) = true ∨
    ∃ dest ∈ cells, dest.1 = g (state (choice t)) z.1 ∧ dest.2.1 = step4 z.2.1 t ∧
      dest.2.2.isSuffixOf (z.2.2 ++ [t]) = true

private theorem dead (w : List Tag) : run4 6 w = 6 := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change run4 (step4 6 t) w = 6
    rw [(by decide +kernel : ∀ a, step4 6 a = 6) t, ih]

private theorem forces {pat : List Tag} {cells : List Cell} (check : Check pat cells)
    {w : List Tag} {z : Nat} (path : Path 0 w z) (big : 32 ≤ z)
    (ok : run4 0 w ≠ 6) : ∃ x y, w = x ++ pat ++ y := by
  suffices aux : ∀ c ∈ cells, Path c.1 w z → run4 c.2.1 w ≠ 6 →
      ∃ x y, c.2.2 ++ w = x ++ pat ++ y from
    aux _ check.1 path ok
  clear path ok
  induction w with
  | nil =>
    intro c hc h _
    rw [Path] at h
    exact False.elim ((Nat.not_lt_of_ge big) (h ▸ (check.2 _ hc).1))
  | cons t w ih =>
    intro c hc h live
    rw [Path] at h
    change run4 (step4 c.2.1 t) w ≠ 6 at live
    rcases (check.2 c hc).2 t h.1 with bad | hit | ⟨d, hd, val, eq, suffix⟩
    · exact False.elim (live (bad ▸ dead w))
    · obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.mp hit
      exact ⟨x, w, by rw [hx, List.append_assoc]; rfl⟩
    · obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.mp suffix
      obtain ⟨a, b, hab⟩ := ih d hd (val.symm ▸ h.2) (eq.symm ▸ live)
      refine ⟨x ++ a, b, ?_⟩
      rw [show c.2.2 ++ t :: w = (c.2.2 ++ [t]) ++ w by simp,
        ← hx, List.append_assoc, hab]
      simp [List.append_assoc]

private theorem required {L : List Tag → Prop} (c : Certificate L)
    {pat : List Tag} {cells : List Cell} (check : Check pat cells) : Factors L pat := by
  obtain ⟨w,z,mem,path,big⟩ := c.large 5
  have factor : Factors L w := ⟨[], [], by simpa⟩
  obtain ⟨x,y,rfl⟩ := forces check path big (depth4_accepted (c.factor_depth factor 4))
  exact ⟨x, y, mem⟩

private def cells233232102 : List Cell :=
  [(0,0,[]), (1,1,[]), (3,4,[2]),
   (0,2,[]), (0,4,[2]), (7,10,[2,3]),
   (0,5,[]), (0,3,[]), (1,9,[]),
   (1,2,[2,3,3]), (0,11,[]), (0,8,[]),
   (3,7,[2,3,3,2]), (0,13,[]), (0,12,[]),
   (7,2,[2,3,3,2,3]), (0,15,[]), (0,14,[]),
   (14,7,[2,3,3,2,3,2]), (0,16,[]), (2,1,[2,3,3,2,3,2,1]),
   (7,3,[2,3,3,2,3,2,1,0]), (0,1,[])]

private theorem check233232102 : Check [2,3,3,2,3,2,1,0,2] cells233232102 := by
  unfold Check
  decide +kernel

theorem mandatory233232102 {w : List Tag} {z : Nat} (path : Path 0 w z)
    (high : 32 ≤ z) (ok : run4 0 w ≠ 6) : ∃ x y, w = x ++ [2,3,3,2,3,2,1,0,2] ++ y :=
  forces check233232102 path high ok

theorem Certificate.factor233232102 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [2,3,3,2,3,2,1,0,2] :=
  required c check233232102

private def cells21020230 : List Cell :=
  [(0,0,[]), (1,1,[]), (3,4,[2]),
   (0,2,[]), (0,4,[2]), (7,10,[]),
   (0,5,[]), (0,3,[]), (1,9,[2,1]),
   (1,2,[]), (0,11,[]), (0,8,[]),
   (3,7,[2]), (0,13,[]), (0,12,[]),
   (7,2,[]), (0,15,[]), (0,14,[]),
   (14,7,[2]), (0,16,[]), (2,1,[2,1]),
   (7,3,[2,1,0]), (0,1,[]), (14,1,[2,1,0,2]),
   (29,3,[2,1,0,2,0]), (5,1,[2,1,0,2,0,2]), (1,4,[2]),
   (14,2,[2,1,0,2,0,2,3]), (0,10,[])]

private theorem check21020230 : Check [2,1,0,2,0,2,3,0] cells21020230 := by
  unfold Check
  decide +kernel

theorem mandatory21020230 {w : List Tag} {z : Nat} (path : Path 0 w z)
    (high : 32 ≤ z) (ok : run4 0 w ≠ 6) : ∃ x y, w = x ++ [2,1,0,2,0,2,3,0] ++ y :=
  forces check21020230 path high ok

theorem Certificate.factor21020230 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [2,1,0,2,0,2,3,0] :=
  required c check21020230

private def cells123323 : List Cell :=
  [(0,0,[]), (1,1,[1]), (3,4,[1,2]),
   (0,2,[]), (0,4,[]), (7,10,[1,2,3]),
   (0,5,[]), (0,3,[]), (1,9,[1]),
   (1,2,[1,2,3,3]), (0,11,[]), (0,8,[]),
   (3,7,[1,2,3,3,2]), (0,13,[]), (0,12,[]),
   (0,15,[]), (0,14,[]), (0,16,[])]

private theorem check123323 : Check [1,2,3,3,2,3] cells123323 := by
  unfold Check
  decide +kernel

theorem mandatory123323 {w : List Tag} {z : Nat} (path : Path 0 w z)
    (high : 32 ≤ z) (ok : run4 0 w ≠ 6) : ∃ x y, w = x ++ [1,2,3,3,2,3] ++ y :=
  forces check123323 path high ok

theorem Certificate.factor123323 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [1,2,3,3,2,3] :=
  required c check123323

/-- Independent of the SAT exclusion. This counts the entire deterministic
recognizer, with its rejecting residual. No bound on safety readers follows. -/
theorem Recognizer.at_least_five {m : Nat} (D : Recognizer m)
    (c : Certificate D.accepts) : 5 ≤ m :=
  D.four_cuts c c.factor233232102 c.factor21020230 c.factor123323

private def leftCut : Fin 4 → List Tag
  | 0 => [2,3,3,2,3,2]
  | 1 => [2,3,3,2,3]
  | 2 => [2,1,0]
  | _ => [1,2,3]

private def rightCut : Fin 4 → List Tag
  | 0 => [1,0,2]
  | 1 => [2,1,0,2]
  | 2 => [2,0,2,3,0]
  | _ => [3,2,3]

/-- The four fixed cuts work simultaneously on every genuine path
from zero reaching 32 whose word passes the four-level filter. -/
theorem four_on_each : ∃ u v : Fin 4 → List Tag,
    (∀ w z, Path 0 w z → 32 ≤ z → run4 0 w ≠ 6 → ∀ i, (u i ++ v i) <:+: w) ∧
    (∀ i j, i ≠ j → run4 0 (u i ++ v j) = 6 ∨ run4 0 (u j ++ v i) = 6) := by
  refine ⟨leftCut, rightCut, ?_, by decide +kernel⟩
  intro w z path high ok i
  have which : ∀ j : Fin 4,
      leftCut j ++ rightCut j = [2,3,3,2,3,2,1,0,2] ∨
      leftCut j ++ rightCut j = [2,1,0,2,0,2,3,0] ∨
      leftCut j ++ rightCut j = [1,2,3,3,2,3] := by decide +kernel
  have found : ∃ x y, w = x ++ (leftCut i ++ rightCut i) ++ y := by
    rcases which i with h | h | h
    · rw [h]; exact mandatory233232102 path high ok
    · rw [h]; exact mandatory21020230 path high ok
    · rw [h]; exact mandatory123323 path high ok
  obtain ⟨x, y, eq⟩ := found
  exact ⟨x, y, eq.symm⟩

namespace Recognizer

variable {m k : Nat} {A : Recognizer m}

/-- The same four cuts are forced by a single accepted five-lift chain
and the factor test, even without closure under further lifts. -/
theorem Passes.four_cuts (p : A.Passes k) (hk : 5 ≤ k) :
    LiftCutsAt (fun d => d ≤ k) A.accepts 4 := by
  obtain ⟨u, v, required, fail⟩ := four_on_each
  refine ⟨u, v, ?_, ?_⟩
  · obtain ⟨w, s⟩ := p.1
    obtain ⟨mem, z, path, big⟩ := s.endpoint
    have high : 32 ≤ z := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) big
    have factor : Factors A.accepts w := ⟨[], [], by simpa⟩
    have ok := depth4_accepted ((p.2 w factor).of_le (by omega))
    intro i
    obtain ⟨x, y, eq⟩ := required w z path high ok i
    exact ⟨x, y, eq.symm ▸ mem⟩
  · intro i j ne
    refine ⟨4, by omega, ?_⟩
    rcases fail i j ne with h | h
    · exact Or.inl fun lift => depth4_accepted lift h
    · exact Or.inr fun lift => depth4_accepted lift h

/-- Each depth may use a different recognizer. The five-state bound
holds already for any one of them tested at a depth of five or more. -/
theorem Passes.at_least_five (p : A.Passes k) (hk : 5 ≤ k) : 5 ≤ m :=
  p.cuts (by omega) (p.four_cuts hk)

end Recognizer
end SmallMachine1494Symbolic
