import SmallMachine1494SymbolicSplice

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

theorem Certificate.factor233232102 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [2,3,3,2,3,2,1,0,2] := by
  apply required c (cells := cells233232102)
  unfold Check
  decide +kernel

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

theorem Certificate.factor21020230 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [2,1,0,2,0,2,3,0] := by
  apply required c (cells := cells21020230)
  unfold Check
  decide +kernel

private def cells123323 : List Cell :=
  [(0,0,[]), (1,1,[1]), (3,4,[1,2]),
   (0,2,[]), (0,4,[]), (7,10,[1,2,3]),
   (0,5,[]), (0,3,[]), (1,9,[1]),
   (1,2,[1,2,3,3]), (0,11,[]), (0,8,[]),
   (3,7,[1,2,3,3,2]), (0,13,[]), (0,12,[]),
   (0,15,[]), (0,14,[]), (0,16,[])]

theorem Certificate.factor123323 {L : List Tag → Prop} (c : Certificate L) :
    Factors L [1,2,3,3,2,3] := by
  apply required c (cells := cells123323)
  unfold Check
  decide +kernel

/-- Independent of the SAT exclusion. This counts the entire deterministic
recognizer, with its rejecting residual. No bound on safety readers follows. -/
theorem Recognizer.at_least_five {m : Nat} (D : Recognizer m)
    (c : Certificate D.accepts) : 5 ≤ m :=
  D.four_cuts c c.factor233232102 c.factor21020230 c.factor123323

end SmallMachine1494Symbolic
