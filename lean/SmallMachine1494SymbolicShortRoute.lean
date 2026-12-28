import SmallMachine1494SymbolicClosedRay

/-!
# Short connectors in the observed graph

Among r+1 consecutive cuts two have the same color. Deleting the
intervening loop keeps both endpoints and uses only observed edges.
The resulting word need not be part of the original record path.
-/

namespace SmallMachine1494Symbolic.RecordRay
open SmallMachine1494Lift

variable {D r : Nat} {p : RecordRay D r} {q t : Fin r} {w : List Tag}

/-- A route can be split at any cut, including either endpoint. -/
private theorem Route.atCut (path : p.Route q w t) (i : Nat) :
    ∃ s, p.Route q (w.take i) s ∧ p.Route s (w.drop i) t := by
  induction path generalizing i with
  | nil => exact ⟨_,by simp only [List.take_nil]; exact .nil _,
      by simp only [List.drop_nil]; exact .nil _⟩
  | cons j tail ih =>
    cases i with
    | zero => exact ⟨_,.nil _,.cons j tail⟩
    | succ i =>
      obtain ⟨s,a,b⟩ := ih i
      exact ⟨s,.cons j a,b⟩

theorem Route.shorten (path : p.Route q w t) :
    ∃ v : List Tag, p.Route q v t ∧ v.length < r := by
  induction w using WellFounded.induction (measure (List.length (α := Tag))).wf with
  | h w ih =>
    by_cases small : w.length < r
    · exact ⟨w,path,small⟩
    obtain ⟨s,cut⟩ := Classical.axiomOfChoice path.atCut
    obtain ⟨i,j,lt,le,eq⟩ :=
      Recognizer.collision r (fun i => (s i).val) (fun i => (s i).isLt)
    have same : s i = s j := Fin.ext eq
    have shorter : p.Route q (w.take i ++ w.drop j) t :=
      (cut i).1.append (same.symm ▸ (cut j).2)
    apply ih _ _ shorter
    change (w.take i ++ w.drop j).length < w.length
    rw [List.length_append,List.length_take,List.length_drop]
    omega

end SmallMachine1494Symbolic.RecordRay
