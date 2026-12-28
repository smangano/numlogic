import SmallMachine1494SymbolicRay

/-!
# What a repeated color on a record ray must permit

Apply the ordinary cut argument to actual first arrivals. Enough common
labels determine the source row exactly (Path.common_labels). At equal
colors we therefore get two different verdicts: every free lift depth
permits the crossed word, but an actual run from zero is impossible
unless the two record indices coincide.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

variable {D r : Nat}

/-- Each record gives a genuine left context. We may continue to a
single later mark before cutting right contexts for all records ≤ B. -/
private theorem RecordRay.contexts (p : RecordRay D r) :
    ∃ (left : Nat → List Tag) (row : Nat → Nat),
      (∀ i, Reads p.tag (left i) ∧ Path 0 (left i) (row i) ∧
        2^i ≤ row i ∧ row i < 2^(i+1)) ∧
      ∀ B, ∃ w z, Reads p.tag w ∧ Path 0 w z ∧
        ∀ i ≤ B, (left i).length + (B+1) ≤ w.length := by
  obtain ⟨u,h⟩ := Classical.axiomOfChoice p.records
  have arrivals := fun i => (h i).1.arrival
  obtain ⟨x,rows⟩ := Classical.axiomOfChoice (fun i => (arrivals i).2.2)
  refine ⟨fun i => 1 :: u i, x, fun i => ⟨(h i).2.2, rows i⟩, ?_⟩
  intro B
  let m := B*D + (B+1)
  refine ⟨_,_,(h m).2.2, (rows m).1, ?_⟩
  intro i le
  have lo := (arrivals m).1
  have hi := Nat.le_trans (arrivals i).2.1 (Nat.mul_le_mul_right D le)
  simp only [List.length_cons]
  unfold m at lo ⊢
  omega

/-- On the genuine path, a long enough suffix identifies its source
through the low bits. The statement needs no lift assumption. -/
theorem record_splice_iff {i j B x y z : Nat} {u v s : List Tag}
    (ix : Path 0 u x) (jy : Path 0 v y)
    (xi : 2^i ≤ x ∧ x < 2^(i+1)) (yj : 2^j ≤ y ∧ y < 2^(j+1))
    (ib : i ≤ B) (jb : j ≤ B) (long : B+1 ≤ s.length)
    (real : Path 0 (v ++ s) z) (same : i = j → u = v) :
    (∃ t, Path 0 (u ++ s) t) ↔ i = j := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,px,sx⟩ := Path.append_iff.mp h
    obtain ⟨_,py,sy⟩ := Path.append_iff.mp real
    have eq := sx.common_labels sy
    rw [px.unique ix, py.unique jy,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le xi.2 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le yj.2 (Nat.pow_le_pow_right (by decide) (by omega)))] at eq
    have forward (lt : i < j) : x < y :=
      Nat.lt_of_lt_of_le xi.2 (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) yj.1)
    have back (lt : j < i) : y < x :=
      Nat.lt_of_lt_of_le yj.2 (Nat.le_trans (Nat.pow_le_pow_right (by decide) lt) xi.1)
    omega
  · intro e
    rw [same e]
    exact ⟨z,real⟩

/-- Pick one color seen at arbitrarily high records. For *every* B,
all selected records up to B can be compared in one common prefix.
Every entry of the resulting matrix passes every finite lift depth.
Exactly the diagonal entries are genuine. Each entry may have its own
lift witnesses. This is a necessary condition, not a contradiction. -/
theorem RecordRay.crossings (p : RecordRay D r) :
    ∃ (left : Nat → List Tag) (q : Fin r),
      (∀ i, Reads p.tag (left i) ∧ ∃ x, Path 0 (left i) x ∧ 2^i ≤ x ∧ x < 2^(i+1)) ∧
      (∀ n, ∃ i ≥ n, p.color (left i).length = q) ∧
      ∀ B, ∃ w z, Reads p.tag w ∧ Path 0 w z ∧
        (∀ j ≤ B, left j ++ w.drop (left j).length = w ∧
          B+1 ≤ (w.drop (left j).length).length) ∧
        ∀ i ≤ B, ∀ j ≤ B, p.color (left i).length = q → p.color (left j).length = q →
          (∀ d, LiftDepth d (left i ++ w.drop (left j).length)) ∧
          ((∃ t, Path 0 (left i ++ w.drop (left j).length) t) ↔ i = j) := by
  obtain ⟨left,x,rows,long⟩ := p.contexts
  obtain ⟨q,many⟩ := cofinal_color (fun i => p.color (left i).length)
  refine ⟨left,q,fun i => ⟨(rows i).1,x i,(rows i).2⟩,many,?_⟩
  intro B
  obtain ⟨w,z,read,real,len⟩ := long B
  have le (i) (hi : i ≤ B) : (left i).length ≤ w.length :=
    Nat.le_trans (Nat.le_add_right _ _) (len i hi)
  have take (i) (hi : i ≤ B) : left i = w.take (left i).length :=
    List.prefix_iff_eq_take.mp ((rows i).1.prefix_of read (le i hi))
  have split (i) (hi : i ≤ B) : left i ++ w.drop (left i).length = w ∧
      B+1 ≤ (w.drop (left i).length).length := by
    constructor
    · exact congrArg (fun u => u ++ w.drop (left i).length) (take i hi) |>.trans
        (List.take_append_drop _ _)
    · rw [List.length_drop]
      have := len i hi
      omega
  refine ⟨w,z,read,real,split,?_⟩
  intro i hi j hj a b
  constructor
  · intro d
    have ok := p.splice read _ _ (le i hi) (le j hj) (a.trans b.symm) d
    rwa [← take i hi] at ok
  · exact record_splice_iff (rows i).2.1 (rows j).2.1 (rows i).2.2 (rows j).2.2
      hi hj (split j hj).2 (by rw [(split j hj).1]; exact real) (congrArg left)

/-- Even allowing every starting row below an arbitrary fixed ceiling
does not rescue the crossing. Keep the *same* early cut u as the
ceiling increases. The suffix is taken after a later cut of that color. -/
theorem RecordRay.no_bounded_starts (p : RecordRay D r) :
    ∃ u, Reads p.tag u ∧ (∃ x, Path 0 u x) ∧
      ∀ b : Nat, ∃ v s, Reads p.tag (v ++ s) ∧ (∃ z, Path 0 (v ++ s) z) ∧
        p.color u.length = p.color v.length ∧ (∀ d, LiftDepth d (u ++ s)) ∧
        ∀ x < 2^b, ∀ z, ¬ Path x (u ++ s) z := by
  obtain ⟨left,q,rows,many,compare⟩ := p.crossings
  obtain ⟨i,_,ci⟩ := many 0
  obtain ⟨_,real,_⟩ := (rows i).2
  refine ⟨left i,(rows i).1,⟨_,real⟩,?_⟩
  intro b
  obtain ⟨j,large,cj⟩ := many (i + b + (left i).length)
  have le : i ≤ j := by omega
  obtain ⟨w,z,read,path,parts,all⟩ := compare j
  obtain ⟨eq,long⟩ := parts j (Nat.le_refl _)
  obtain ⟨y,first,lo,hi⟩ := (rows j).2
  have orig : Path 0 (left j ++ w.drop (left j).length) z := by rwa [eq]
  refine ⟨left j,w.drop (left j).length,by rwa [eq],⟨z,orig⟩,ci.trans cj.symm,
    (all i le j (Nat.le_refl _) ci cj).1,?_⟩
  intro x small t other
  obtain ⟨_,before,after⟩ := Path.append_iff.mp orig
  obtain ⟨a,early,late⟩ := Path.append_iff.mp other
  have low : a < 2^j := Nat.lt_of_lt_of_le (early.width_bound small)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have conflict := late.common_labels after
  rw [before.unique first,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) long))] at conflict
  omega

end SmallMachine1494Symbolic
