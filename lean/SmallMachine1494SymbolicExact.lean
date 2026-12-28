import SmallMachine1494SymbolicRepeat
import SmallMachine1494SymbolicPrefix
import SmallMachine1494Replay

/-!
# Exact path validators cannot support unbounded endpoints

The pumping argument from notes/1494-repeated-lifts.md. If every accepted
word is genuine from zero, then looping in the automaton along an accepted
run also loops in the integer dynamics. This does not assume that the
validator accepts every genuine word. The conclusion does *not* apply
when the validator can admit fictitious words.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift SmallMachine1494Free
open SmallMachine1494Replay (pigeon)

/-- A high row can gain at most one bit in each controlled tick. -/
theorem Path.width_bound {x z n : Nat} {w : List Tag} (h : Path x w z)
    (small : x < 2^n) : z < 2^(n + w.length) := by
  induction w generalizing x n with
  | nil => rw [Path] at h; simpa [← h]
  | cons t ts ih =>
    rw [Path] at h
    have hi := (admissible (state (choice t)) x).project n
    rw [Nat.div_eq_of_lt small] at hi
    have below : g (state (choice t)) x / 2^n < 2 := by
      rcases hi with e | e
      · rw [e]; decide +kernel
      · rw [e]; decide +kernel
    have next : g (state (choice t)) x < 2^(n+1) := by
      rw [Nat.pow_succ', ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      exact below
    simpa only [List.length_cons, show n+1+ts.length = n+(ts.length+1) by omega]
      using ih h.2 next

namespace Recognizer

variable {m : Nat} (D : Recognizer m)

/-- Every accepted word is a legal sequence of labels from the fixed start. -/
def GenuineOnly : Prop := ∀ w, D.accepts w → ∃ z, Path 0 w z

variable {D} {u v s w : List Tag} {x y z : Nat}

/-- Pump the middle word inside an accepting run. There are genuine runs
with arbitrarily many copies of it from the *same integer* after u. -/
theorem GenuineOnly.loop (sound : D.GenuineOnly)
    (acc : D.accepts (u ++ v ++ s)) (back : D.run D.start u = D.run D.start (u ++ v))
    (prefixPath : Path 0 u x) : Path x v x := by
  rw [run_append] at back
  have pump (k : Nat) :
      D.run (D.run D.start u) (List.replicate k v).flatten = D.run D.start u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, run_append, ← back, ih]
  apply repeat_return
  intro k
  have accepted : D.accepts (u ++ (List.replicate k v).flatten ++ s) := by
    unfold accepts at *
    rw [run_append, run_append, pump]
    rwa [run_append, run_append, ← back] at acc
  obtain ⟨_, whole⟩ := sound _ accepted
  obtain ⟨t,left,_⟩ := Path.append_iff.mp whole
  obtain ⟨a,first,copies⟩ := Path.append_iff.mp left
  exact ⟨k, Nat.le_refl _, t, (first.unique prefixPath) ▸ copies⟩

/-- Two cuts of an accepted run at the same automaton state must have
the same actual high row. -/
theorem GenuineOnly.same_row (sound : D.GenuineOnly)
    (acc : D.accepts (u ++ v ++ s)) (back : D.run D.start u = D.run D.start (u ++ v))
    (p : Path 0 u x) (q : Path 0 (u ++ v) y) : x = y := by
  obtain ⟨a,first,next⟩ := Path.append_iff.mp q
  have eq := first.unique p
  subst a
  exact (sound.loop acc back p).unique next

/-- The state after a leading 2 is dead because 0 is even. Keep only
the m−1 other possible states when finding a repeated cut. -/
private theorem cuts (sound : D.GenuineOnly) (acc : D.accepts w) (long : m-1 ≤ w.length) :
    ∃ u v s : List Tag, w = u ++ v ++ s ∧ 0 < v.length ∧
      D.run D.start u = D.run D.start (u ++ v) := by
  let dead := D.run D.start [2]
  let q (i : Nat) := D.run D.start (w.take i)
  have avoid (i : Nat) : q i ≠ dead := by
    intro h
    have impossible : D.accepts ([2] ++ w.drop i) := by
      rw [accepts, run_append, ← show D.run D.start (w.take i) = D.run D.start [2] from h,
        ← run_append, List.take_append_drop]
      exact acc
    obtain ⟨_, path⟩ := sound _ impossible
    rw [List.cons_append, Path] at path
    exact (by decide +kernel : SmallMachineSlow.low 0 ≠ parity 2) path.1
  let index (i : Nat) := if (q i).val < dead.val then (q i).val else (q i).val-1
  have bd (i : Nat) (_ : i ≤ m-1) : index i < m-1 := by
    have := avoid i
    unfold index
    split <;> omega
  obtain ⟨i,j,lt,le,same⟩ := pigeon (m-1) index bd
  have eq : q i = q j := by
    have hi := avoid i
    have hj := avoid j
    unfold index at same
    split at same <;> split at same <;> omega
  have splice : w.take i ++ (w.take j).drop i = w.take j := by
    have h := List.take_append_drop i (w.take j)
    rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at h
  refine ⟨w.take i, (w.take j).drop i, w.drop j, ?_, ?_, ?_⟩
  · rw [splice, List.take_append_drop]
  · rw [List.length_drop, List.length_take]; omega
  · rw [splice]; exact eq

/-- An accepted simple path needs a different live state per vertex,
plus a dead state for the invalid first label. -/
theorem GenuineOnly.distinct_rows (sound : D.GenuineOnly) (acc : D.accepts w)
    (path : Path 0 w z)
    (simple : ∀ u v s : List Tag, w = u ++ v ++ s → 0 < v.length →
      ∀ x, Path 0 u x → ¬ Path 0 (u ++ v) x) : w.length + 2 ≤ m := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,v,s,rfl,pos,back⟩ := cuts sound acc (by omega)
  obtain ⟨y,first,_⟩ := Path.append_iff.mp path
  obtain ⟨x,start,_⟩ := Path.append_iff.mp first
  have same := sound.same_row acc back start first
  exact simple u v s rfl pos x start (same.symm ▸ first)

/-- Each accepted endpoint has an accepted representative of length
strictly smaller than the number of states left after removing one dead state. -/
theorem GenuineOnly.shorten (sound : D.GenuineOnly)
    (acc : D.accepts w) (path : Path 0 w z) :
    ∃ t : List Tag, t.length < m-1 ∧ D.accepts t ∧ Path 0 t z := by
  induction w using WellFounded.induction (measure (List.length (α := Tag))).wf with
  | h w ih =>
    by_cases small : w.length < m-1
    · exact ⟨w, small, acc, path⟩
    obtain ⟨u,v,s,rfl,pos,back⟩ := cuts sound acc (by omega)
    obtain ⟨y,first,last⟩ := Path.append_iff.mp path
    obtain ⟨x,start,_⟩ := Path.append_iff.mp first
    have same := sound.same_row acc back start first
    apply ih (u ++ s)
    · change (u ++ s).length < (u ++ v ++ s).length
      simp only [List.length_append]
      omega
    · rw [accepts, run_append, back, ← run_append]
      exact acc
    · exact Path.append_iff.mpr ⟨x, start, same.symm ▸ last⟩

theorem GenuineOnly.endpoint_bound (sound : D.GenuineOnly)
    (acc : D.accepts w) (path : Path 0 w z) : z < 2^(m-2) := by
  obtain ⟨t,lt,_,short⟩ := sound.shorten acc path
  have bound := short.width_bound (n := 0) (by decide)
  rw [Nat.zero_add] at bound
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))

/-- As the required endpoint grows, genuine-only validation needs
at least one more state for each further bit of required height. -/
theorem GenuineOnly.states {n : Nat} (sound : D.GenuineOnly)
    (acc : D.accepts w) (path : Path 0 w z) (high : 2^n ≤ z) : n+3 ≤ m := by
  have bound := sound.endpoint_bound acc path
  apply Classical.byContradiction
  intro h
  exact (Nat.not_lt_of_ge high) (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem GenuineOnly.no_certificate (sound : D.GenuineOnly) : ¬ Certificate D.accepts := by
  intro c
  obtain ⟨_,_,acc,path,high⟩ := c.large m
  have := sound.states acc path high
  omega

end Recognizer
end SmallMachine1494Symbolic
