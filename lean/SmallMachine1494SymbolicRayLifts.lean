import SmallMachine1494SymbolicRay

/-!
# Compatible lifts of a single infinite continuation

A one-sided specialization of the limit-set compactness argument in
Salo and Törmä, Lemma 1 (https://villesalo.com/article/OSaULSoFFoCA.pdf#page=4).
For one fixed spliced stream the finite witnesses can be chosen
consistently in both time and lift depth. The left boundary stays free.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift SmallMachineSlow

/-- The top row has index zero. The next position in a child row
supplies the bit that a finite test leaves free at its right edge. -/
def LiftHistory (a : Nat → Tag) : Prop :=
  ∃ rows : Nat → Nat → Tag, rows 0 = a ∧ ∀ d i,
    projectTag (rows (d+1) i) (parity (rows (d+1) (i+1))) = rows d i

def AllPrefixesLift (a : Nat → Tag) : Prop :=
  ∀ {w}, Reads a w → ∀ d, LiftDepth d w

private def front (a : Nat → Tag) (n : Nat) := (List.range n).map a

private theorem front_len (a : Nat → Tag) (n : Nat) : (front a n).length = n := by
  simp [front]

private theorem front_read (a : Nat → Tag) (n : Nat) : Reads a (front a n) := by
  intro i hi
  simp [front]

private theorem projected_length (v : List Tag) (r : Bit) :
    (project v r).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ _ ih => rw [project,List.length_cons,ih,List.length_cons]

private theorem interior (v : List Tag) (r : Bit) (i : Nat) (hi : i+1 < v.length)
    (h : i < (project v r).length) :
    projectTag v[i] (parity v[i+1]) = (project v r)[i] := by
  induction v generalizing i with
  | nil => simp at hi
  | cons t v ih =>
    cases i with
    | zero =>
      cases v with
      | nil => simp at hi
      | cons => rfl
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [project,List.getElem_cons_succ]
      apply ih

/-- Choose one preimage whose prefixes themselves lift to every depth.
For coordinate i we wait for i+1 to be present, so the finite terminal
bit never substitutes for an actual neighbor in the limit. -/
theorem AllPrefixesLift.child {a : Nat → Tag} (h : AllPrefixesLift a) :
    ∃ b, AllPrefixesLift b ∧ ∀ i, projectTag (b i) (parity (b (i+1))) = a i := by
  have samples (n : Nat) : ∃ v, (∃ r, project v r = front a n) ∧ LiftDepth n v := by
    obtain ⟨v,r,eq,lifts⟩ := h (front_read a n) (n+1)
    exact ⟨v,⟨r,eq⟩,lifts⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice samples
  have size (n : Nat) : (v n).length = n := by
    obtain ⟨r,eq⟩ := (hv n).1
    rw [← projected_length _ r, eq, front_len]
  let x := fun (k i : Nat) => (v k)[i]?.getD 0
  obtain ⟨b,_,limit⟩ := finite_diagonal x (fun _ _ => (0 : Fin 1))
  have agreeOn (L N : Nat) : ∃ k ≥ N, L ≤ (v k).length ∧ Reads b ((v k).take L) := by
    obtain ⟨k,large,agree⟩ := limit L (max L N)
    refine ⟨k,by omega,by rw [size]; omega,?_⟩
    intro i hi
    rw [List.getElem_take]
    rw [List.length_take] at hi
    have ok := (agree i (by omega)).1
    simpa only [x, List.getElem?_eq_getElem (show i < (v k).length by omega),
      Option.getD_some] using ok
  refine ⟨b,?_,?_⟩
  · intro w read d
    obtain ⟨k,deep,len,pref⟩ := agreeOn w.length d
    have sub := read.prefix_of pref (by rw [List.length_take_of_le len]; exact Nat.le_refl _)
    exact ((hv k).2.of_le deep).segment (sub.trans (List.take_prefix _ _)).isInfix
  · intro i
    obtain ⟨k,_,len,pref⟩ := agreeOn (i+2) 0
    obtain ⟨r,eq⟩ := (hv k).1
    have read : Reads a (project (v k) r) := eq.symm ▸ front_read _ _
    have hi := pref i (by rw [List.length_take_of_le len]; omega)
    have hj := pref (i+1) (by rw [List.length_take_of_le len]; omega)
    rw [List.getElem_take] at hi hj
    rw [← hi, ← hj]
    exact (interior _ r i (by omega) (by rw [projected_length]; omega)).trans (read i _)

theorem AllPrefixesLift.history {a : Nat → Tag} (h : AllPrefixesLift a) :
    LiftHistory a := by
  let Row := { b : Nat → Tag // AllPrefixesLift b }
  let child (b : Row) : Row := ⟨_, (Classical.choose_spec (AllPrefixesLift.child b.property)).1⟩
  let rows : Nat → Row := Nat.rec ⟨a,h⟩ (fun _ b => child b)
  exact ⟨fun d => (rows d).val, rfl,
    fun d => (Classical.choose_spec (AllPrefixesLift.child (rows d).property)).2⟩

/-- Conversely one infinite history supplies every finite prefix test.
To test n labels we read n+1 child labels and use the last one only
for its parity. -/
theorem liftHistory_iff {a : Nat → Tag} : LiftHistory a ↔ AllPrefixesLift a := by
  refine ⟨?_, fun h => AllPrefixesLift.history h⟩
  rintro ⟨rows,rfl,proj⟩
  have live (d k n : Nat) : LiftDepth d (front (rows k) n) := by
    induction d generalizing k n with
    | zero => trivial
    | succ d ih =>
      let v := front (rows (k+1)) (n+1)
      have len : v.length = n+1 := front_len _ _
      have read : Reads (rows (k+1)) v := front_read _ _
      have eq : (project v 0).take n = front (rows k) n := by
        apply List.ext_getElem (by rw [List.length_take, projected_length, len, front_len]; omega)
        intro i hi hj
        have lt : i+1 < v.length := by rw [front_len] at hj; omega
        rw [List.getElem_take, ← interior _ _ _ lt, read, read, proj, front_read]
      exact ⟨_,_,(project_cut v 0 n).1.trans eq, (ih (k+1) (n+1)).segment
        (List.take_prefix n v).isInfix⟩
  intro w read d
  have sub := read.prefix_of (front_read (rows 0) w.length) (by rw [front_len]; exact Nat.le_refl _)
  exact (live d 0 _).segment sub.isInfix

/-- Keep the first i labels, then use the infinite tail starting at j. -/
def crossStream (a : Nat → Tag) (i j t : Nat) : Tag :=
  if t < i then a t else a (j + (t-i))

theorem RecordRay.cross_history {D r : Nat} (p : RecordRay D r) {i j : Nat}
    (same : p.color i = p.color j) : LiftHistory (crossStream p.tag i j) := by
  apply AllPrefixesLift.history
  intro w read d
  let v := front p.tag (i+j+w.length)
  have len : v.length = i+j+w.length := front_len _ _
  have orig : Reads p.tag v := front_read _ _
  have part : Reads (crossStream p.tag i j) (v.take i ++ v.drop j) := by
    intro t ht
    have cut : (v.take i).length = i := List.length_take_of_le (by omega)
    by_cases lt : t < i
    · rw [List.getElem_append_left (by omega), List.getElem_take, orig, crossStream, if_pos lt]
    · rw [List.getElem_append_right (by omega), List.getElem_drop, orig, crossStream, if_neg lt, cut]
  have sub := read.prefix_of part (by rw [List.length_append, List.length_take, List.length_drop]; omega)
  exact (p.splice orig i j (by omega) (by omega) same d).segment sub.isInfix

end SmallMachine1494Symbolic
