import SmallMachine1494SymbolicClosedRay
import SmallMachine1494SymbolicRayCuts
import SmallMachine1494SymbolicRayLifts

/-!
# The binary tree forced by two returns on a closed record ray

Krieger, Rampersad and Shallit, proof of Lemma 3, use the two equal
length words uv and vu at a live vertex (arXiv:0711.4990, pp. 2–3).
Here the vertices are colors at actual first arrivals. The common-label
lemma forces noncommutation. We keep the initial word and the available
right contexts. Free lifts of the mixed words need not be genuine runs.
-/

namespace SmallMachine1494Symbolic
open SmallMachine1494Lift

namespace TwoLoops

/-- Read one of the two fixed blocks for each bit. -/
def encode (a b : List Tag) : List Bool → List Tag
  | [] => []
  | bit :: bits => (if bit then b else a) ++ encode a b bits

/-- The same prefix and blocks work for every sequence and every depth. -/
def Tree (x a b : List Tag) : Prop :=
  ∀ bits d, LiftDepth d (x ++ encode a b bits)

/-- Distinct binary strings really give distinct nodes, even across levels. -/
theorem injective {a b : List Tag} (diff : a ≠ b) (len : a.length = b.length) :
    Function.Injective (encode a b) := by
  have pos : 0 < a.length := by
    apply Nat.pos_of_ne_zero
    intro z
    exact diff ((List.length_eq_zero_iff.mp z).trans
      (List.length_eq_zero_iff.mp (len.symm.trans z)).symm)
  intro l
  induction l with
  | nil =>
    intro r eq
    cases r with
    | nil => rfl
    | cons t ts =>
      have e := congrArg List.length eq
      cases t <;> simp [encode] at e <;> omega
  | cons s ss ih =>
    intro r eq
    cases r with
    | nil =>
      have e := congrArg List.length eq
      rw [encode, encode, List.length_append, List.length_nil] at e
      split at e <;> omega
    | cons t ts =>
      rw [encode,encode] at eq
      have size : (if s then b else a).length = (if t then b else a).length := by
        cases s <;> cases t <;> simp [len]
      obtain ⟨head,tail⟩ := List.append_inj eq size
      have same : s = t := by
        cases s <;> cases t <;> simp_all [Ne.symm diff]
      rw [same, ih tail]

theorem encode_length {a b : List Tag} (len : a.length = b.length) (bits : List Bool) :
    (encode a b bits).length = bits.length * a.length := by
  induction bits with
  | nil => simp [encode]
  | cons bit bits ih =>
    rw [encode, List.length_append, ih, List.length_cons, Nat.succ_mul]
    cases bit <;> simp [len, Nat.add_comm]

/-- Removing the prefix only weakens the requirement. -/
theorem Tree.free {x a b : List Tag} (h : Tree x a b) : Tree [] a b :=
  fun bits d => (h bits d).segment ⟨x,[],by simp⟩

end TwoLoops

namespace RecordRay
open TwoLoops

variable {D r : Nat} {p : RecordRay D r} {q t : Fin r} {x u v s : List Tag}

/-- The mark is an actual first crossing, including the first departure. -/
def Mark (p : RecordRay D r) (i : Nat) (x : List Tag) : Prop :=
  Reads p.tag x ∧ ∃ w, x = 1 :: w ∧ Walk D (2^i) 1 2 D w ∧ StaysPositive 1 w

theorem Mark.bounds {i : Nat} (h : p.Mark i x) :
    i+1 ≤ x.length ∧ x.length ≤ i*D+1 ∧
      ∃ y, Path 0 x y ∧ 2^i ≤ y ∧ y < 2^(i+1) := by
  obtain ⟨_,w,rfl,walk,_⟩ := h
  obtain ⟨lo,hi,run⟩ := walk.arrival
  exact ⟨Nat.succ_le_succ lo,Nat.succ_le_succ hi,run⟩

/-- The second return is long enough to read the whole row at either
earlier record. It cannot run directly from the end of x. -/
theorem Mark.wrong_order {i j k : Nat} (a : p.Mark i x) (b : p.Mark j (x ++ u))
    (c : p.Mark k (x ++ u ++ v)) (lt : i < j) (len : j+1 ≤ v.length) :
    (∀ y, ¬ Path 0 (x ++ v) y) ∧ u ++ v ≠ v ++ u := by
  obtain ⟨_,px,bx⟩ := a.bounds.2.2
  obtain ⟨_,py,by'⟩ := b.bounds.2.2
  obtain ⟨_,pz,_⟩ := c.bounds.2.2
  have bad : ∀ y, ¬ Path 0 (x ++ v) y := by
    intro y path
    have e := (record_splice_iff px py bx by' (Nat.le_of_lt lt)
      (Nat.le_refl _) len pz (fun h => (Nat.ne_of_lt lt h).elim)).mp ⟨y,path⟩
    exact Nat.ne_of_lt lt e
  refine ⟨bad, fun comm => ?_⟩
  rw [List.append_assoc,comm,← List.append_assoc] at pz
  obtain ⟨y,wrong,_⟩ := Path.append_iff.mp pz
  exact bad y wrong

/-- u and v can be used independently. A common suffix may also be kept. -/
theorem Route.mix (a : p.Route q u q) (b : p.Route q v q) (bits : List Bool) :
    p.Route q (encode u v bits) q := by
  induction bits with
  | nil => exact .nil _
  | cons bit bits ih =>
    rw [encode]
    cases bit
    · exact a.append ih
    · exact b.append ih

theorem Closed.mix (h : p.Closed) (front : Reads p.tag x)
    (a : p.Route (p.color x.length) u (p.color x.length))
    (b : p.Route (p.color x.length) v (p.color x.length))
    (last : p.Route (p.color x.length) s t) (bits : List Bool) (d : Nat) :
    LiftDepth d (x ++ encode u v bits ++ s) := by
  have start : p.Route (p.color 0) x (p.color x.length) :=
    Route.segment (u := []) (v := x) front
  exact h ((start.append (a.mix b bits)).append last) d

theorem Closed.tree (h : p.Closed) (front : Reads p.tag x)
    (a : p.Route (p.color x.length) u (p.color x.length))
    (b : p.Route (p.color x.length) v (p.color x.length)) :
    Tree x u v := by
  intro bits d
  simpa using h.mix front a b (.nil _) bits d

/-- At a single recurrent color, the first mark can be arbitrarily late.
After choosing the *same* x and u, we get second returns v of unbounded
length. Only x, xu, xuv are required to be actual record prefixes. -/
theorem returns (p : RecordRay D r) :
    ∃ q, ∀ B : Nat, ∃ i j x u, B ≤ i ∧ i < j ∧
      p.Mark i x ∧ p.Mark j (x ++ u) ∧ p.color x.length = q ∧
      p.Route q u q ∧
      ∀ L : Nat, ∃ k v, j < k ∧ L ≤ v.length ∧ j+1 ≤ v.length ∧
        p.Mark k (x ++ u ++ v) ∧ p.Route q v q := by
  have marks (i : Nat) : ∃ x, p.Mark i x := by
    obtain ⟨w,walk,pos,read⟩ := p.records i
    exact ⟨_,read,w,rfl,walk,pos⟩
  obtain ⟨w,h⟩ := Classical.axiomOfChoice marks
  obtain ⟨q,frequent⟩ := cofinal_color (fun i => p.color (w i).length)
  have next (i : Nat) (color : p.color (w i).length = q) (L : Nat) :
      ∃ j u, i < j ∧ L ≤ u.length ∧ w i ++ u = w j ∧
        p.color (w j).length = q ∧ p.Route q u q := by
    obtain ⟨j,far,cj⟩ := frequent (i+1+(w i).length+L)
    have high := (h j).bounds.1
    obtain ⟨u,split⟩ := (h i).1.prefix_of (h j).1 (by omega)
    have read : Reads p.tag (w i ++ u) := by rw [split]; exact (h j).1
    have loop := Route.segment (p := p) read
    rw [split,cj,color] at loop
    have len := congrArg List.length split
    rw [List.length_append] at len
    exact ⟨j,u,by omega,by omega,split,cj,loop⟩
  refine ⟨q,fun B => ?_⟩
  obtain ⟨i,late,ci⟩ := frequent B
  obtain ⟨j,u,lt,_,eq,cj,first⟩ := next i ci 1
  refine ⟨i,j,w i,u,late,lt,h i,by rw [eq]; exact h j,ci,first,fun L => ?_⟩
  obtain ⟨k,v,gt,long,split,_,second⟩ := next j cj (L+j+1)
  exact ⟨k,v,gt,by omega,by omega,by rw [eq,split]; exact h k,second⟩

/-- All finite binary choices lift after the original prefix. In fact,
even the shorter unpaired words can be concatenated arbitrarily. -/
theorem Closed.two_loops (h : p.Closed) (B : Nat) :
    ∃ i j x u, B ≤ i ∧ i < j ∧ p.Mark i x ∧ p.Mark j (x ++ u) ∧
      ∀ L : Nat, ∃ k v, j < k ∧ L ≤ v.length ∧ j+1 ≤ v.length ∧
        p.Mark k (x ++ u ++ v) ∧ (∀ y, ¬ Path 0 (x ++ v) y) ∧
        u ++ v ≠ v ++ u ∧ Tree x u v ∧ Tree x (u ++ v) (v ++ u) := by
  obtain ⟨q,choose⟩ := p.returns
  obtain ⟨i,j,x,u,late,lt,a,b,eq,first,more⟩ := choose B
  refine ⟨i,j,x,u,late,lt,a,b,fun L => ?_⟩
  obtain ⟨k,v,gt,long,wide,c,second⟩ := more L
  obtain ⟨fake,ne⟩ := a.wrong_order b c lt wide
  subst q
  exact ⟨k,v,gt,long,wide,c,fake,ne,h.tree a.1 first second,
    h.tree a.1 (first.append second) (second.append first)⟩

end RecordRay

theorem Recognizer.two_loops {m M : Nat} (A : Recognizer m)
    (c : Certificate A.accepts) (small : m ≤ M) (pos : 2 ≤ M) :
    ∃ p : RecordRay (3*M/2-2) (M-1), ∀ B : Nat,
      ∃ i j x u, B ≤ i ∧ i < j ∧ p.Mark i x ∧ p.Mark j (x ++ u) ∧
        ∀ L : Nat, ∃ k v, j < k ∧ L ≤ v.length ∧ j+1 ≤ v.length ∧
          p.Mark k (x ++ u ++ v) ∧ (∀ y, ¬ Path 0 (x ++ v) y) ∧
          u ++ v ≠ v ++ u ∧ TwoLoops.Tree x u v ∧
          TwoLoops.Tree x (u ++ v) (v ++ u) := by
  obtain ⟨p,h⟩ := A.closedRay c small pos
  exact ⟨p,h.two_loops⟩

end SmallMachine1494Symbolic
