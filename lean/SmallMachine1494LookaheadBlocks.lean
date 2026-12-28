import SmallMachine1494Lookahead

/-!
# Changing the blocks in the 1494 delay game

The block simulation follows Zimmermann, *Finite-state Strategies in
Delay Games*, Lemma 1, p. 157 (https://arxiv.org/pdf/1709.03539#page=7).
Here we may restrict the input to concatenations of two longer words.
At a cut one visible new choice can supply k old choices. With a fixed
common prefix of k old choices no future information is needed at the
new cuts. Neither implication recovers the old game from the new one.
-/

namespace SmallMachine1494Symbolic.Delay
open SmallMachine1494Lift TwoLoops

variable {d k l m : Nat} {u v : List Tag}

/-- Replace each new choice by a sequence of old ones. The preview of the
next l new choices must supply exactly the k old choices at each cut. -/
theorem Ahead.regroup (h : Ahead d k u v) (code : Bool → List Bool)
    (preview : List Bool → List Bool)
    (size : ∀ t : List Bool, t.length = l → (preview t).length = k)
    (agree : ∀ (a : Bool) (t : List Bool), t.length = l →
      (code a ++ preview t).take k = preview ((a :: t).take l)) :
    Ahead d l (encode u v (code false)) (encode u v (code true)) := by
  obtain ⟨F, legal⟩ := h
  refine ⟨fun p t => F (p.flatMap code) (preview t), ?_⟩
  intro p a t len
  have run := legal.run (p.flatMap code) (code a) (preview t) (size t len)
  rw [agree a t len] at run
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases a <;> exact run

/-- k copies of one tag word, in order. -/
def copies (k : Nat) (u : List Tag) := (List.replicate k u).flatten

private theorem encode_copies (u v : List Tag) (a : Bool) (k : Nat) (s : List Bool) :
    encode u v (List.replicate k a ++ s) = copies k (block u v a) ++ encode u v s := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, encode, ih]
    simp only [copies, List.replicate_succ, List.flatten_cons, List.append_assoc, block]

/-- A fixed initial run of k choices hides the difference between the new
blocks for exactly as long as the old strategy needs at the cut. -/
theorem Ahead.padded (h : Ahead d k u v) :
    Ahead d 0 (copies k u ++ (u ++ v)) (copies k u ++ (v ++ u)) := by
  let code := fun a : Bool => List.replicate k false ++ [a, !a]
  have g := h.regroup (l := 0) code (fun _ => List.replicate k false)
    (by simp) (by
      intro a t _
      simp only [code, List.append_assoc]
      rw [List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self])
  simpa [code, encode_copies, block, encode] using g

/-- The same two new blocks work at every depth when k is fixed. They
are distinct and of equal length, but may have the same first label. -/
theorem online_pair_of_uniform (ne : u ++ v ≠ v ++ u) (h : ∀ d, Ahead d k u v) :
    ∃ x y : List Tag, x ≠ y ∧ x.length = y.length ∧ ∀ d, Ahead d 0 x y := by
  refine ⟨copies k u ++ (u ++ v), copies k u ++ (v ++ u),
    fun eq => ne (List.append_cancel_left eq), ?_, fun d => (h d).padded⟩
  simp only [List.length_append]
  omega

/-- When a new choice means at least k copies of its old block, seeing
one new choice is enough to supply the old window. -/
theorem Ahead.grouped (h : Ahead d k u v) (le : k ≤ m) :
    Ahead d 1 (copies m u) (copies m v) := by
  have g := h.regroup (l := 1) (fun a => List.replicate m a)
    (fun t => List.replicate k (t.headD false)) (by simp) (by
      intro a t _
      rw [List.take_append_of_le_length (by simpa using le), List.take_replicate,
        Nat.min_eq_left le]
      rfl)
  have rep (a : Bool) : encode u v (List.replicate m a) = copies m (block u v a) := by
    simpa [encode] using encode_copies u v a m []
  rw [rep, rep] at g
  exact g

/-- For a pair starting with different labels, grouping k+1 copies
preserves the fork at the first label, at the cost of one visible choice. -/
theorem one_pair_of_uniform {a b : Tag} (ne : a ≠ b)
    (h : ∀ d, Ahead d k (a :: u) (b :: v)) :
    ∃ x y : List Tag, (a :: x) ++ (b :: y) ≠ (b :: y) ++ (a :: x) ∧
      ∀ d, Ahead d 1 (a :: x) (b :: y) := by
  refine ⟨u ++ copies k (a :: u), v ++ copies k (b :: v), by simp [ne], ?_⟩
  intro d
  simpa only [copies, List.replicate_succ, List.flatten_cons, List.cons_append]
    using (h d).grouped (Nat.le_succ k)

/-- This reduction quantifies over *all* noncommuting words. The
right-hand side must include words with a common first label.
Neither side asserts survival at every depth. -/
theorem no_uniform_iff_no_online :
    (∀ x y : List Tag, x ++ y ≠ y ++ x → ∀ k, ∃ d, ¬ Ahead d k x y) ↔
    (∀ x y : List Tag, x ≠ y → x.length = y.length → ∃ d, ¬ Ahead d 0 x y) := by
  constructor
  · intro h x y ne len
    exact h x y (fun eq => ne (List.append_inj eq len).1) 0
  intro h x y ne k
  apply Classical.byContradiction
  intro none
  have all (d : Nat) : Ahead d k x y := Classical.byContradiction (fun bad => none ⟨d,bad⟩)
  obtain ⟨a,b,diff,len,online⟩ := online_pair_of_uniform ne all
  obtain ⟨d,bad⟩ := h a b diff len
  exact bad (online d)

/-- For pairs distinguished at the first label, the corresponding global
question reduces to one visible choice. Grouping changes both lengths. -/
theorem no_uniform_fork_iff_no_one :
    (∀ (a b : Tag) (x y : List Tag), a ≠ b → ∀ k, ∃ d, ¬ Ahead d k (a :: x) (b :: y)) ↔
    (∀ (a b : Tag) (x y : List Tag), a ≠ b → ∃ d, ¬ Ahead d 1 (a :: x) (b :: y)) := by
  constructor
  · exact fun h a b x y neq => h a b x y neq 1
  intro h a b x y ne k
  apply Classical.byContradiction
  intro none
  have all (d : Nat) : Ahead d k (a :: x) (b :: y) :=
    Classical.byContradiction (fun bad => none ⟨d,bad⟩)
  obtain ⟨s,t,_,one⟩ := one_pair_of_uniform ne all
  obtain ⟨d,bad⟩ := h a b s t ne
  exact bad (one d)

/-- Splitting at an interior cut determines one shared boundary. -/
theorem Cross.split {s r : Boundary} (h : Cross d s (u ++ v) r) :
    ∃ t, Cross d s u t ∧ Cross d t v r := by
  induction d generalizing s r u v with
  | zero => exact ⟨s, trivial, trivial⟩
  | succ d ih =>
    obtain ⟨w,first,proj,tail⟩ := h
    obtain ⟨x,y,rfl,left,right⟩ := project_split proj
    obtain ⟨z,zl,zr⟩ := ih tail
    rw [initial_append] at first
    let t : Boundary := fun | 0 => initial y (r 0) | i+1 => z i
    exact ⟨t, ⟨x,first,left,zl⟩, ⟨y,rfl,right,zr⟩⟩

/-- Move each cut to the end of the common prefix. The next choice
determines which lift to split there. This costs one visible choice. -/
theorem Ahead.rotate {x : List Tag} (h : Ahead d 0 (x ++ u) (x ++ v)) :
    Ahead d 1 (u ++ x) (v ++ x) := by
  obtain ⟨F,hF⟩ := h
  have piece (p : List Bool) (a : Bool) :
      ∃ z, Cross d (F p []) x z ∧ Cross d z (block u v a) (F (p ++ [a]) []) := by
    have edge := hF p a [] rfl
    apply Cross.split
    cases a <;> exact edge
  let cut := fun p a => Classical.choose (piece p a)
  refine ⟨fun p t => cut p (t.headD false), ?_⟩
  intro p a t _
  have joined := (Classical.choose_spec (piece p a)).2.append
    (Classical.choose_spec (piece (p ++ [a]) (t.headD false))).1
  cases a <;> exact joined

private theorem fork (ne : u ≠ v) (len : u.length = v.length) :
    ∃ (p : List Tag) (a b : Tag) (x y : List Tag),
      a ≠ b ∧ u = p ++ a :: x ∧ v = p ++ b :: y := by
  induction u generalizing v with
  | nil => exact False.elim (ne (List.length_eq_zero_iff.mp len.symm).symm)
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      by_cases same : a = b
      · subst b
        obtain ⟨p,i,j,x,y,diff,rfl,rfl⟩ := ih
          (fun eq => ne (congrArg (List.cons a) eq)) (Nat.succ.inj len)
        exact ⟨a :: p,i,j,x,y,diff,rfl,rfl⟩
      exact ⟨[],a,b,u,v,same,rfl,rfl⟩

/-- The cut can be shifted by the same amount at every depth. -/
theorem fork_of_online (ne : u ≠ v) (len : u.length = v.length)
    (h : ∀ d, Ahead d 0 u v) :
    ∃ (a b : Tag) (x y : List Tag), a ≠ b ∧ x.length = y.length ∧
      ∀ d, Ahead d 1 (a :: x) (b :: y) := by
  obtain ⟨p,a,b,x,y,diff,rfl,rfl⟩ := fork ne len
  refine ⟨a,b,x ++ p,y ++ p,diff,?_,fun d => (h d).rotate⟩
  simp only [List.length_append,List.length_cons] at len ⊢
  omega

/-- Thus the two reductions really do test the same global obstruction.
The particular words and their lengths are allowed to change. -/
theorem no_online_iff_no_one :
    (∀ x y : List Tag, x ≠ y → x.length = y.length → ∃ d, ¬ Ahead d 0 x y) ↔
    (∀ (a b : Tag) (x y : List Tag), a ≠ b → ∃ d, ¬ Ahead d 1 (a :: x) (b :: y)) := by
  constructor
  · intro h a b x y diff
    exact no_uniform_iff_no_online.mpr h (a :: x) (b :: y) (by simp [diff]) 1
  intro h x y ne len
  apply Classical.byContradiction
  intro none
  have all (d : Nat) : Ahead d 0 x y := Classical.byContradiction (fun bad => none ⟨d,bad⟩)
  obtain ⟨a,b,s,t,diff,_,one⟩ := fork_of_online ne len all
  obtain ⟨d,bad⟩ := h a b s t diff
  exact bad (one d)

end SmallMachine1494Symbolic.Delay
