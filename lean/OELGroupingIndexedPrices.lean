import OELGroupingExclusions

/-!
# Checking an indexed family of price witnesses

A rule for a suffix s prices every context beginning with s. When prepending
a letter i, it suffices to exhibit a forbidden prefix of i::s or any priced
prefix of i::s paying the required amount. Taking the maximum applicable
price turns these local witnesses into a potential on the original graph.
This avoids materializing a longest-match scan in every kernel check.
-/

namespace OELGrouping.Exclusions.IndexedPrices

/-- A reference to a forbidden word or to a price witness in the tree. -/
inductive Target where
  | ban (index : Nat)
  | pay (key : Nat)

/-- Drop at least one letter from a forbidden word. Two witnesses are
given for the two moves in the alphabet. -/
structure Row where
  source : Nat
  skip : Nat
  price : Int
  first : Target
  second : Target

inductive Tree where
  | nil
  | node (value : Row) (left right : Tree)

def Tree.rows : Tree → List Row
  | .nil => []
  | .node r l t => r :: (l.rows ++ t.rows)

/-- Read the binary address low bit first, with 1 marking the node. -/
def Tree.find : Tree → Nat → Option Row
  | .nil, _ => none
  | .node r l t, k =>
    if k = 1 then some r
    else if k % 2 = 0 then l.find (k / 2) else t.find (k / 2)

theorem found {T : Tree} {k : Nat} {r : Row} (h : T.find k = some r) : r ∈ T.rows := by
  induction T generalizing k with
  | nil => contradiction
  | node x l t il it =>
    simp only [Tree.find] at h
    simp only [Tree.rows, List.mem_cons, List.mem_append]
    split at h
    · exact .inl (Option.some.inj h).symm
    · split at h
      · exact .inr (.inl (il h))
      · exact .inr (.inr (it h))

/-- A row always names a proper suffix or the empty context, including
out-of-range hints. No index is trusted to establish membership. -/
def Row.word (r : Row) (F : List Word) : Word :=
  ((F[r.source]?).getD []).drop (r.skip + 1)

private theorem dropped (w : Word) (k : Nat) :
    w.drop (k+1) = [] ∨ w.drop (k+1) ∈ proper w := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => exact .inl rfl
    | cons i u => exact .inr (List.mem_cons_self ..)
  | succ k ih =>
    cases w with
    | nil => exact .inl rfl
    | cons i u =>
      rcases ih u with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem inStates (r : Row) (F : List Word) : r.word F ∈ states F := by
  simp only [Row.word, states, List.mem_eraseDups, List.mem_cons, List.mem_flatMap]
  cases e : F[r.source]? with
  | none => exact .inl rfl
  | some w =>
    rcases dropped w r.skip with h | h
    · exact .inl h
    · exact .inr ⟨w,List.mem_of_getElem? e,h⟩

def step (F : List Word) (T : Tree) (s : Word) (needed : Int) : Target → Bool
  | .ban n => match F[n]? with
    | some w => decide (w <+: s)
    | none => false
  | .pay k => match T.find k with
    | some r => decide (needed ≤ r.price ∧ r.word F <+: s)
    | none => false

def rowOK (F : List Word) (T : Tree) (i j a b d : Int) (r : Row) : Bool :=
  decide (r.price ≤ d) &&
  step F T (i :: r.word F) (b * i - a + r.price) r.first &&
  step F T (j :: r.word F) (b * j - a + r.price) r.second

def Tree.every (f : Row → Bool) : Tree → Bool
  | .nil => true
  | .node r l t => f r && l.every f && t.every f

private theorem every_mem {f : Row → Bool} {T : Tree} (h : T.every f = true) :
    ∀ r ∈ T.rows, f r = true := by
  induction T with
  | nil => simp [Tree.rows]
  | node x l t il it =>
    simp only [Tree.every, Bool.and_eq_true] at h
    intro r hr
    simp only [Tree.rows, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · exact h.1.1
    · exact il h.1.2 r hr
    · exact it h.2 r hr

def valid (F : List Word) (T : Tree) (i j a b d : Int) : Bool :=
  decide (0 < b) && step F T [] 0 (.pay 1) && T.every (rowOK F T i j a b d)

variable {F : List Word} {T : Tree} {i j a b d : Int}

private theorem paid {s : Word} {k : Nat} {z : Int} (h : step F T s z (.pay k) = true) :
    ∃ r ∈ T.rows, z ≤ r.price ∧ r.word F <+: s := by
  simp only [step] at h
  split at h
  · next e => exact ⟨_,found e,of_decide_eq_true h⟩
  · contradiction

private theorem prefix_context {s w : Word} (hs : s ∈ states F) (h : s <+: w) :
    s <+: (context F w).val := by
  have m : s ∈ candidates F w := List.mem_filter.mpr ⟨hs,decide_eq_true h⟩
  exact List.prefix_of_prefix_length_le h (context_prefix _ _)
    (List.le_apply_maxOn_of_mem (f := List.length) m)

private theorem transfer {s w : Word} {k : Target} {z : Int}
    (h : step F T (i :: s) z k = true) (pref : s <+: w) (legal : Allowed F i w) :
    ∃ r ∈ T.rows, z ≤ r.price ∧ r.word F <+: (context F (i :: w)).val := by
  have longer : i :: s <+: i :: w := List.cons_prefix_cons.mpr ⟨rfl,pref⟩
  cases k with
  | ban n =>
    simp only [step] at h
    split at h
    · next e => exact (legal _ (List.mem_of_getElem? e) ((of_decide_eq_true h).trans longer)).elim
    · contradiction
  | pay n =>
    obtain ⟨r,hr,hz,hp⟩ := paid h
    exact ⟨r,hr,hz,prefix_context (inStates ..) (hp.trans longer)⟩

private def matchingRows (T : Tree) (F : List Word) (w : Word) :=
  T.rows.filter (fun r => decide (r.word F <+: w))

private theorem match_iff {w : Word} {r : Row} :
    r ∈ matchingRows T F w ↔ r ∈ T.rows ∧ r.word F <+: w := by simp [matchingRows]

private theorem nonempty (h : valid F T i j a b d = true) (w : Word) :
    matchingRows T F w ≠ [] := by
  obtain ⟨r,hr,_,hp⟩ := paid (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  exact List.ne_nil_of_mem (match_iff.mpr ⟨hr,hp.trans List.nil_prefix⟩)

def price (h : valid F T i j a b d = true) (v : Vertex F) : Int :=
  (List.maxOn Row.price (matchingRows T F v.val) (nonempty h v.val)).price

private theorem atLeast (h : valid F T i j a b d = true) (v : Vertex F) {z : Int}
    (witness : ∃ r ∈ T.rows, z ≤ r.price ∧ r.word F <+: v.val) : z ≤ price h v := by
  obtain ⟨r,hr,le,hp⟩ := witness
  exact Int.le_trans le (List.le_apply_maxOn_of_mem (f := Row.price) (match_iff.mpr ⟨hr,hp⟩))

/-- Every accepted witness table supplies a certificate in the original
checker. The table need not be in any particular order or exhaustive. -/
theorem checked (h : valid F T i j a b d = true) :
    Checked [i,j] F a b d (price h) := by
  have test := h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at test
  refine ⟨test.1.1, ?_⟩
  intro v _
  let r := List.maxOn Row.price (matchingRows T F v.val) (nonempty h v.val)
  have hm : r ∈ matchingRows T F v.val := List.maxOn_mem
  obtain ⟨hr,hp⟩ := match_iff.mp hm
  have row := every_mem test.2 r hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at row
  constructor
  · obtain ⟨u,hu,lo,pre⟩ := paid test.1.2
    have base := atLeast h (context F []) ⟨u,hu,lo,pre.trans List.nil_prefix⟩
    change r.price - _ ≤ d
    have := row.1.1
    omega
  · intro m hm ok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact atLeast h _ (transfer row.1.2 hp ok)
    · exact atLeast h _ (transfer row.2 hp ok)

namespace Controls

/-- G is forbidden and S is a self-loop. Bad bans, bad addresses and
underpriced moves must all fail, even with a valid empty start. -/
private def singleton (g s : Target) : Tree :=
  .node ⟨0, 0, 0, g, s⟩ .nil .nil

example : valid [[1]] (singleton (.ban 0) (.pay 1)) 1 (-2) 0 1 0 = true := by decide +kernel
example : valid [[1]] (singleton (.ban 1) (.pay 1)) 1 (-2) 0 1 0 = false := by decide +kernel
example : valid [[1]] (singleton (.ban 0) (.pay 2)) 1 (-2) 0 1 0 = false := by decide +kernel
example : valid [[1]] (singleton (.pay 1) (.pay 1)) 1 (-2) 0 1 0 = false := by decide +kernel
example : valid [[1]] (singleton (.ban 0) (.ban 0)) 1 (-2) 0 1 0 = false := by decide +kernel

end Controls
end OELGrouping.Exclusions.IndexedPrices
