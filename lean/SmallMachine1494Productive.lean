import SmallMachine1494RecordTree

/-!
# A local certificate for arbitrarily late records on 1494

To prove a class productive it suffices to include the one-letter B and
supply a solution v of up(v) = A :: w in the class for each member w.
No height or accessibility conditions need be imposed on the language.
Projection onto a fixed suffix gives arbitrarily long paths in a finite
graph. A loop on such a path can be prepared from the all-A stack.

The converse extracts a class using unbounded descendant depth and
finite branching. It has no computational content for deciding membership.
-/

namespace SmallMachine1494Productive
open SmallMachineSlow SmallMachineGrowth SmallMachine1494RecordTree
open SmallMachine1494Replay SmallMachine1494Loop SmallMachine1494FixedClock

abbrev Word := List State

/-- We may choose a different preimage for each word. -/
def Continues (P : Word → Prop) : Prop :=
  ∀ w, P w → ∃ v, P v ∧ up v = 0 :: w

/-- Removing the first scanner preserves path length. -/
private theorem project (q : State) (v : Word) (s : List Bit) :
    ∃ t, t.length = s.length ∧ walk v t = (walk (q::v) s).tail := by
  induction s generalizing q v with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons b s ih =>
    have lo : low b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    obtain ⟨t,len,e⟩ := ih (next 1494 q b) (feed 1494 v (out 1494 q b)).1
    refine ⟨low (out 1494 q b)::t,by simp [len],?_⟩
    rw [walk_cons,walk_cons,feed,lo]
    have bit : (low (out 1494 q b)).val = out 1494 q b := Nat.mod_mod _ _
    rw [bit]
    exact e

theorem histories {P : Word → Prop} (h : Continues P) {w : Word} (a : P w)
    (d : Nat) : ∃ u s, s.length = d ∧ walk u s = w := by
  induction d generalizing w with
  | zero => exact ⟨w,[],rfl,rfl⟩
  | succ d ih =>
    obtain ⟨v,b,e⟩ := h w a
    obtain ⟨u,s,len,eq⟩ := ih b
    have finish : walk u (s ++ [0]) = 0 :: w := by
      rw [walk_append,eq]
      exact e
    cases u with
    | nil =>
      have := walk_length [] (s ++ [0])
      simp [finish] at this
    | cons q u =>
      obtain ⟨t,l,r⟩ := project q u (s ++ [0])
      rw [finish,List.tail_cons] at r
      exact ⟨u,t,by simp [l,len],r⟩

/-- The bound depends only on the number of scanners left after projection. -/
theorem reachable_of_history (u : Word) (s : List Bit) (long : 3^u.length ≤ s.length) :
    Reach (walk u s) := by
  obtain ⟨i,j,lt,le,eq⟩ := pigeon (3^u.length)
    (fun i => code (walk u (s.take i))) (fun i _ => by
      simpa only [walk_length] using code_bound (walk u (s.take i)))
  have same := code_inj (by rw [walk_length,walk_length]) eq
  let seg := (s.drop i).take (j-i)
  have pos : seg ≠ [] := by
    apply List.length_pos_iff.mp
    simp only [seg,List.length_take,List.length_drop]
    omega
  have loop : walk (walk u (s.take i)) seg = walk u (s.take i) := by
    rw [← walk_append,show s.take i ++ seg = s.take j by
      unfold seg; rw [← List.take_add, Nat.add_sub_of_le (by omega : i ≤ j)]]
    exact same.symm
  obtain ⟨t,e⟩ := lift_loop _ _ pos loop
  rw [walk_length] at e
  exact ⟨t ++ s.drop i, by rw [walk_length,walk_append,e,← walk_append,List.take_append_drop]⟩

theorem automatic {P : Word → Prop} (h : Continues P) {w : Word} (a : P w) :
    Reach w := by
  obtain ⟨u,s,len,rfl⟩ := histories h a (3^w.length)
  rw [walk_length] at len
  exact reachable_of_history u s (Nat.le_of_eq len.symm)

theorem length_step {v w : Word} (e : up v = 0::w) : v.length = w.length+1 := by
  have h := length_up v
  rw [e,List.length_cons] at h
  exact h.symm

/-- Once the parent is a node, every reachable preimage is a node. -/
theorem child {v w : Word} (a : Node w) (b : Reach v) (e : up v = 0::w) :
    Node v := by
  have len := length_step e
  have z (u : Word) : height (0 :: u) = height u := by
    simp only [height,stack,scan_zero,show flush 1494 0 = 0 by rfl]
  refine ⟨b,?_,?_⟩
  · have m := height_up v
    rw [e,z,a.2.1] at m
    omega
  · intro i hi
    cases i with
    | zero => exact Nat.le_refl _
    | succ j =>
      have m := height_up (v.take (j+1))
      rw [← prefix_up,e,List.take_succ_cons,z] at m
      have := a.2.2 j (by omega)
      omega

theorem root : Node [1] := by
  refine ⟨⟨[1],rfl⟩,by decide +kernel,?_⟩
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  exact Nat.le_refl _

theorem restrict {P : Word → Prop} (h : Continues P) :
    Continues (fun w => P w ∧ Node w) := by
  rintro w ⟨a,b⟩
  obtain ⟨v,av,e⟩ := h w a
  exact ⟨v,⟨av,child b (automatic h av) e⟩,e⟩

theorem local_certificate {P : Word → Prop} (start : P [1]) (h : Continues P) :
    ∀ b, ¬ Works (fun _ => b) := by
  apply tree_iff.mpr
  have all (b : Nat) : ∃ w : Word, w.length = b+1 ∧ P w ∧ Node w := by
    induction b with
    | zero => exact ⟨[1],rfl,start,root⟩
    | succ b ih =>
      obtain ⟨w,len,a⟩ := ih
      obtain ⟨v,c,e⟩ := restrict h w a
      exact ⟨v,by rw [length_step e,len],c⟩
  intro b
  obtain ⟨w,len,_,a⟩ := all b
  exact ⟨w,len,a⟩

/-! ## The local test is complete by finite branching -/

/-- No node test is performed, even on the words in the middle of a chain. -/
def Lasts (w : Word) : Nat → Prop
  | 0 => True
  | d+1 => ∃ v, up v = 0::w ∧ Lasts v d

def Live (w : Word) : Prop := ∀ d, Lasts w d

private theorem trim {w : Word} {d n : Nat} (h : Lasts w n) (le : d ≤ n) : Lasts w d := by
  induction d generalizing w n with
  | zero => trivial
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,e,b⟩ := h
      exact ⟨v,e,ih b (by omega)⟩

private theorem words (n : Nat) : ∃ s : List Word, ∀ v : Word, v.length = n → v ∈ s := by
  induction n with
  | zero =>
    exact ⟨[[]],fun v h => by simp [List.eq_nil_of_length_eq_zero h]⟩
  | succ n ih =>
    obtain ⟨s,a⟩ := ih
    refine ⟨([0,1,2] : List State).flatMap (fun q => s.map (q :: ·)), ?_⟩
    intro v len
    cases v with
    | nil => contradiction
    | cons q v =>
      rw [List.length_cons] at len
      exact List.mem_flatMap.mpr ⟨q, (by decide : ∀ q : State, q ∈ [0,1,2]) q,
        List.mem_map_of_mem (a v (by omega))⟩

private theorem common_bound (w : Word) (s : List Word)
    (none : ∀ v, up v = 0::w → ¬ Live v) :
    ∃ d, ∀ v ∈ s, up v = 0::w → ¬ Lasts v d := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons q s ih =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨n,a⟩ : ∃ n, up q = 0::w → ¬ Lasts q n := by
      by_cases e : up q = 0::w
      · have failed := none q e
        unfold Live at failed
        obtain ⟨n,b⟩ := Classical.not_forall.mp failed
        exact ⟨n,fun _ => b⟩
      exact ⟨0,fun eq => (e eq).elim⟩
    refine ⟨max d n, ?_⟩
    intro v mem eq b
    rcases List.mem_cons.mp mem with rfl | m
    · exact a eq (trim b (Nat.le_max_right _ _))
    · exact h _ m eq (trim b (Nat.le_max_left _ _))

theorem live_continues : Continues Live := by
  intro w h
  apply Classical.byContradiction
  intro fail
  obtain ⟨s,all⟩ := words (w.length+1)
  obtain ⟨d,bound⟩ := common_bound w s (fun v e a => fail ⟨v,a,e⟩)
  obtain ⟨v,e,a⟩ := h (d+1)
  exact bound v (all v (length_step e)) e a

theorem maximal {P : Word → Prop} (h : Continues P) {w : Word} (a : P w) :
    Live w := by
  intro d
  induction d generalizing w with
  | zero => trivial
  | succ d ih =>
    obtain ⟨v,b,e⟩ := h w a
    exact ⟨v,e,ih b⟩

private theorem path_to_root {w : Word} {n : Nat} (a : Node w) (len : w.length = n+1)
    {k : Nat} (b : Lasts w k) : Lasts [1] (k+n) := by
  induction n generalizing k w with
  | zero =>
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp len
    have eq := a.2.1
    have id : q = 1 :=
      (by decide +kernel : ∀ s : State, height [s] = 2 → s = 1) q eq
    subst q
    exact b
  | succ n ih =>
    obtain ⟨u,e,node⟩ := parent a (by omega)
    have := length_step e
    rw [show k + (n+1) = k+1+n by omega]
    exact ih node (by omega) (k := k+1) ⟨w,e,b⟩

theorem free_iff : Live [1] ↔ ∀ b, ¬ Works (fun _ => b) := by
  refine ⟨fun h => local_certificate h live_continues, ?_⟩
  intro none n
  obtain ⟨w,len,a⟩ := tree_iff.mp none n
  simpa using path_to_root a len (k := 0) trivial

/-- For a proof by local closure it is legitimate to let the predicate
accept unrelated words. Restriction to genuine nodes can happen afterwards. -/
theorem certificate_iff :
    (∃ P : Word → Prop, P [1] ∧ Continues P) ↔ ∀ b, ¬ Works (fun _ => b) :=
  ⟨fun ⟨_,a,h⟩ => local_certificate a h, fun none => ⟨Live,free_iff.mpr none,live_continues⟩⟩

theorem node_class_iff :
    (∃ P : Word → Prop, (∃ w, P w) ∧ (∀ w, P w → Node w) ∧ Continues P) ↔
      ∀ b, ¬ Works (fun _ => b) := by
  constructor
  · rintro ⟨P,⟨w,a⟩,sound,h⟩
    have node := sound w a
    have pos : 0 < w.length := by
      cases w with
      | nil => have eq := node.2.1; exact (by decide +kernel : ¬ height [] = 1) eq |>.elim
      | cons => simp
    apply free_iff.mp
    intro d
    have p := path_to_root node (n := w.length-1) (by omega) (maximal h a d)
    exact trim p (by omega)
  · intro none
    exact ⟨fun w => Live w ∧ Node w,⟨[1],free_iff.mpr none,root⟩,
      fun _ a => a.2,restrict live_continues⟩

/-- Any single empty level in the unfiltered tree suffices. -/
theorem free_empty {d : Nat} (h : ¬ Lasts [1] d) :
    Works (fun _ => 2^(3^(d+1) + 3*(d+1))) ∧ SmallMachineBound.Cycles 1494 := by
  apply empty_level
  intro w len node
  apply h
  simpa using path_to_root node len (k := 0) trivial

end SmallMachine1494Productive
