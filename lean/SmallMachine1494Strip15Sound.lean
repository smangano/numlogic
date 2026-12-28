import SmallMachine1494Strip15Table
import SmallMachine1494Strip15Paths

/-!
# Soundness of the fifteen-cell check

Only the Boolean success of the checker is used here. A checked node
contains every actual successor required by the output gap rule. Thus a
real prefix ends at a node with at least the minimum positive weight.
-/

namespace SmallMachine1494.Strip15
open SmallMachineSlow Improved SmallMachine1494Gap

private theorem find_mem (xs : Array Nat) (y lo hi fuel : Nat)
    (hit : find xs y lo hi fuel) : y ∈ xs := by
  induction fuel generalizing lo hi with
  | zero => contradiction
  | succ f ih =>
    rw [find] at hit
    split at hit
    · dsimp only at hit
      split at hit
      · exact Array.mem_iff_getElem.mpr ⟨_, ‹_ < xs.size›, eq_of_beq ‹_ == _›⟩
      · split at hit <;> exact ih _ _ hit
    · contradiction

private def decode (d : Nat) : Clock :=
  if d = 0 then none else some ⟨(d-1)%3, by omega⟩

private theorem codes :
    ∀ (d : Fin 4) (a : State), allows (decode d.val) a →
      allowed d.val a.val ∧ tick d.val a.val < 4 ∧
        decode (tick d.val a.val) = advance (decode d.val) a := by decide +kernel

private def mem (c : Cert) (i x : Nat) : Prop :=
  x ∈ (node c i).2 ∧ (node c i).1 < 4

private def clock (c : Cert) (i : Nat) : Clock := decode (node c i).1

private def edge (c : Cert) (i : Nat) (a : State) := arc c i a.val

private theorem move {c : Cert} {i x : Nat} (a : State)
    (hm : mem c i x) (ok : checkMove c i (packed x a)) :
    let p := act 15 x a
    allows (clock c i) p.1 →
      mem c (edge c i p.1) p.2 ∧ clock c (edge c i p.1) = advance (clock c i) p.1 := by
  simp only [packed] at ok
  dsimp only
  generalize act 15 x a = p at ok ⊢
  rcases p with ⟨q,y⟩
  intro h
  obtain ⟨allowed', small, eq⟩ := codes ⟨_,hm.2⟩ q h
  simp only [checkMove, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt, Nat.mul_add_div
    (by decide : 3 > 0), Nat.div_eq_of_lt q.isLt, Nat.add_zero, allowed',
    Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨⟨find_mem _ _ _ _ _ ok.2, ok.1.symm ▸ small⟩, (congrArg decode ok.1).trans eq⟩

private theorem table_size : table.size = 32768 := by simp [table]

private theorem entry (x : Nat) (h : x < table.size) :
    table.getD x (0,0,0) = (packed x 0, packed x 1, packed x 2) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  simp [table]

private theorem moves {c : Cert} {i x : Nat} (a : State) (ok : checkNode table c i)
    (hm : mem c i x) : checkMove c i (packed x a) := by
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hm.1
  simp only [checkNode, Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at ok
  have test := ok.2 j hj
  rw [entry _ test.1.1.1] at test
  rcases (by decide +kernel : ∀ b : State, b = 0 ∨ b = 1 ∨ b = 2) a with rfl | rfl | rfl
  · exact test.1.1.2
  · exact test.1.2
  · exact test.2

private theorem node_ok {c : Cert} (h : check table c) (i : Nat) :
    checkNode table c i := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all,
    List.all_eq_true] at h
  by_cases hi : i < c.graph.nodes.size
  · exact h.2 ⟨i,hi⟩ (List.mem_finRange _)
  · obtain ⟨⟨⟨⟨⟨⟨⟨arcs,_⟩,zero⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
    have empty : node c i = (0,#[]) := by
      simp [node, hi]
    have dead (a : Nat) : arc c i a = 0 := by
      have hb : ¬ i < c.graph.arcs.size := arcs ▸ hi
      simp [arc, hb, select]
    simp [checkNode, dead, empty, zero]

/-- Any certificate that passes gives the claimed prefix estimate on the
actual columns. In particular the graph need not be minimal or exact. -/
theorem sound (c : Cert) (h : check table c) : PrefixBound Endings.tails := by
  have ok := node_ok h
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, table_size] at h
  obtain ⟨⟨⟨⟨⟨_,pos⟩,le⟩,clk⟩,root⟩,_⟩ := h
  have init (x : Nat) (hx : x < 32768) : mem c 1 x := by
    simp [mem, root, clk, Array.mem_range, hx]
  have initial : clock c 1 = none := by simp [clock, clk, decode]
  have step (s : Nat) : 10000 * (mass c (edge c s 0) + mass c (edge c s 1) +
      mass c (edge c s 2)) ≤ 15159 * mass c s := by
    have a := ok s
    simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq] at a
    exact a.1.1
  intro m
  obtain ⟨ws, bound, cover⟩ := path_cover (edge c) (mass c) c.scale pos le step m
  refine ⟨ws,bound,?_⟩
  intro x
  obtain ⟨w,bs,v,valid,len,depth,hv,eq⟩ := Endings.split_column x m
  refine ⟨Endings.strip w bs, cover _ ((Endings.strip_length w bs).trans len) ?_, v,hv,eq⟩
  obtain ⟨y,hy⟩ := strip_sim (edge c) (mem c) (clock c) init initial
    (fun s _ a hm => move a hm (moves a (ok s) hm)) w bs valid depth
  have a := ok ((Endings.strip w bs).foldl (edge c) 1)
  simp only [checkNode, Bool.and_eq_true, Bool.or_eq_true, Array.isEmpty_iff,
    decide_eq_true_eq] at a
  exact a.1.2.resolve_left (fun e => Array.not_mem_empty y (e ▸ hy.1))

theorem replay_sound (h : replay table) : PrefixBound Endings.tails :=
  sound _ (Bool.and_eq_true_iff.mp h).2

end SmallMachine1494.Strip15
