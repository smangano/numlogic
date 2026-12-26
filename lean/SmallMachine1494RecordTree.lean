import SmallMachine1494Replay
import SmallMachine1494Gap

/-!
# A finite branching test for strict records and a dead end at depth ten

Read one more zero column to normalize the final excess to one.
Discarding the first tick of a normalized witness and advancing one
column gives its parent. The resulting tree has dead ends even among
tuples prepared by real input bits.
-/

namespace SmallMachine1494RecordTree
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Loop
open SmallMachine1494Top SmallMachine1494Replay SmallMachine1494FixedClock
open SmallMachineCopyRaw (hf)
open SmallMachine1494RawRecord (RawRecord)
open SmallMachine1494Gap (Clock Valid allows advance)

def Reach (w : List State) : Prop :=
  ∃ s, walk (List.replicate w.length 0) s = w

def height (w : List State) := width (stack 1494 w 0)

def Node (w : List State) : Prop :=
  Reach w ∧ height w = w.length + 1 ∧
    ∀ i < w.length, height (w.take i) ≤ i

def up (w : List State) := (feed 1494 w 0).1

theorem length_up (w : List State) : (up w).length = w.length :=
  walk_length w [0]

theorem prefix_up (w : List State) (i : Nat) :
    (up w).take i = up (w.take i) := by
  suffices ∀ b, (feed 1494 w b).1.take i = (feed 1494 (w.take i) b).1 from this 0
  induction w generalizing i with
  | nil => simp [feed]
  | cons a w ih =>
    cases i with
    | zero => simp [feed]
    | succ i => simp only [feed, List.take_succ_cons, ih, implies_true]

theorem height_up (w : List State) : height (up w) = height w - 1 := by
  have eq : stack 1494 w 0 / 2 = stack 1494 (up w) 0 := by
    have step := stack_step hf w 0
    change stack 1494 w 0 = (feed 1494 w 0).2 + 2 * stack 1494 (up w) 0 at step
    have := feed_bit 1494 w 0 (by decide)
    omega
  unfold height
  rw [← eq]
  by_cases h : stack 1494 w 0 = 0
  · rw [h]; decide
  rw [width_step h]
  omega

private theorem reach_up {w : List State} (h : Reach w) : Reach (up w) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s++[0], by rw [length_up,walk_append,e]; rfl⟩

theorem normalize {w : List State} (h : Reach w) (pos : 0 < w.length) (a : Good w w.length) :
    ∃ u, u.length = w.length ∧ Node u := by
  have high : w.length < height w := by
    have := a 0 pos
    unfold height
    omega
  by_cases e : height w = w.length+1
  · refine ⟨w,rfl,h,e,?_⟩
    intro i hi
    have := a i hi
    unfold height at *
    omega
  have g : Good (up w) (up w).length := by
    unfold Good
    rw [length_up]
    intro i hi
    change height _ + _ < height _ + _
    rw [prefix_up,height_up,height_up]
    have := a i hi
    unfold height at *
    omega
  obtain ⟨u,eq,node⟩ := normalize (reach_up h) (by rwa [length_up]) g
  exact ⟨u,eq.trans (length_up w),node⟩
termination_by height w
decreasing_by rw [height_up]; omega

theorem level_iff (b : Nat) :
    (∃ r, 0 < r ∧ RawRecord r b) ↔ ∃ w : List State, w.length = b+1 ∧ Node w := by
  rw [finite_test]
  constructor
  · rintro ⟨s,_,g⟩
    let w := walk (List.replicate (b+1) 0) s
    have len : w.length = b+1 := by simp [w,walk_length]
    obtain ⟨u,e,node⟩ := normalize (w := w) ⟨s,by rw [len]⟩ (by omega) (by rw [len]; exact g)
    exact ⟨u,e.trans len,node⟩
  · rintro ⟨w,l,⟨s,e⟩,h,a⟩
    obtain ⟨u,hu,eq⟩ := shorten (List.replicate w.length 0) s
    rw [List.length_replicate] at hu
    rw [← l]
    refine ⟨u,hu,?_⟩
    rw [eq,e]
    intro i hi
    have := a i hi
    unfold height at *
    omega

/-- Excluding every fixed horizon is equivalent to reaching every
positive depth of the tree. -/
theorem tree_iff :
    (∀ b, ¬ Works (fun _ => b)) ↔ ∀ b, ∃ w, w.length = b+1 ∧ Node w := by
  rw [fixed_iff_raw]
  exact forall_congr' level_iff

theorem empty_level {b : Nat} (empty : ∀ w : List State, w.length = b+1 → ¬ Node w) :
    Works (fun _ => 2^(3^(b+1) + 3*(b+1))) ∧ SmallMachineBound.Cycles 1494 := by
  have h := fixed_of_missing (b := b) (by
    intro r pos raw
    obtain ⟨w,len,node⟩ := (level_iff b).mp ⟨r,pos,raw⟩
    exact empty w len node)
  exact ⟨h,cycles_of_works h⟩

private theorem tail_walk (q : State) (qs : List State) (s : List Bit) :
    ∃ t, walk qs t = (walk (q::qs) s).tail := by
  induction s generalizing q qs with
  | nil => exact ⟨[],rfl⟩
  | cons b s ih =>
    have lo : low b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    obtain ⟨t,e⟩ := ih (next 1494 q b) (feed 1494 qs (out 1494 q b)).1
    refine ⟨low (out 1494 q b)::t, ?_⟩
    rw [walk_cons,walk_cons,feed,lo]
    have bit : (low (out 1494 q b)).val = out 1494 q b := Nat.mod_mod _ _
    rw [bit]
    exact e

private theorem tail_reach {w : List State} (h : Reach (0::w)) : Reach w := by
  obtain ⟨s,e⟩ := h
  rw [List.length_cons,List.replicate_succ] at e
  obtain ⟨t,f⟩ := tail_walk 0 (List.replicate w.length 0) s
  exact ⟨t,by rw [f,e]; rfl⟩

theorem parent {v : List State} (h : Node v) (two : 1 < v.length) :
    ∃ w, up v = 0::w ∧ Node w := by
  have start : ∃ w, up v = 0::w := by
    have one := h.2.2 1 two
    cases v with
    | nil => simp at two
    | cons q v =>
      have e : next 1494 q 0 = 0 :=
        (by decide +kernel : ∀ r : State, height [r] ≤ 1 → next 1494 r 0 = 0) q one
      exact ⟨(feed 1494 v (out 1494 q 0)).1, by simp [up,feed,show low 0 = 0 by rfl,e]⟩
  obtain ⟨w,e⟩ := start
  have len := length_up v
  rw [e,List.length_cons] at len
  have z (u : List State) : height (0::u) = height u := by
    simp only [height,stack,scan_zero,show flush 1494 0 = 0 by rfl]
  refine ⟨w,e,tail_reach (e ▸ reach_up h.1 : Reach (0::w)), ?_, ?_⟩
  · have eq := height_up v
    rw [e,z,h.2.1] at eq
    omega
  · intro i hi
    have eq := height_up (v.take (i+1))
    rw [← prefix_up,e,List.take_succ_cons,z] at eq
    have := h.2.2 (i+1) (by omega)
    omega

/-! ## An obstruction to extending an arbitrary node -/

def stuck : List State := [0,2,0,2,0,2,1,0,2,1]

theorem stuck_node : Node stuck := by
  refine ⟨⟨[1,1,1,0,1,1,1,0,1,1],by decide +kernel⟩, by decide +kernel, ?_⟩
  intro i hi
  exact (by decide +kernel : ∀ i : Fin 10, height (stuck.take i.val) ≤ i.val) ⟨i,hi⟩

/-- For a fixed bit and desired outgoing state, list possible
incoming states together with the new bit. -/
private def incoming (b : Bit) (a : State) : List (State × Nat) :=
  if b = 0 then
    if a = 0 then [(0,0),(2,1)] else if a = 2 then [(1,1)] else []
  else
    if a = 0 then [(1,0),(2,0)] else if a = 1 then [(0,1)] else []

private theorem lookup : ∀ (b : Bit) (r : State),
    (r, out 1494 r b) ∈ incoming b (next 1494 r b) := by decide +kernel

/-- Inverse cell transition, filtered by the three-phase gap clock. -/
def pre (b : Nat) (i : Clock) : List State → List (List State)
  | [] => [[]]
  | a::u => (incoming (low b) a).flatMap fun e =>
    if allows i e.1 then
      (pre e.2 (advance i e.1) u).map (e.1 :: ·)
    else []

theorem pre_complete (b : Nat) (i : Clock) (w : List State) (ok : SmallMachine1494Gap.Valid i w) :
    w ∈ pre b i (feed 1494 w b).1 := by
  induction w generalizing b i with
  | nil => simp [feed,pre]
  | cons r w ih =>
    rw [SmallMachine1494Gap.Valid] at ok
    rw [feed,pre]
    apply List.mem_flatMap.mpr
    refine ⟨_,lookup (low b) r,?_⟩
    simp only [ok.1,if_true]
    exact List.mem_map_of_mem (ih _ _ ok.2)

theorem valid {w : List State} (h : Reach w) : Valid none w := by
  have start (n : Nat) : Valid none (List.replicate n 0) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ]
      exact ⟨by decide,ih⟩
  have step (s : List Bit) (v : List State) (a : Valid none v) :
      Valid none (walk v s) := by
    induction s generalizing v with
    | nil => exact a
    | cons b s ih => exact ih _ (a.feed b.val)
  obtain ⟨s,e⟩ := h
  exact e ▸ step s _ (start w.length)

def blocked : Nat → List State → Bool
  | 0, _ => false
  | d+1, w =>
    !decide (Valid none w) || w != List.replicate w.length 0 &&
      (pre 0 none w ++ pre 1 none w).all (blocked d)

theorem possible (w : List State) (h : Reach w) (d : Nat) :
    blocked d w = false := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [blocked,decide_eq_true (valid h),Bool.not_true,Bool.false_or]
    obtain ⟨s,e⟩ := h
    by_cases h : s = []
    · rw [h,walk_nil] at e
      simp [e]
    · obtain ⟨s,b,rfl⟩ : ∃ u b, s = u ++ [b] :=
        ⟨_,_,(List.dropLast_concat_getLast h).symm⟩
      rw [walk_append,walk_cons,walk_nil] at e
      let u := walk (List.replicate w.length 0) s
      have reach : Reach u := ⟨s,by rw [show u.length = w.length by simp [u,walk_length]]⟩
      have mem : u ∈ pre 0 none w ++ pre 1 none w := by
        have step : u ∈ pre b.val none w := by
          have hh := pre_complete b.val none u (valid reach)
          rwa [show (feed 1494 u b.val).1 = w from e] at hh
        rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb|hb
        · rw [hb] at step; exact List.mem_append_left _ step
        · rw [hb] at step; exact List.mem_append_right _ step
      have no : (pre 0 none w ++ pre 1 none w).all (blocked d) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have bad := List.all_eq_true.mp yes u mem
        rw [ih _ reach] at bad
        contradiction
      rw [no,Bool.and_false]

private theorem obstruction : blocked 4 (0::stuck) = true := by decide +kernel

/-- No reachable stack, even without the other record conditions, can
produce this normalized parent via the required additional zero column. -/
theorem stuck_leaf {v : List State} (h : Reach v) : up v ≠ 0::stuck := by
  intro e
  have bad := possible _ (reach_up h) 4
  rw [e,obstruction] at bad
  contradiction

end SmallMachine1494RecordTree
