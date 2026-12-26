import SmallMachine1494Productive
import SmallMachine1494RegularNode

/-!
# The depth modulo three and the test for having a child

Any preparation of a node at depth 0 modulo 3 must end in two zero bits
(low bits first). This gives a child. At depths 1 and 2 the same calculation
reduces the test to the scanner phase of a preparation.
-/

namespace SmallMachine1494Phase
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Loop
open SmallMachine1494Top SmallMachine1494RecordTree SmallMachine1494Productive
open SmallMachine1494RegularNode (same_width)
open SmallMachineCopyRaw (hf)

def HasChild (w : Word) : Prop := ∃ v, Node v ∧ up v = 0::w

def Prepares (s : List Bit) (w : Word) : Prop :=
  walk (List.replicate w.length 0) s = w

open SmallMachine1494Replay (pack width_high)
open SmallMachineCopyRaw (orbit width_clock)

private theorem raw_stack (x n : Nat) :
    stack 1494 (List.replicate n 0) x = orbit x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ',stack_append,ih]; rfl

private theorem read_bits (v : Word) (s : List Bit) :
    stack 1494 v (pack s 1) / 2^s.length = stack 1494 (walk v s) 1 := by
  induction s generalizing v with
  | nil => simp [pack]
  | cons b t ih =>
    rw [List.length_cons,Nat.pow_succ',← Nat.div_div_eq_div_mul,pack,walk_cons,← ih]
    have bit : (b.val + 2 * pack t 1) % 2 = b.val := by omega
    have small := feed_bit 1494 v b.val b.isLt
    have step := stack_step hf v (b.val + 2 * pack t 1)
    rw [bit,show (b.val + 2 * pack t 1)/2 = pack t 1 by omega] at step
    rw [step, Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt small,Nat.zero_add]

private theorem pack_one (s : List Bit) :
    0 < pack s 1 ∧ width (pack s 1) = s.length + 1 := by
  induction s with
  | nil => exact ⟨by decide,rfl⟩
  | cons b t ih =>
    rw [pack,List.length_cons]
    refine ⟨by omega,?_⟩
    rw [width_step (by omega),show (b.val+2*pack t 1)/2 = pack t 1 by omega,ih.2]

/-- The raw width clock applies to the whole input below the cut plus
one high bit. It need not apply separately to an arbitrary scanner list. -/
theorem end_one {w : Word} {s : List Bit} (h : Prepares (s ++ [1]) w)
    (pos : 0 < height w) : (height w + w.length) % 3 = 0 := by
  let k := w.length
  let u := walk (List.replicate k 0) s
  have e : (feed 1494 u 1).1 = w := by
    unfold Prepares at h
    rw [walk_append,walk_cons,walk_nil] at h
    exact h
  have hi : width (stack 1494 u 1) = height w + 1 := by
    have step := stack_step hf u 1
    change stack 1494 u 1 = (feed 1494 u 1).2 + 2 * stack 1494 (feed 1494 u 1).1 0 at step
    rw [e] at step
    have small := feed_bit 1494 u 1 (by decide)
    have nz : stack 1494 w 0 ≠ 0 := by
      intro j
      rw [height,j,width_zero] at pos
      omega
    rw [width_step (by omega), show stack 1494 u 1 / 2 = stack 1494 w 0 by omega]
    rfl
  have read := read_bits (List.replicate k 0) s
  rw [raw_stack] at read
  change _ = stack 1494 u 1 at read
  rw [← read,width_high] at hi
  have clock := width_clock (pack_one s).1 k
  rw [← same_width,← same_width,(pack_one s).2] at clock
  change (height w + k) % 3 = 0
  omega

private theorem height_blank (n : Nat) : height (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold height at *
    rw [List.replicate_succ,stack,scan_zero,show flush 1494 0 = 0 by rfl,ih]

theorem end_zero {w : Word} {s : List Bit} (h : Prepares s w)
    (pos : 0 < height w) (neq : (height w + w.length) % 3 ≠ 0) :
    ∃ t, s = t ++ [0] := by
  by_cases hn : s = []
  · rw [Prepares,hn,walk_nil] at h
    have hh := congrArg height h
    rw [height_blank] at hh
    omega
  obtain ⟨t,b,rfl⟩ : ∃ t b, s = t ++ [b] :=
    ⟨_,_,(List.dropLast_concat_getLast hn).symm⟩
  rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) b with rfl|rfl
  · exact ⟨_,rfl⟩
  exact (neq (end_one h pos)).elim

private theorem remove_zero {s : List Bit} {w : Word} (h : Prepares (s++[0]) w) :
    ∃ v, Prepares s v ∧ up v = w := by
  unfold Prepares at h
  rw [walk_append] at h
  exact ⟨walk (List.replicate w.length 0) s, by simp [Prepares,walk_length],h⟩

theorem two_zeros {w : Word} (a : Node w) (m : w.length % 3 = 0)
    {s : List Bit} (h : Prepares s w) : ∃ t, s = t ++ [0,0] := by
  have ht := a.2.1
  obtain ⟨u,rfl⟩ := end_zero h (by omega) (by omega)
  obtain ⟨v,b,e⟩ := remove_zero h
  have hv := height_up v
  have lv := length_up v
  rw [e] at hv lv
  obtain ⟨t,rfl⟩ := end_zero b (by omega) (by omega)
  exact ⟨t,by simp⟩

/-- The preceding scanner may be in exactly the phases obtainable by
treating a preparation of the remaining scanners as its output. -/
theorem prepend_iff (q : State) (w : Word) :
    Reach (q::w) ↔ ∃ s, Prepares s w ∧ control 0 s = q := by
  constructor
  · rintro ⟨s,h⟩
    rw [List.length_cons,List.replicate_succ,separate] at h
    obtain ⟨a,b⟩ := List.cons.inj h
    exact ⟨send 0 s,b,by rw [control_send,a]⟩
  · rintro ⟨s,h,e⟩
    obtain ⟨t,eq⟩ := choose_input 0 s
    refine ⟨t,?_⟩
    rw [List.length_cons,List.replicate_succ,separate,← control_send 0 t,eq,e]
    exact congrArg (List.cons q) h

/-- The next (highest) bit b of the preparation must be writable on
input zero while resetting the preceding scanner to A. -/
def Fits (q : State) (b : Bit) : Prop :=
  (q = 0 ∧ b = 0) ∨ (q = 2 ∧ b = 1)

theorem child_iff {w : Word} (a : Node w) :
    HasChild w ↔ ∃ t b, Prepares (t ++ [b]) w ∧ Fits (control 0 t) b := by
  constructor
  · rintro ⟨v,h,e⟩
    cases v with
    | nil => contradiction
    | cons q u =>
      obtain ⟨t,b,p⟩ := (prepend_iff q u).mp h.1
      change next 1494 q 0 :: (feed 1494 u (out 1494 q 0)).1 = 0::w at e
      obtain ⟨reset,step⟩ := List.cons.inj e
      have len := length_step (v := q::u) (w := w) (by
        change next 1494 q 0 :: (feed 1494 u (out 1494 q 0)).1 = 0::w
        rw [reset,step])
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      refine ⟨t,low (out 1494 q 0),?_,?_⟩
      · unfold Prepares at *
        rw [← len,walk_append,b,walk_cons,walk_nil,
          show (low (out 1494 q 0)).val = out 1494 q 0 from Nat.mod_mod _ _]
        exact step
      · rw [p]
        revert reset
        exact (by unfold Fits; decide +kernel :
          ∀ r : State, next 1494 r 0 = 0 → Fits r (low (out 1494 r 0))) q
  · rintro ⟨t,b,h,fit⟩
    let u := walk (List.replicate w.length 0) t
    have pu : Prepares t u := by simp [Prepares,u,walk_length]
    have pre := (prepend_iff (control 0 t) u).mpr ⟨t,pu,rfl⟩
    have e : up (control 0 t :: u) = 0::w := by
      have step : (feed 1494 u b.val).1 = w := by
        rw [Prepares,walk_append,walk_cons,walk_nil] at h
        exact h
      change next 1494 (control 0 t) 0 ::
        (feed 1494 u (out 1494 (control 0 t) 0)).1 = 0::w
      rcases fit with ⟨eq,rfl⟩|⟨eq,rfl⟩ <;> rw [eq] <;> exact congrArg (List.cons 0) step
    exact ⟨_,child a pre e,e⟩

theorem third {w : Word} (a : Node w) (m : w.length % 3 = 0) : HasChild w := by
  obtain ⟨s,h⟩ := a.1
  obtain ⟨t,rfl⟩ := two_zeros a m h
  apply (child_iff a).mpr
  exact ⟨t++[0],0,by simpa using h,Or.inl ⟨by rw [control_append]; rfl,rfl⟩⟩

/-- At depth 1 mod 3, the phase at the end of some preparation must
be zero. A preparation ending in 1 is also allowed if it resets to A. -/
theorem first_iff {w : Word} (a : Node w) (m : w.length % 3 = 1) :
    HasChild w ↔ Reach (0::w) := by
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨s,p⟩ := h.1
    refine ⟨s++[0], ?_⟩
    rw [walk_append,← e,length_up,p]
    rfl
  · intro r
    obtain ⟨s,b⟩ := r
    have ht : height (0::w) = w.length+1 := by
      rw [height,stack,scan_zero,show flush 1494 0 = 0 by rfl]
      exact a.2.1
    obtain ⟨t,rfl⟩ := end_zero (w := 0::w) b (by omega)
      (by rw [List.length_cons]; omega)
    obtain ⟨v,p,e⟩ := remove_zero (w := 0::w) b
    have vreach : Reach v := ⟨t,p⟩
    exact ⟨v,child a vreach e,e⟩

/-- At depth 2 mod 3 the final bit is forced to zero. The phase
immediately before this bit must already be zero. -/
theorem second_iff {w : Word} (a : Node w) (m : w.length % 3 = 2) :
    HasChild w ↔ ∃ t, Prepares (t++[0]) w ∧ control 0 t = 0 := by
  rw [child_iff a]
  constructor
  · rintro ⟨t,b,h,fit⟩
    rcases fit with ⟨z,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨t,h,z⟩
    have ht := a.2.1
    have := end_one h (by omega)
    omega
  · rintro ⟨t,h,z⟩
    exact ⟨t,0,h,Or.inl ⟨z,rfl⟩⟩

/-! ## Phase information is insufficient to select a surviving class -/

/-- The complete set of phase and last-bit pairs over all preparations. -/
def signature (w : Word) (q : State) (b : Bit) : Prop :=
  ∃ t, Prepares (t ++ [b]) w ∧ control 0 t = q

theorem uniform {w : Word} (a : Node w) (m : w.length % 3 = 0) (q : State) (b : Bit) :
    signature w q b ↔ q = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨u,e⟩ := two_zeros a m h
    have eq := congrArg List.reverse e
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.cons.injEq] at eq
    have p := congrArg List.reverse eq.2
    simp only [List.reverse_reverse,List.reverse_cons] at p
    exact ⟨by rw [p,control_append]; rfl,eq.1⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨s,h⟩ := a.1
    obtain ⟨t,rfl⟩ := two_zeros a m h
    exact ⟨t++[0],by simpa using h,by rw [control_append]; rfl⟩

def trap : Word := [0,0,2,1,1,1,0,0,0,0,2,1,0,2,1]

theorem trap_node : Node trap := by
  refine ⟨⟨[1,1,1,1,1,0,0,1,1,0,1,1,0,0],by decide +kernel⟩,by decide +kernel,?_⟩
  intro i hi
  exact (by decide +kernel : ∀ i : Fin 15, height (trap.take i.val) ≤ i.val) ⟨i,hi⟩

theorem trap_child : HasChild trap := third trap_node rfl

/-- All gap-compatible candidates two levels down are unreachable.
Even allowing arbitrary input bits, none has a three-column history. -/
private theorem exhausted :
    (pre 0 none (0::trap)).all (fun v =>
      (pre 0 none (0::v)).all (blocked 3)) = true := by decide +kernel

theorem no_grandchild {v : Word} (h : Node v) (e : up v = 0::trap) : ¬ HasChild v := by
  rintro ⟨u,a,r⟩
  have p := pre_complete 0 none v (valid h.1)
  have t := pre_complete 0 none u (valid a.1)
  change v ∈ pre 0 none (up v) at p
  change u ∈ pre 0 none (up u) at t
  rw [e] at p
  rw [r] at t
  have bad := List.all_eq_true.mp (List.all_eq_true.mp exhausted v p) u t
  rw [possible _ a.1 3] at bad
  contradiction

/-- Any nonempty class closed under choosing a child has to distinguish
nodes at depth 0 mod 3, even though they have identical signatures. -/
theorem separation {P : Word → Prop} (sound : ∀ w, P w → Node w)
    (h : Continues P) (nonempty : ∃ w, P w) :
    ∃ w, P w ∧ ¬ P trap ∧ w.length % 3 = trap.length % 3 ∧
      ∀ q b, signature w q b ↔ signature trap q b := by
  have no : ¬ P trap := by
    intro a
    obtain ⟨v,b,e⟩ := h _ a
    obtain ⟨u,c,r⟩ := h _ b
    exact no_grandchild (sound _ b) e ⟨u,sound _ c,r⟩
  obtain ⟨x,a⟩ := nonempty
  obtain ⟨y,b,e⟩ := h _ a
  obtain ⟨z,c,r⟩ := h _ b
  have ly := length_step e
  have lz := length_step r
  have some : ∃ w, P w ∧ w.length % 3 = 0 := by
    by_cases hx : x.length % 3 = 0
    · exact ⟨x,a,hx⟩
    by_cases hy : y.length % 3 = 0
    · exact ⟨y,b,hy⟩
    exact ⟨z,c,by omega⟩
  obtain ⟨w,d,m⟩ := some
  exact ⟨w,d,no,m,fun q i =>
    (uniform (sound _ d) m q i).trans (uniform trap_node rfl q i).symm⟩

end SmallMachine1494Phase
