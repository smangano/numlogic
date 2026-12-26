import SmallMachine1494RecordTree

/-!
# Restrictions on finite automata that certify 1494 record nodes

Read scanner states in forward time order. Every prefix of a word in a
sound q-state language can be completed in fewer than q letters. Since a
scan gains at most two bits, this forces height to track prefix length
within a uniform band. Beyond the first q letters no prefix can have
height zero, so the width clock modulo three runs without interruption.
-/

namespace SmallMachine1494RegularNode
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Top
open SmallMachine1494RecordTree

structure Reader (q : Nat) where
  start : Fin q
  step : Fin q → State → Fin q
  final : Fin q → Prop

variable {q : Nat} {D : Reader q}

def Reader.read (R : Reader q) (u : List State) := u.foldl R.step R.start

def Reader.Accepts (R : Reader q) (w : List State) := R.final (R.read w)

def Reader.Sound (R : Reader q) := ∀ w, R.Accepts w → Node w

open SmallMachine1494Replay (pigeon)

private theorem shorten (D : Reader q) (p : Fin q) (s : List State) :
    ∃ u : List State, u.length < q ∧ u.foldl D.step p = s.foldl D.step p := by
  induction s using WellFounded.induction (measure (List.length (α := State))).wf with
  | h s ih =>
    by_cases h : s.length < q
    · exact ⟨s,h,rfl⟩
    obtain ⟨i,j,lt,le,eq⟩ := pigeon q
      (fun i => ((s.take i).foldl D.step p).val) (fun _ _ => Fin.isLt _)
    have same : (s.take i).foldl D.step p = (s.take j).foldl D.step p := Fin.ext eq
    have small : (s.take i ++ s.drop j).length < s.length := by
      rw [List.length_append,List.length_take,List.length_drop]
      omega
    obtain ⟨u,a,b⟩ := ih (s.take i ++ s.drop j) small
    rw [List.foldl_append, same, ← List.foldl_append, List.take_append_drop] at b
    exact ⟨u,a,b⟩

theorem short_completion {u v : List State} (acc : D.Accepts (u ++ v)) :
    ∃ z : List State, z.length < q ∧ D.Accepts (u ++ z) := by
  obtain ⟨z,a,b⟩ := shorten D (D.read u) v
  refine ⟨z,a,?_⟩
  unfold Reader.Accepts Reader.read at *
  rwa [List.foldl_append, b, ← List.foldl_append]

theorem same_width (x : Nat) : width x = SmallMachineRegular.width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; rw [SmallMachineRegular.width, if_pos rfl, width_zero]
    rw [width_step h, SmallMachineRegular.width, if_neg h, ih (x/2) (by omega)]

private theorem gain (a : State) (x : Nat) : width (scan 1494 a x) ≤ width x + 2 := by
  by_cases h : x = 0
  · subst x
    exact (by decide +kernel : ∀ b : State, width (scan 1494 b 0) ≤ width 0 + 2) a
  rw [same_width, same_width]
  have := SmallMachineCopyRaw.scan_width a x (by omega)
  omega

private theorem gains (w : List State) (x : Nat) :
    width (stack 1494 w x) ≤ width x + 2*w.length := by
  induction w generalizing x with
  | nil => simp [stack]
  | cons a w ih =>
    rw [stack,List.length_cons]
    have := ih (scan 1494 a x)
    have := gain a x
    omega

/-- The lower bound holds also at the complete word. -/
theorem deficit (h : D.Sound) {u v : List State} (a : D.Accepts (u ++ v)) :
    u.length + 2 ≤ height u + q := by
  obtain ⟨z,lt,acc⟩ := short_completion a
  have eq := (h _ acc).2.1
  rw [height,stack_append,List.length_append] at eq
  have := gains z (stack 1494 u 0)
  unfold height
  omega

theorem band (h : D.Sound) {u v : List State} (a : D.Accepts (u ++ v)) (nv : v ≠ []) :
    u.length + 2 ≤ height u + q ∧ height u ≤ u.length := by
  have pos := List.length_pos_iff.mpr nv
  have le := (h _ a).2.2 u.length (by rw [List.length_append]; omega)
  rw [List.take_left] at le
  exact ⟨deficit h a,le⟩

/-- In particular a long initial run of As alone costs states. -/
theorem initial_zeros (h : D.Sound) {n : Nat} {v : List State}
    (a : D.Accepts (List.replicate n 0 ++ v)) : n+2 ≤ q := by
  have zero (k : Nat) : stack 1494 (List.replicate k 0) 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,stack,scan_zero,show flush 1494 0 = 0 by rfl,ih]
  simpa only [height,zero,width_zero,List.length_replicate,Nat.zero_add] using deficit h a

/-- Once the prefix is long enough, no later scan can start from zero.
Consequently every accepting continuation respects the width clock. -/
theorem clock (h : D.Sound) {u v : List State} (a : D.Accepts (u ++ v))
    (long : q ≤ u.length+1) :
    (height (u ++ v) + v.length) % 3 = height u % 3 := by
  induction v generalizing u with
  | nil => simp
  | cons b v ih =>
    have positive : 0 < stack 1494 u 0 := by
      have le := deficit h a
      unfold height at le
      rw [same_width] at le
      exact SmallMachineRegular.width_pos.mp (by omega)
    have step : (height (u ++ [b]) + 1) % 3 = height u % 3 := by
      rw [height, height, stack_append, stack, stack, same_width, same_width]
      have := SmallMachineCopyRaw.scan_width b _ positive
      omega
    have e := ih (u := u ++ [b]) (by simpa using a)
      (by simp only [List.length_append,List.length_singleton]; omega)
    rw [List.append_assoc, List.singleton_append] at e
    rw [List.length_cons]
    omega

/-- Two accepted words that share a sufficiently long prefix
have lengths congruent modulo three. -/
theorem same_prefix (h : D.Sound) {u v w : List State}
    (a : D.Accepts (u ++ v)) (b : D.Accepts (u ++ w)) (long : q ≤ u.length+1) :
    v.length % 3 = w.length % 3 := by
  have c := clock h a long
  have d := clock h b long
  rw [(h _ a).2.1,List.length_append] at c
  rw [(h _ b).2.1,List.length_append] at d
  omega

/-- Any state loop that occurs on an accepting path has length divisible
by three. Move its insertion point past the initial transient by repetition. -/
theorem loop_length (h : D.Sound) {u v z : List State}
    (accept : D.Accepts (u ++ z)) (loop : D.read (u ++ v) = D.read u) :
    v.length % 3 = 0 := by
  by_cases zero : v.length = 0
  · rw [zero]
  have pump (t : Nat) : ∃ w : List State, t ≤ w.length ∧ D.read w = D.read u := by
    induction t with
    | zero => exact ⟨u,by omega,rfl⟩
    | succ t ih =>
      obtain ⟨w,size,e⟩ := ih
      refine ⟨w ++ v, by rw [List.length_append]; omega, ?_⟩
      unfold Reader.read at *
      rw [List.foldl_append,e,← List.foldl_append,loop]
  obtain ⟨w,size,e⟩ := pump q
  have a : D.Accepts (w ++ z) := by
    unfold Reader.Accepts Reader.read at *
    rwa [List.foldl_append,e,← List.foldl_append]
  have b : D.Accepts (w ++ (v ++ z)) := by
    unfold Reader.Accepts Reader.read at *
    rw [List.foldl_append] at loop
    rwa [List.foldl_append, List.foldl_append, e, loop, ← List.foldl_append]
  have := same_prefix h a b (by omega)
  rw [List.length_append] at this
  omega

end SmallMachine1494RegularNode
