import SmallMachineGrowth

/-!
# Every recurrent 1494 stack is reachable from a stack of As

A column moves a fixed stack of scanners by feeding one bit through it.
For any nonempty block of columns, the first scanner has eventual period
at most two on repetitions of the block. Induction makes the period of a
cyclic stack divide a power of two.

If the first scanner outputs a zero in a loop, that zero resets it. If its
output consists entirely of ones, its state instead goes round a three-cycle.
Repeating a power-of-two block of ones lets us select any of the three phases
while keeping the other scanners fixed.
-/

namespace SmallMachine1494Loop

open SmallMachineSlow SmallMachineGrowth

def walk (qs : List State) (u : List Bit) : List State :=
  u.foldl (fun rs b => (feed 1494 rs b.val).1) qs

@[simp] theorem walk_nil (qs : List State) : walk qs [] = qs := rfl

@[simp] theorem walk_cons (qs : List State) (b : Bit) (u : List Bit) :
    walk qs (b :: u) = walk (feed 1494 qs b.val).1 u := rfl

theorem walk_append (qs : List State) (u v : List Bit) :
    walk qs (u ++ v) = walk (walk qs u) v :=
  List.foldl_append

private theorem feed_length (qs : List State) (b : Nat) :
    (feed 1494 qs b).1.length = qs.length := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih => simp only [feed, List.length_cons, ih]

theorem walk_length (qs : List State) (u : List Bit) :
    (walk qs u).length = qs.length := by
  induction u generalizing qs with
  | nil => rfl
  | cons b u ih => rw [walk_cons, ih, feed_length]

/-! ## Separating the first scanner -/

private def finish (q : State) (u : List Bit) : State :=
  u.foldl (next 1494) q

private def send : State → List Bit → List Bit
  | _, [] => []
  | q, b :: u => low (out 1494 q b) :: send (next 1494 q b) u

private theorem separate (q : State) (qs : List State) (u : List Bit) :
    walk (q :: qs) u = finish q u :: walk qs (send q u) := by
  induction u generalizing q qs with
  | nil => rfl
  | cons b u ih =>
    have hb : low b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    rw [walk_cons, feed, hb, ih, send, walk_cons]
    simp only [finish, List.foldl_cons, low, out, Nat.mod_mod]

private theorem finish_append (q : State) (u v : List Bit) :
    finish q (u ++ v) = finish (finish q u) v :=
  List.foldl_append

private theorem send_nonempty (q : State) (u : List Bit) (hu : u ≠ []) :
    send q u ≠ [] := by
  cases u with
  | nil => contradiction
  | cons b u => simp [send]

/-! ## Periods of stacks -/

private def copies (u : List Bit) : Nat → List Bit
  | 0 => []
  | n+1 => u ++ copies u n

private theorem copies_add (u : List Bit) (m n : Nat) :
    copies u (m+n) = copies u m ++ copies u n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add, copies, ih, copies, List.append_assoc]

private theorem copies_twice (u : List Bit) (n : Nat) :
    copies u (2*n) = copies (u ++ u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, copies_add, ih, copies]
    simp [copies]

private theorem copies_loop (q : State) (qs : List State) (u : List Bit)
    (h : finish q u = q) (n : Nat) :
    walk (q :: qs) (copies u n) = q :: walk qs (copies (send q u) n) := by
  induction n generalizing qs with
  | zero => rfl
  | succ n ih =>
    rw [copies, walk_append, separate, h, ih, copies, walk_append]

/-- The first input letter already identifies a pair of states, so any
nonempty block induces a map of rank at most two. -/
private theorem rank_two (u : List Bit) (hu : u ≠ []) (q : State) :
    finish (finish (finish (finish q u) u) u) u = finish (finish q u) u := by
  have step : ∀ (b : Bit) (a c d q : State),
      let f := fun r => (if next 1494 r b = 0 then a else
                         if next 1494 r b = 1 then c else d)
      f (f (f (f q))) = f (f q) := by decide +kernel
  cases u with
  | nil => contradiction
  | cons b u =>
    have eq (r : State) :
        finish r (b :: u) = (if next 1494 r b = 0 then finish 0 u else
                              if next 1494 r b = 1 then finish 1 u else finish 2 u) := by
      change finish (next 1494 r b) u = _
      generalize next 1494 r b = s
      have : s = 0 ∨ s = 1 ∨ s = 2 := (by decide : ∀ s : State, s = 0 ∨ s = 1 ∨ s = 2) s
      rcases this with h|h|h <;> simp [h]
    simp only [eq]
    exact step b (finish 0 u) (finish 1 u) (finish 2 u) q

private theorem first_period (q : State) (u : List Bit) (hu : u ≠ []) (n : Nat)
    (hn : 0 < n) (loop : finish q (copies u n) = q) :
    finish q (u ++ u) = q := by
  have twice : finish q (copies u (n+n)) = q := by
    rw [copies_add, finish_append, loop, loop]
  rw [show n+n = (n+n-2)+2 by omega, copies_add, finish_append] at twice
  let r := finish q (copies u (n+n-2))
  have back : finish (finish r u) u = q := by
    simpa [copies, finish_append, r] using twice
  rw [← back, finish_append, rank_two u hu]

private theorem power_period (qs : List State) (u : List Bit) (hu : u ≠ [])
    (n : Nat) (hn : 0 < n) (loop : walk qs (copies u n) = qs) :
    walk qs (copies u (2^qs.length)) = qs := by
  induction qs generalizing u with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, copies, List.append_nil]
    have := walk_length [] u
    exact List.eq_nil_of_length_eq_zero this
  | cons q qs ih =>
    have front := (List.cons.inj ((separate q qs _).symm.trans loop)).1
    have ret := first_period q u hu n hn front
    have twice : walk (q :: qs) (copies u (2*n)) = q :: qs := by
      rw [Nat.two_mul, copies_add, walk_append, loop, loop]
    rw [copies_twice, copies_loop q qs _ ret] at twice
    have ne : u ++ u ≠ [] := by simp [hu]
    have tail := ih _ (send_nonempty q _ ne) (List.cons.inj twice).2
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, copies_twice,
      copies_loop q qs _ ret, tail]


/-! ## Prescribing the first scanner's output -/

private def phase (q : State) (b : Bit) : State :=
  if b = 0 then 0 else ⟨(q.val + 1) % 3, by omega⟩

private def control (q : State) (v : List Bit) : State := v.foldl phase q

private theorem control_send (q : State) (u : List Bit) :
    control q (send q u) = finish q u := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    have step : ∀ (q : State) (b : Bit),
        phase q (low (out 1494 q b)) = next 1494 q b := by decide +kernel
    rw [send]
    change control (phase q (low (out 1494 q b))) _ = _
    rw [step, ih]
    rfl

private theorem choose_input (q : State) (v : List Bit) :
    ∃ u, send q u = v := by
  induction v generalizing q with
  | nil => exact ⟨[], rfl⟩
  | cons b v ih =>
    have pick : ∀ (q : State) (b : Bit), ∃ a : Bit, low (out 1494 q a) = b :=
      by decide +kernel
    obtain ⟨a, ha⟩ := pick q b
    obtain ⟨u, hu⟩ := ih (next 1494 q a)
    exact ⟨a :: u, by rw [send, ha, hu]⟩

private theorem control_append (q : State) (u v : List Bit) :
    control q (u ++ v) = control (control q u) v := List.foldl_append

private theorem reset (q r : State) (v : List Bit) (h : 0 ∈ v) :
    control q v = control r v := by
  induction v generalizing q r with
  | nil => contradiction
  | cons b v ih =>
    change control (phase q b) v = control (phase r b) v
    rcases List.mem_cons.mp h with h|h
    · rw [← h]; rfl
    · exact ih _ _ h

private theorem ones (v : List Bit) (h : 0 ∉ v) : copies [1] v.length = v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    have hb : b = 1 := by
      have e : b ≠ 0 := fun e => h (List.mem_cons.mpr (.inl e.symm))
      exact (by decide : ∀ b : Bit, b ≠ 0 → b = 1) b e
    rw [List.length_cons, copies, ih (fun hv => h (List.mem_cons_of_mem _ hv)), hb]
    rfl

private theorem add_ones (p : State) (n : Nat) :
    (control p (copies [1] n)).val = (p.val + n) % 3 := by
  induction n generalizing p with
  | zero => exact (Nat.mod_eq_of_lt p.isLt).symm
  | succ n ih =>
    rw [copies, control_append, ih]
    change ((p.val + 1) % 3 + n) % 3 = _
    rw [Nat.mod_add_mod, show p.val + 1 + n = p.val + (n+1) by omega]

private theorem pow_three (n : Nat) : 2^n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

private theorem tune (p q : State) (qs : List State) (v : List Bit) (hv : v ≠ [])
    (tail : walk qs v = qs) (back : control q v = q) :
    ∃ w, walk qs w = qs ∧ control p w = q := by
  by_cases h : 0 ∈ v
  · exact ⟨v, tail, (reset p q v h).trans back⟩
  have npos : 0 < v.length := List.length_pos_iff.mpr hv
  have periodic := power_period qs [1] (by decide) v.length npos
    (by rw [ones v h, tail])
  let d := 2^qs.length
  have hd : d % 3 ≠ 0 := pow_three _
  have cases : p = q ∨ (p.val + d) % 3 = q.val ∨ (p.val + (d+d)) % 3 = q.val := by
    have all : ∀ (p q r : State), r.val ≠ 0 →
        p = q ∨ (p.val + r.val) % 3 = q.val ∨ (p.val + (r.val + r.val)) % 3 = q.val :=
      by decide +kernel
    have h := all p q ⟨d%3, by omega⟩ hd
    rw [Nat.add_mod p.val (d+d) 3, Nat.add_mod d d 3,
        Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_mod_mod p.val d 3]
    exact h
  rcases cases with e|e|e
  · exact ⟨[], rfl, e⟩
  · exact ⟨copies [1] d, periodic, Fin.ext ((add_ones p d).trans e)⟩
  · refine ⟨copies [1] (d+d), ?_, Fin.ext ((add_ones p _).trans e)⟩
    rw [copies_add, walk_append, periodic, periodic]

/-- A stack that returns to itself on any nonempty input block can be
reached by feeding some block to an equally long stack of initial states. -/
theorem lift_loop (qs : List State) (u : List Bit) (hu : u ≠ [])
    (loop : walk qs u = qs) :
    ∃ s : List Bit, walk (List.replicate qs.length 0) s = qs := by
  induction qs generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons q qs ih =>
    rw [separate] at loop
    obtain ⟨front, tail⟩ := List.cons.inj loop
    have ne := send_nonempty q u hu
    obtain ⟨s, hs⟩ := ih _ ne tail
    obtain ⟨w, hw, e⟩ := tune (control 0 s) q qs _ ne tail
      ((control_send q u).trans front)
    obtain ⟨a, ha⟩ := choose_input 0 (s ++ w)
    refine ⟨a, ?_⟩
    rw [List.length_cons, List.replicate_succ, separate, ← control_send 0 a, ha,
      walk_append, hs, hw, control_append, e]

end SmallMachine1494Loop
