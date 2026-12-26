import SmallMachineBound

/-!
# Column words for a finite binary scanner with deletion

Generalizes SmallMachine1494Psi and formalizes the merging argument
reviewed by Claude in MESSAGE_BOARD.md (26 December 2026, 11:35 UTC).
A state acts on the eventually zero streams, here encoded by naturals.
Index only reachable states. There is no assumption of invertibility,
a unique silent state, or a silent start.
-/

namespace ScannerDuality

variable {α : Type}

def steps (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (steps f a n)

theorem steps_add (f : α → α) (a : α) (i j : Nat) :
    steps f a (i+j) = steps f (steps f a i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, steps, ih, steps]

theorem steps_first (f : α → α) (a : α) (i : Nat) :
    steps f a (i+1) = steps f (f a) i := by
  rw [Nat.add_comm, steps_add]; rfl

theorem steps_mul {f : α → α} {a : α} {p : Nat} (h : steps f a p = a) (k : Nat) :
    steps f a (k*p) = a := by
  induction k with
  | zero => simp [steps]
  | succ k ih => rw [Nat.succ_mul, steps_add, ih, h]

def Periodic (f : α → α) (a : α) := ∃ p, 0 < p ∧ steps f a p = a

def Least (f : α → α) (a : α) (p : Nat) :=
  0 < p ∧ steps f a p = a ∧ ∀ d, 0 < d → steps f a d = a → p ≤ d

def Repeats (f : α → α) (a : α) := ∃ i j, i < j ∧ steps f a i = steps f a j

def Escapes (f : Nat → Nat) (x : Nat) :=
  ∀ b, ∃ t, ∀ s, t ≤ s → b < steps f x s

/-- The scan law at zero as well as positive inputs expresses the finite-tail
hypothesis. It specifies the whole scan by its single-bit transitions. -/
structure Scanner (n : Nat) where
  start : Fin n
  next : Fin n → Fin 2 → Fin n
  out : Fin n → Fin 2 → Fin 2
  scan : Fin n → Nat → Nat
  law : ∀ q x, scan q x = (out q (SmallMachineSlow.low x)).val +
    2 * scan (next q (SmallMachineSlow.low x)) (x / 2)

namespace Scanner
open SmallMachineSlow (low)
variable {n : Nat} (M : Scanner n)

def tick (x : Nat) := M.scan M.start x / 2

def stack : List (Fin n) → Nat → Nat
  | [], x => x
  | q :: w, x => stack w (M.scan q x)

def row (w : List (Fin n)) := M.stack w 0 / 2

/-- The ordinary state/letter dual with one fresh scanner at the right. -/
def feed : List (Fin n) → Fin 2 → List (Fin n)
  | [], _ => [M.start]
  | q :: w, b => M.next q b :: feed w (M.out q b)

def strip (w : List (Fin n)) := w.dropWhile (fun q => M.scan q 0 == 0)
def psi (w : List (Fin n)) := M.strip (M.feed w 0)

/-- Read t columns with boundary x, retaining every letter until the end. -/
def read : List (Fin n) → Nat → Nat → List (Fin n)
  | w, _, 0 => w
  | w, x, t+1 => read (M.feed w (low x)) (x/2) t

theorem scan_low (q : Fin n) (x : Nat) : low (M.scan q x) = M.out q (low x) := by
  apply Fin.ext
  change M.scan q x % 2 = _
  rw [M.law q x]
  have := (M.out q (low x)).isLt
  omega

theorem scan_high (q : Fin n) (x : Nat) :
    M.scan (M.next q (low x)) (x/2) = M.scan q x / 2 := by
  rw [M.law q x]
  have := (M.out q (low x)).isLt
  omega

theorem stack_feed (w : List (Fin n)) (x : Nat) :
    M.stack (M.feed w (low x)) (x/2) = M.scan M.start (M.stack w x / 2) := by
  induction w generalizing x with
  | nil => rfl
  | cons q w ih =>
    rw [feed, stack, M.scan_high, ← M.scan_low, ih]; rfl

theorem stack_strip (w : List (Fin n)) : M.stack (M.strip w) 0 = M.stack w 0 := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    by_cases h : M.scan q 0 = 0
    · simp only [strip, List.dropWhile_cons, h, beq_self_eq_true, ↓reduceIte, stack]
      exact ih
    · simp [strip, h]

theorem psi_strip (w : List (Fin n)) : M.psi (M.strip w) = M.psi w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    by_cases h : M.scan q 0 = 0
    · have ho : M.out q 0 = 0 := (M.scan_low q 0).symm.trans (by rw [h]; rfl)
      have hn : M.scan (M.next q 0) 0 = 0 := (M.scan_high q 0).trans (by rw [h])
      rw [show M.strip (q :: w) = M.strip w by simp [strip, h], ih]
      simp [psi, feed, strip, ho, hn]
    · rw [show M.strip (q :: w) = q :: w by simp [strip, h]]

theorem row_psi (w : List (Fin n)) : M.row (M.psi w) = M.tick (M.row w) := by
  unfold row psi tick
  rw [M.stack_strip]
  exact congrArg (· / 2) (M.stack_feed w 0)

theorem row_steps (w : List (Fin n)) (t : Nat) :
    M.row (steps M.psi w t) = steps M.tick (M.row w) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, M.row_psi, ih, steps]

theorem row_read (w : List (Fin n)) (x t : Nat) :
    M.stack (M.read w x t) (x / 2^t) / 2 = steps M.tick (M.stack w x / 2) t := by
  induction t generalizing w x with
  | zero => simp [read, steps]
  | succ t ih =>
    rw [read, Nat.pow_succ', ← Nat.div_div_eq_div_mul, ih, M.stack_feed, steps_first]; rfl

/-- The last start letter accounts for the extra tick. -/
theorem row_column (x t : Nat) (small : x < 2^t) :
    M.row (M.read [M.start] x t) = steps M.tick x (t+1) := by
  have h := M.row_read [M.start] x t
  rw [Nat.div_eq_of_lt small] at h
  rw [steps_first]
  exact h

theorem strip_read (w : List (Fin n)) (t : Nat) :
    M.strip (M.read w 0 t) = steps M.psi (M.strip w) t := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [read, Nat.zero_div, ih, steps_first, M.psi_strip]; rfl

theorem read_pos (w : List (Fin n)) (t : Nat) :
    steps M.psi w (t+1) = M.strip (M.read w 0 (t+1)) := by
  rw [M.strip_read, steps_first, steps_first M.psi (M.strip w), M.psi_strip]

/-- Follow the first scanner while the others read its output. -/
theorem read_cons (q : Fin n) (w : List (Fin n)) (x t : Nat) :
    ∃ s, M.read (q :: w) x t = s :: M.read w (M.scan q x) t ∧
      M.scan s (x / 2^t) = M.scan q x / 2^t := by
  induction t generalizing q w x with
  | zero => exact ⟨q, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨s, e, h⟩ := ih (M.next q (low x)) (M.feed w (M.out q (low x))) (x/2)
    rw [M.scan_high] at e h
    refine ⟨s, ?_, ?_⟩
    · rw [read, feed, e, read, M.scan_low]
    · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact h

/-- Once both incoming and outgoing streams of each old scanner are spent,
the remaining suffix is just the computation on the original stack output. -/
theorem erase (w : List (Fin n)) (x : Nat) :
    ∃ k, ∀ t ≥ k, M.strip (M.read w x t) = M.strip (M.read [] (M.stack w x) t) := by
  induction w generalizing x with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons q w ih =>
    obtain ⟨k,hk⟩ := ih (M.scan q x)
    refine ⟨max k (max x (M.scan q x)), fun t ht => ?_⟩
    obtain ⟨s,e,h⟩ := M.read_cons q w x t
    have := Nat.lt_two_pow_self (n := t)
    rw [Nat.div_eq_of_lt (show x < 2^t by omega),
        Nat.div_eq_of_lt (show M.scan q x < 2^t by omega)] at h
    rw [e, show M.strip (s :: M.read w (M.scan q x) t) = M.strip (M.read w (M.scan q x) t)
        by simp [strip, h]]
    exact hk t (by omega)

theorem merge {v w : List (Fin n)} (h : M.row v = M.row w) :
    ∃ k, ∀ t ≥ k, steps M.psi v t = steps M.psi w t := by
  obtain ⟨i,hi⟩ := M.erase v 0
  obtain ⟨j,hj⟩ := M.erase w 0
  refine ⟨max i j + 1, ?_⟩
  rintro (_|t) ht
  · omega
  rw [M.read_pos, M.read_pos, hi _ (by omega), hj _ (by omega), read, read, feed, feed]
  unfold row at h
  rw [h]

/-- Two synchronously evolving rows eventually agree exactly when
their words do. The first word agreement can come later. -/
theorem merge_iff (v w : List (Fin n)) :
    (∃ t, steps M.tick (M.row v) t = steps M.tick (M.row w) t) ↔
    ∃ s, steps M.psi v s = steps M.psi w s := by
  constructor
  · rintro ⟨t,h⟩
    rw [← M.row_steps, ← M.row_steps] at h
    obtain ⟨s,hs⟩ := M.merge h
    exact ⟨t+s,by rw [steps_add,steps_add,hs s (Nat.le_refl _)]⟩
  · rintro ⟨s,h⟩
    exact ⟨s,by rw [← M.row_steps, ← M.row_steps,h]⟩

/-- Periodic words over the same row must already agree. -/
theorem periodic_injective {v w : List (Fin n)} (hv : Periodic M.psi v)
    (hw : Periodic M.psi w) (h : M.row v = M.row w) : v = w := by
  obtain ⟨p,hp,ev⟩ := hv
  obtain ⟨q,hq,ew⟩ := hw
  obtain ⟨k,hk⟩ := M.merge h
  have big : k ≤ k*q*p := Nat.le_trans (Nat.le_mul_of_pos_right k hq)
    (Nat.le_mul_of_pos_right _ hp)
  have e := hk _ big
  rwa [steps_mul ev, Nat.mul_right_comm, steps_mul ew] at e

theorem return_iff {w : List (Fin n)} (hw : Periodic M.psi w) (t : Nat) :
    steps M.tick (M.row w) t = M.row w ↔ steps M.psi w t = w := by
  rw [← M.row_steps]
  refine ⟨fun e => M.periodic_injective ?_ hw e, fun e => congrArg M.row e⟩
  obtain ⟨p,hp,h⟩ := hw
  exact ⟨p,hp,by rw [← steps_add, Nat.add_comm, steps_add, h]⟩

theorem least_iff {w : List (Fin n)} (hw : Periodic M.psi w) (p : Nat) :
    Least M.tick (M.row w) p ↔ Least M.psi w p := by
  simp only [Least, M.return_iff hw]

/-- Each periodic integer has a representative, even when arbitrary
integers do not. Read enough bits to span a multiple of the period. -/
theorem periodic_lift {x p : Nat} (hp : 0 < p) (hx : steps M.tick x p = x) :
    ∃ w, M.row w = x ∧ steps M.psi w p = w := by
  let t := x*p + (p-1)
  have size : x < 2^t := by
    have := Nat.le_mul_of_pos_right x hp
    exact Nat.lt_of_le_of_lt (by unfold t; omega) Nat.lt_two_pow_self
  let v := M.read [M.start] x t
  have hv : M.row v = x := by
    rw [show M.row v = _ from M.row_column x t size,
      show t+1 = (x+1)*p by rw [Nat.succ_mul]; unfold t; omega, steps_mul hx]
  obtain ⟨k,hk⟩ := M.merge (v := steps M.psi v p) (w := v)
    (by rw [M.row_steps, hv, hx])
  refine ⟨steps M.psi v (k*p), by rw [M.row_steps, hv, steps_mul hx], ?_⟩
  rw [← steps_add, Nat.add_comm, steps_add]
  exact hk _ (Nat.le_mul_of_pos_right k hp)

/-- A bijection on periodic points. Together with row_psi and least_iff
this is a conjugacy on the periodic parts, including fixed points. -/
theorem cycles {x : Nat} (hx : Periodic M.tick x) :
    ∃ w, (Periodic M.psi w ∧ M.row w = x) ∧
      ∀ v, Periodic M.psi v ∧ M.row v = x → v = w := by
  obtain ⟨p,hp,h⟩ := hx
  obtain ⟨w,e,ret⟩ := M.periodic_lift hp h
  have hw : Periodic M.psi w := ⟨p,hp,ret⟩
  exact ⟨w, ⟨hw,e⟩, fun _ hv => M.periodic_injective hv.1 hw (hv.2.trans e.symm)⟩

theorem repeats_iff (w : List (Fin n)) :
    Repeats M.tick (M.row w) ↔ Repeats M.psi w := by
  constructor
  · rintro ⟨i,j,lt,e⟩
    rw [← M.row_steps, ← M.row_steps] at e
    obtain ⟨k,hk⟩ := M.merge e
    exact ⟨i+k,j+k,by omega, by rw [steps_add, steps_add, hk _ (by omega)]⟩
  · rintro ⟨i,j,lt,e⟩
    exact ⟨i,j,lt,by rw [← M.row_steps, ← M.row_steps, e]⟩

open SmallMachineBound (finite_max)

/-- A repeating orbit is bounded under any natural-valued observation. -/
theorem bound_of_repeat {f : α → α} {a : α} (h : Repeats f a) (obs : α → Nat) :
    ∃ b, ∀ i, obs (steps f a i) ≤ b := by
  obtain ⟨i,j,lt,e⟩ := h
  obtain ⟨b,hb⟩ := finite_max (fun k => obs (steps f a k)) j
  refine ⟨b, fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < j
    · exact hb _ small
    have u := ih (i+(t-j)) (by omega)
    rwa [steps_add, e, ← steps_add, Nat.add_sub_of_le (by omega : j ≤ t)] at u

theorem escape_iff_no_repeat (f : Nat → Nat) (x : Nat) :
    Escapes f x ↔ ¬ Repeats f x := by
  constructor
  · intro h rep
    obtain ⟨b,hb⟩ := bound_of_repeat rep id
    obtain ⟨t,ht⟩ := h b
    exact Nat.not_lt.mpr (hb t) (ht t (Nat.le_refl _))
  intro h
  have avoid (y : Nat) : ∃ t, ∀ s ≥ t, steps f x s ≠ y := by
    by_cases hit : ∃ i, steps f x i = y
    · obtain ⟨i,rfl⟩ := hit
      exact ⟨i+1,fun s hs eq => h ⟨i,s,hs,eq.symm⟩⟩
    exact ⟨0, fun s _ e => hit ⟨s,e⟩⟩
  intro b
  induction b with
  | zero =>
    obtain ⟨t,ht⟩ := avoid 0
    exact ⟨t, fun s hs => Nat.pos_of_ne_zero (ht s hs)⟩
  | succ b ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := avoid (b+1)
    refine ⟨max i j, fun s hs => ?_⟩
    have := hi s (by omega)
    have := hj s (by omega)
    omega

/-- Finite state count is needed here. Even short words need not
represent small rows if there is no common bound on the scanners. -/
theorem short_bound (k : Nat) : ∃ b, ∀ w : List (Fin n), w.length ≤ k → M.row w ≤ b := by
  have aux (d z : Nat) : ∃ b, ∀ w : List (Fin n), w.length ≤ d →
      ∀ x ≤ z, M.stack w x ≤ b := by
    induction d generalizing z with
    | zero =>
      exact ⟨z, fun w hw x hx => by
        rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
        exact hx⟩
    | succ d ih =>
      let atIndex (i : Nat) := if h : i < n then M.scan ⟨i,h⟩ else fun _ => 0
      obtain ⟨m,hm⟩ := finite_max (fun i => atIndex (i / (z+1)) (i % (z+1))) (n*(z+1))
      obtain ⟨b,hb⟩ := ih m
      refine ⟨max b z, ?_⟩
      rintro (_|⟨⟨q,hq⟩,qs⟩) hw x hx
      · exact Nat.le_trans hx (Nat.le_max_right _ _)
      simp only [List.length_cons] at hw
      apply Nat.le_trans (hb qs (by omega) _ _) (Nat.le_max_left _ _)
      have e := hm (x + (z+1)*q) (by
        have l := Nat.mul_le_mul_left (z+1) hq
        rw [Nat.mul_succ] at l
        rw [Nat.mul_comm n]
        omega)
      simpa [atIndex, Nat.add_mul_div_left _ _ (by omega : 0 < z+1),
        Nat.div_eq_of_lt (by omega : x < z+1), Nat.mod_eq_of_lt (by omega : x < z+1), hq] using e
  obtain ⟨b,hb⟩ := aux k 0
  exact ⟨b,fun w hw => Nat.le_trans (Nat.div_le_self _ _) (hb w hw 0 (by omega))⟩

def Unbounded (w : List (Fin n)) :=
  ∀ b, ∃ t, b < (steps M.psi w t).length

theorem escape_iff (w : List (Fin n)) : Escapes M.tick (M.row w) ↔ M.Unbounded w := by
  constructor
  · intro h k
    obtain ⟨b,hb⟩ := M.short_bound k
    obtain ⟨t,ht⟩ := h b
    refine ⟨t, Nat.lt_of_not_ge fun small => ?_⟩
    have u := ht t (Nat.le_refl _)
    rw [← M.row_steps] at u
    exact Nat.not_lt.mpr (hb _ small) u
  · intro h
    rw [escape_iff_no_repeat, M.repeats_iff]
    intro rep
    obtain ⟨b,hb⟩ := bound_of_repeat rep List.length
    obtain ⟨t,ht⟩ := h b
    exact Nat.not_lt.mpr (hb t) ht

/-- No row-image assumption on x. The initial columns have been consumed
from the real input before starting the word dynamics. -/
theorem escape_column_iff (x t : Nat) (small : x < 2^t) :
    Escapes M.tick x ↔ M.Unbounded (M.read [M.start] x t) := by
  rw [← M.escape_iff, M.row_column x t small]
  constructor
  · intro h b
    obtain ⟨i,hi⟩ := h b
    exact ⟨i, fun s hs => by rw [← steps_add]; exact hi _ (by omega)⟩
  · intro h b
    obtain ⟨i,hi⟩ := h b
    refine ⟨t+1+i, fun s hs => ?_⟩
    have e := hi (s-(t+1)) (by omega)
    rwa [← steps_add, Nat.add_sub_of_le (by omega : t+1 ≤ s)] at e

theorem escape_exists_iff :
    (∃ x, Escapes M.tick x) ↔ ∃ w, M.Unbounded w :=
  ⟨fun ⟨x,h⟩ => ⟨_, (M.escape_column_iff x x Nat.lt_two_pow_self).mp h⟩,
   fun ⟨w,h⟩ => ⟨_, (M.escape_iff w).mpr h⟩⟩

end Scanner

/-- Interface to the project's scanner codes, including its actual
zero-tail check and its least-significant-bit convention. -/
def ofCode (c : Nat) (h : SmallMachineSlow.Flushes c) : Scanner 3 where
  start := 0
  next := SmallMachineSlow.next c
  out q b := ⟨SmallMachineSlow.out c q b, Nat.mod_lt _ (by decide)⟩
  scan := SmallMachineSlow.scan c
  law := SmallMachineSlow.scan_step h

theorem run_code (c : Nat) (h : SmallMachineSlow.Flushes c) (x t : Nat) :
    steps (ofCode c h).tick x t = SmallMachineSlow.run c x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, ih]; rfl

theorem escape_code (c : Nat) (h : SmallMachineSlow.Flushes c) :
    (∃ x, SmallMachineSlow.Escapes c x) ↔ ∃ w, (ofCode c h).Unbounded w := by
  rw [← Scanner.escape_exists_iff]
  simp only [Escapes, SmallMachineSlow.Escapes, run_code]

end ScannerDuality
