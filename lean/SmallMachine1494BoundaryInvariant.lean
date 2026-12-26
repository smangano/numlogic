import ScannerBoundary

/-!
# Backward invariants for periodic cuts of 1494

A column records the scanner state entering a bit and the bit emitted there
at each tick. The next column depends on two consecutive cells, including
the last and first cells across the seam of a periodic word. We represent
the cyclic word by a periodic function, so a return time need not be least.

This is the ring rule of notes/1494-structure.md §1(c). The proof uses the
discarded-bit reconstruction of ScannerBoundary. It separates the general
certificate interface from the problem of finding an invariant for a given
boundary. It does not assume that all cut states are A.
-/

namespace SmallMachine1494BoundaryInvariant
open SmallMachineSlow (State Bit low)
open ScannerDuality (Scanner ofCode steps steps_add Least)

def M : Scanner 3 := ofCode 1494 (by decide +kernel)

theorem separates : M.Separates := by
  unfold Scanner.Separates
  decide +kernel

abbrev Cell := State × Bit
abbrev Column := Nat → Cell

def Repeats (c : Column) (p : Nat) : Prop := ∀ t, c (t+p) = c t
def Cyclic (c : Column) : Prop := ∃ p, 0 < p ∧ Repeats c p
def Legal (c : Column) : Prop := ∀ t, (c t).1 = 0

/-- The incoming integer bit obtained by undoing the emission. -/
def decode (a : Cell) : Bit := if a.1 = 0 then a.2 else 1-a.2

theorem decode_out : ∀ q b, decode (q, M.out q b) = b := by decide +kernel
theorem out_decode (a : Cell) : M.out a.1 (decode a) = a.2 :=
  (by decide +kernel : ∀ q b, M.out q (decode (q,b)) = b) a.1 a.2

/-- At tick t, the next higher emission is the current input of tick t+1. -/
def up (c : Column) : Column := fun t =>
  (M.next (c t).1 (decode (c t)), decode (c (t+1)))

def column (x h : Nat) : Column := fun t =>
  let y := steps M.tick x t
  (M.after M.start y h, low (M.scan M.start y / 2^h))

def high (x h t : Nat) := steps M.tick x t / 2^h

/-- The upper integers perform the right scan, with the recorded emission
discarded before the next phase. -/
def Fits (c : Column) (H : Nat → Nat) : Prop :=
  ∀ t, M.scan (c t).1 (H t) = (c t).2.val + 2 * H (t+1)

theorem fits (x h : Nat) : Fits (column x h) (high x h) := by
  intro t
  let y := steps M.tick x t
  change M.scan (M.after M.start y h) (y / 2^h) =
    (M.scan M.start y / 2^h) % 2 + 2 * (M.scan M.start y / 2 / 2^h)
  rw [← M.scan_drop,Nat.div_div_eq_div_mul,Nat.mul_comm 2 (2^h),← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

theorem after_succ (q : State) (y h : Nat) :
    M.after q y (h+1) = M.next (M.after q y h) (low (y / 2^h)) := by
  induction h generalizing q y with
  | zero => simp [Scanner.after]
  | succ h ih =>
    rw [Scanner.after,ih,Scanner.after,Nat.pow_succ',← Nat.div_div_eq_div_mul]

theorem decode_column (x h t : Nat) :
    decode (column x h t) = low (high x h t) := by
  unfold column high
  simp only [M.scan_drop,M.scan_low,decode_out]

theorem column_succ (x h : Nat) :
    column x (h+1) = up (column x h) := by
  funext t
  rw [up,decode_column,decode_column]
  unfold column high
  simp only [after_succ,steps,Scanner.tick,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem column_steps (x h : Nat) :
    column x h = steps up (column x 0) h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [column_succ,ih,steps]

theorem legal (x : Nat) : Legal (column x 0) := fun _ => rfl

variable {x p d h : Nat} {b c : Column} {L : Column → Prop}

theorem repeats (e : steps M.tick x p = x) (h : Nat) :
    Repeats (column x h) p := by
  intro t
  unfold column
  rw [Nat.add_comm t p,steps_add,e]

/-- The discarded bits have the same return times as the whole orbit. -/
theorem bottom_iff : Repeats (column x 0) d ↔ steps M.tick x d = x := by
  refine ⟨fun e => ?_,fun ret => repeats ret 0⟩
  apply M.driver_injective separates
  intro t
  rw [Scanner.driver,← steps_add,Nat.add_comm d t]
  simpa only [column,Nat.pow_zero,Nat.div_one,Scanner.driver] using
    congrArg Prod.snd (e t)

theorem Repeats.upward (e : Repeats c p) : Repeats (up c) p := by
  intro t
  rw [up,up,e t,show t+p+1 = t+1+p by omega,e]

/-- The language can overapproximate the periodic predecessors of b.
Only words entering at A in every phase have to meet the period test. -/
structure Invariant (b : Column) (L : Column → Prop) (d : Nat) : Prop where
  seed : L b
  back : ∀ c, Cyclic c → L (up c) → L c
  safe : ∀ c, Cyclic c → Legal c → L c → Repeats c d

theorem Invariant.pull (I : Invariant b L d) (cyc : Cyclic c)
    (e : L (steps up c h)) : L c := by
  induction h generalizing c with
  | zero => exact e
  | succ h ih =>
    obtain ⟨p,hp,r⟩ := cyc
    rw [ScannerDuality.steps_first] at e
    exact I.back _ ⟨p,hp,r⟩ (ih ⟨p,hp,r.upward⟩ e)

theorem Invariant.return_time (I : Invariant b L d) (cyc : ScannerDuality.Periodic M.tick x)
    (matchCut : column x h = b) : steps M.tick x d = x := by
  obtain ⟨p,hp,ret⟩ := cyc
  have cy : Cyclic (column x 0) := ⟨p,hp,repeats ret 0⟩
  apply bottom_iff.mp
  apply I.safe _ cy (legal x)
  apply I.pull (h := h) cy
  rw [← column_steps,matchCut]
  exact I.seed

theorem Invariant.period_dvd (I : Invariant b L d) (least : Least M.tick x p)
    (matchCut : column x h = b) : p ∣ d :=
  ScannerDuality.Scanner.period_dvd least
    (I.return_time ⟨p,least.1,least.2.1⟩ matchCut)

/-- Matching can be witnessed at any phase of an integer cycle. -/
theorem Invariant.period_dvd_of_rotation (I : Invariant b L d) (least : Least M.tick x p)
    (a : Nat) (matchCut : column (steps M.tick x a) h = b) : p ∣ d := by
  have ret : steps M.tick (steps M.tick x a) p = steps M.tick x a := by
    rw [← steps_add,Nat.add_comm,steps_add,least.2.1]
  have r := I.return_time ⟨p,least.1,ret⟩ matchCut
  have undo : steps M.tick (steps M.tick x a) (a*p-a) = x := by
    rw [← steps_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_right a least.1),
      ScannerDuality.steps_mul least.2.1]
  apply ScannerDuality.Scanner.period_dvd least
  calc
    _ = steps M.tick (steps M.tick (steps M.tick x a) (a*p-a)) d := by rw [undo]
    _ = x := by rw [← steps_add,Nat.add_comm,steps_add,r,undo]


/-! ## Every legal periodic preimage can be assembled into integers -/

variable {H W : Nat → Nat}

def below (c : Column) (H : Nat → Nat) (t : Nat) : Nat :=
  (decode (c t)).val + 2 * H t

theorem below_div (c : Column) (H : Nat → Nat) (t : Nat) :
    below c H t / 2 = H t := by
  unfold below
  have := (decode (c t)).isLt
  omega

theorem below_low (c : Column) (H : Nat → Nat) (t : Nat) :
    low (below c H t) = decode (c t) := by
  apply Fin.ext
  change below c H t % 2 = _
  unfold below
  have := (decode (c t)).isLt
  omega

theorem Fits.lower (fit : Fits (up c) H) : Fits c (below c H) := by
  intro t
  rw [M.law,below_low,below_div,out_decode]
  change _ + 2 * M.scan (up c t).1 (H t) = _
  rw [fit t]
  rfl

theorem descend (c : Column) (h : Nat) (fit : Fits (steps up c h) H) :
    ∃ W, Fits c W ∧ ∀ t, W t / 2^h = H t := by
  induction h generalizing c with
  | zero => exact ⟨H,fit,by simp⟩
  | succ h ih =>
    rw [ScannerDuality.steps_first] at fit
    obtain ⟨W,ok,div⟩ := ih (up c) fit
    exact ⟨below c W,ok.lower,fun t => by
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,below_div,div]⟩

theorem Fits.orbit (fit : Fits c W) (a : Legal c) (t : Nat) :
    steps M.tick (W 0) t = W t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [steps,ih,Scanner.tick,show M.start = (c t).1 from (a t).symm,fit]
    have := (c t).2.isLt
    omega

theorem Fits.bottom (fit : Fits c W) (a : Legal c) : column (W 0) 0 = c := by
  funext t
  apply Prod.ext
  · exact (a t).symm
  · change low (M.scan M.start (steps M.tick (W 0) t) / 2^0) = _
    rw [Nat.pow_zero,Nat.div_one,fit.orbit a,show M.start = (c t).1 from (a t).symm,fit]
    exact Fin.ext (show ((c t).2.val + 2 * W (t+1)) % 2 = (c t).2.val from by
      have := (c t).2.isLt
      omega)

/-- Even the specified upper integers are recovered. No periodicity of H
is required: a cyclic legal bottom forces integer periodicity by itself. -/
theorem restore (fit : Fits b H) (a : Legal c) (e : steps up c h = b) :
    ∃ x, column x 0 = c ∧ column x h = b ∧ high x h = H := by
  obtain ⟨W,ok,div⟩ := descend (H := H) c h (by rw [e]; exact fit)
  refine ⟨W 0,ok.bottom a,by rw [column_steps,ok.bottom a,e],?_⟩
  funext t
  rw [high,ok.orbit a,div]

/-- A concrete violation of the period bound at the symbolic bottom
yields a genuine cyclic counterexample with the prescribed high rows. -/
theorem counterexample (fit : Fits b H) (cyc : Cyclic c) (a : Legal c)
    (e : steps up c h = b) (bad : ¬ Repeats c d) :
    ∃ x, ScannerDuality.Periodic M.tick x ∧ column x h = b ∧ high x h = H ∧
      steps M.tick x d ≠ x := by
  obtain ⟨x,hx,cut,top⟩ := restore fit a e
  obtain ⟨n,hn,r⟩ := cyc
  exact ⟨x,⟨n,hn,bottom_iff.mp (hx.symm ▸ r)⟩,cut,top,
    fun ret => bad (hx ▸ bottom_iff.mpr ret)⟩

/-- Existence of some predicate satisfying the obligations is equivalent
to the desired mathematical statement. This does not supply a regular
language: the exact predecessor set below can be difficult to recognize. -/
theorem certificate_iff (fit : Fits b H) (d : Nat) :
    (∃ L, Invariant b L d) ↔
    ∀ x h, ScannerDuality.Periodic M.tick x → column x h = b → high x h = H →
      steps M.tick x d = x := by
  constructor
  · rintro ⟨_,I⟩ x h cyc e _
    exact I.return_time cyc e
  · intro ok
    refine ⟨fun c => ∃ h, steps up c h = b,⟨0,rfl⟩,?_,?_⟩
    · rintro c _ ⟨h,e⟩
      exact ⟨h+1,by rw [ScannerDuality.steps_first,e]⟩
    · rintro c cyc a ⟨h,e⟩
      apply Classical.byContradiction
      intro bad
      obtain ⟨x,ret,cut,top,ne⟩ := counterexample fit cyc a e bad
      exact ne (ok x h ret cut top)

end SmallMachine1494BoundaryInvariant
