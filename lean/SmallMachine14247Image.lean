import SmallMachine14247

/-!
# The exact image of 14247

This is the run criterion in notes/small-machine-arithmetic.md, with an
explicit preimage. A positive gap begins a run of ones having a zero on
its low side. Its length is one plus the number of immediately following
zero gaps. Thus length 2 modulo 3 in the usual high-first notation is
forbidden precisely when this number of zero gaps is 1 modulo 3.
-/

namespace SmallMachine14247
open SmallMachineSlow

/-- Number of initial zero entries, including when the entire list is zeros. -/
def zeros : List Nat → Nat
  | 0 :: gs => zeros gs + 1
  | _ => 0

/-- The run at the units end has no restriction. Every positive gap
triggers one test, even if the run extends to the most significant bit. -/
def Valid : List Nat → Prop
  | [] => True
  | 0 :: gs => Valid gs
  | (_+1) :: gs => zeros gs % 3 ≠ 1 ∧ Valid gs

/-- Before deleting a bit, the same constraint holds for the initial
zero gaps as for the zero gaps immediately above a positive one. -/
def RawValid (gs : List Nat) : Prop := zeros gs % 3 ≠ 1 ∧ Valid gs

theorem raw_positive (g : Nat) (gs : List Nat) :
    RawValid ((g+1) :: gs) ↔ RawValid gs := by
  simp [RawValid, zeros, Valid]

theorem raw_triple (j : Nat) (gs : List Nat) :
    RawValid (0 :: 0 :: j :: gs) ↔ RawValid gs := by
  cases j with
  | zero =>
    simp only [RawValid, zeros, Valid]
    have h : (zeros gs + 1 + 1 + 1) % 3 = zeros gs % 3 := by omega
    rw [h]
  | succ j => simp [RawValid, zeros, Valid]

theorem valid_rewrite (gs : List Nat) : RawValid (rewriteGaps gs) := by
  induction gs using rewriteGaps.induct with
  | case1 | case2 | case3 => simp [rewriteGaps, RawValid, zeros, Valid]
  | case4 j gs ih => exact (raw_positive j _).mpr ih
  | case5 j gs ih => exact (raw_triple j _).mpr ih
  | case6 g gs ih => exact (raw_triple g _).mpr ih

/-- Parse a raw output into singleton positive gaps and triples 0,0,j.
The end is empty or the two flush ones. Invalid lists may return anything. -/
def rawInput : List Nat → List Nat
  | [] => [0]
  | [0] => []
  | [0,0] => []
  | 0 :: 0 :: j :: gs => (j+2) :: rawInput gs
  | 0 :: (_+1) :: _ => []
  | (g+1) :: gs => 0 :: g :: rawInput gs

theorem rewrite_rawInput {gs : List Nat} (h : RawValid gs) :
    rewriteGaps (rawInput gs) = gs := by
  induction gs using rawInput.induct with
  | case1 | case3 => rfl
  | case2 | case5 => simp [RawValid, zeros] at h
  | case4 j gs ih => rw [rawInput, rewriteGaps, ih ((raw_triple j gs).mp h)]
  | case6 g gs ih => rw [rawInput, rewriteGaps, ih ((raw_positive g gs).mp h)]

theorem raw_image_iff (gs : List Nat) :
    (∃ us, rewriteGaps us = gs) ↔ RawValid gs := by
  constructor
  · rintro ⟨us, rfl⟩
    exact valid_rewrite us
  · exact fun h => ⟨_, rewrite_rawInput h⟩

theorem valid_step (gs : List Nat) : Valid (step gs) := by
  have h := (valid_rewrite gs).2
  unfold step
  generalize rewriteGaps gs = rs at *
  cases rs with
  | nil => exact h
  | cons g rs =>
    cases g with
    | zero => exact h
    | succ g =>
      cases g with
      | zero => exact h.2
      | succ g => exact h

/-- Usually restore the discarded bit as zero. If that would make an
illegal run, the output must begin with two zero gaps. Restoring a one
instead then produces a legal initial run of zero gaps. -/
def inputGaps : List Nat → List Nat
  | [] => [0]
  | g :: gs =>
      if zeros gs % 3 = 1 then rawInput (0 :: g :: gs)
      else 0 :: g :: rawInput gs

theorem step_inputGaps {gs : List Nat} (h : Valid gs) :
    step (inputGaps gs) = gs := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    rw [step, inputGaps]
    split
    · rename_i e
      have hg : g = 0 := by
        cases g with
        | zero => rfl
        | succ g => exact (h.1 e).elim
      subst g
      have hr : RawValid (0 :: 0 :: gs) := by
        refine ⟨?_, h⟩
        rw [zeros, zeros]
        omega
      rw [rewrite_rawInput hr, dropBit]
    · rename_i e
      have hv : Valid gs := by
        cases g with
        | zero => exact h
        | succ g => exact h.2
      rw [rewriteGaps, rewrite_rawInput (gs := gs) ⟨e,hv⟩, dropBit]

def preimage (y : Nat) := value (inputGaps (gaps y))

theorem tick_preimage {y : Nat} (h : Valid (gaps y)) :
    tick 14247 (preimage y) = y := by
  rw [preimage, tick_value, step_inputGaps h, value_gaps]

theorem image_iff (y : Nat) : (∃ x, tick 14247 x = y) ↔ Valid (gaps y) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [gaps_tick]
    exact valid_step _
  · exact fun h => ⟨preimage y, tick_preimage h⟩

end SmallMachine14247
