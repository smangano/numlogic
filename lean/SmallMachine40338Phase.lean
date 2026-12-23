import SmallMachine13814First

/-!
# Table 40338 is the scanner of 13814 started in state C

Renaming the states of 40338 as C, A, B gives the rows of 13814.
The tick G of 40338 therefore satisfies G(2y) = 2G(y) + (y mod 2) and
G(2y+1) = 2F(y), where F is the tick of 13814. Every seed except
0 and 3 enters residues 1 and 2 modulo 4 and stays there. On those
residues the orbit is a two-phase system on the quotient by four.
Phase 0 applies F and phase 1 applies F after toggling the low bit.
-/

namespace SmallMachine40338
open SmallMachineSlow
open SmallMachinePump (run_add)
open SmallMachine13814 (flushes restore)
open SmallMachine13814.Sync (after scan_split zerosC parityC)

theorem flushes40 : Flushes 40338 := by decide +kernel

/-- States 0, 1, 2 of 40338 are states C, A, B of 13814. -/
def ren (s : State) : State := if s = 0 then 2 else if s = 1 then 0 else 1

theorem scan_ren (s : State) (x : Nat) : scan 40338 s x = scan 13814 (ren s) x := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases h : x = 0
    · subst x
      rw [scan_zero, scan_zero]
      exact (show ∀ r : State, flush 40338 r = flush 13814 (ren r) by decide +kernel) s
    · have table : ∀ r : State, ∀ b : Bit, out 40338 r b = out 13814 (ren r) b ∧
          ren (next 40338 r b) = next 13814 (ren r) b := by decide +kernel
      rw [scan_step flushes40, scan_step flushes, ih (x/2) (by omega),
        (table s (low x)).1, (table s (low x)).2]

/-- The tick of 40338 is the raw scan of 13814 from C without its first output. -/
theorem tick_C (x : Nat) : tick 40338 x = scan 13814 2 x / 2 := by
  unfold tick
  rw [scan_ren]
  rfl

private theorem evenC (v : Nat) : scan 13814 2 (2*v) = 2 * scan 13814 2 v := by
  have e := scan_split 1 2 0 v (by decide)
  simpa only [Nat.pow_one, Nat.zero_add, scan_zero, show flush 13814 2 = 0 by decide,
    Nat.zero_mod, show after 1 2 0 = 2 by decide] using e

theorem raw_C (y : Nat) : scan 13814 2 y = 2 * tick 40338 y + y%2 := by
  have := parityC y
  rw [tick_C]
  omega

/-- First identity, for every natural y. -/
theorem tick_even (y : Nat) : tick 40338 (2*y) = 2 * tick 40338 y + y%2 := by
  rw [tick_C (2*y), evenC, raw_C]
  omega

/-- Second identity, for every natural y. The right side is twice the tick of 13814. -/
theorem tick_odd (y : Nat) : tick 40338 (2*y+1) = 2 * tick 13814 y := by
  have e := scan_split 1 2 1 y (by decide)
  have c : scan 13814 2 1 % 2^1 = 1 := by decide +kernel
  rw [show after 1 2 1 = 0 by decide, ← restore, c] at e
  rw [tick_C, show 2*y+1 = 1 + 2^1*y by omega, e]
  omega

/-! ## The two-phase system -/

abbrev Phase := Fin 2
abbrev Pair := Phase × Nat

def P (i : Phase) : Nat := [2,1][i.val]'i.isLt
def V (i : Phase) : Nat := [5,2][i.val]'i.isLt
def W (i : Phase) : Nat := [3,5][i.val]'i.isLt
def q (i : Phase) : Nat := [0,1][i.val]'i.isLt

def G (i : Phase) (u : Nat) : Nat := tick 13814 (u ^^^ q i)

def step (p : Pair) : Pair := (p.1 + 1, G p.1 p.2)

def steps (p : Pair) : Nat → Pair
  | 0 => p
  | n+1 => step (steps p n)

theorem steps_add (p : Pair) (m n : Nat) :
    steps p (m+n) = steps (steps p m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, steps, ih, steps]

def Ending (p : Pair) : Prop := p.2 = 0 ∨ p.2 = 1

def Extension (p : Pair) : Prop := p.2%8 = V p.1 ∨ p.2%8 = W p.1

def Event (p : Pair) : Prop := Ending p ∨ Extension p

def win (p : Pair) : Pair := (p.1, p.2%64)

def scanner (i : Phase) : State := ⟨q i, (by
  have h : ∀ j : Phase, q j < 3 := by decide
  exact h i)⟩

/-- Both relevant states emit a constant first bit. Starting in B
is equivalent after that emission to toggling the low input bit. -/
theorem raw_G (i : Phase) (u : Nat) :
    scan 13814 (scanner i) u = (scanner i).val + 2 * G i u := by
  have check : ∀ j : Phase, q j / 2 = 0 ∧ ∀ b : Bit,
      out 13814 (scanner j) b = (scanner j).val ∧
      next 13814 (scanner j) b = next 13814 0 (low (b.val ^^^ q j)) := by
    decide +kernel
  have lo : low (u ^^^ q i) = low ((low u).val ^^^ q i) := by
    apply Fin.ext
    change (u ^^^ q i) % 2^1 = ((u % 2^1) ^^^ q i) % 2^1
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_mod]
  obtain ⟨emit,go⟩ := (check i).2 (low u)
  rw [scan_step flushes, emit, go, G, tick_step flushes, lo, Nat.xor_div_two,
      (check i).1, Nat.xor_zero]

/-- The value of 40338 with base P and quotient u. -/
def pack (p : Pair) : Nat := P p.1 + 4*p.2

private theorem phases : ∀ i : Phase, i = 0 ∨ i = 1 := by decide

/-- The base keeps the whole quotient and alternates between 2 and 1. -/
theorem tick_P (i : Phase) (u : Nat) :
    tick 40338 (P i + 4*u) = P (i+1) + 4 * G i u := by
  rcases phases i with rfl|rfl
  · change tick 40338 (2 + 4*u) = 1 + 4 * tick 13814 (u ^^^ 0)
    rw [show 2 + 4*u = 2*(2*u+1) by omega, tick_even, tick_odd, Nat.xor_zero]
    omega
  · change tick 40338 (1 + 4*u) = 2 + 4 * G 1 u
    have e := scan_split 1 0 0 u (by decide)
    have c : scan 13814 0 0 % 2^1 = 0 := by decide +kernel
    have r := raw_G 1 u
    change scan 13814 1 u = 1 + 2 * G 1 u at r
    rw [show after 1 0 0 = 1 by decide, c, r, Nat.zero_add] at e
    rw [show 1 + 4*u = 2*(2*u)+1 by omega, tick_odd, restore, show 2*u = 2^1*u by omega, e]
    omega

theorem step_pack (p : Pair) : tick 40338 (pack p) = pack (step p) := tick_P p.1 p.2

theorem run_pack (p : Pair) (t : Nat) : run 40338 (pack p) t = pack (steps p t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, step_pack, steps]

/-- The induced map on residue 1 modulo 4. Two ticks apply F after F with one low toggle. -/
theorem return_one (w : Nat) :
    run 40338 (1 + 4*w) 2 = 1 + 4 * tick 13814 (tick 13814 (w ^^^ 1)) := by
  have h := run_pack (1,w) 2
  change run 40338 (1 + 4*w) 2 = 1 + 4 * tick 13814 (tick 13814 (w ^^^ 1) ^^^ 0) at h
  rwa [Nat.xor_zero] at h

/-- The induced map on residue 2 modulo 4. -/
theorem return_two (w : Nat) :
    run 40338 (2 + 4*w) 2 = 2 + 4 * tick 13814 (tick 13814 w ^^^ 1) := by
  have h := run_pack (0,w) 2
  change run 40338 (2 + 4*w) 2 = 2 + 4 * tick 13814 (tick 13814 (w ^^^ 0) ^^^ 1) at h
  rwa [Nat.xor_zero] at h

private def Matches (a : State) (r s : Nat) (j : Phase) : Prop :=
  r < 8 ∧ after 3 a r = scanner j ∧
    scan 13814 a r % 8 + 8 * (scanner j).val = a.val + 2*s

private theorem through_digit {a : State} {r s : Nat} {j : Phase}
    (h : Matches a r s j) (u : Nat) :
    scan 13814 a (r + 8*u) = a.val + 2 * (s + 8 * G j u) := by
  obtain ⟨hr,ha,hs⟩ := h
  have e := scan_split 3 a r u hr
  change scan 13814 a (r + 8*u) = scan 13814 a r % 8 + 8 * scan 13814 (after 3 a r) u at e
  rw [e,ha,raw_G]
  omega

/-- V leaves the phase of the remainder unchanged. -/
theorem tick_V (i : Phase) (u : Nat) :
    G i (V i + 8*u) = V (i+1) + 8 * G i u := by
  have check : ∀ j : Phase, Matches (scanner j) (V j) (V (j+1)) j := by
    unfold Matches
    decide +kernel
  have h := through_digit (check i) u
  rw [raw_G] at h
  omega

/-- W changes the phase of the remainder. -/
theorem tick_W (i : Phase) (u : Nat) :
    G i (W i + 8*u) = W (i+1) + 8 * G (i+1) u := by
  have check : ∀ j : Phase, Matches (scanner j) (W j) (W (j+1)) (j+1) := by
    unfold Matches
    decide +kernel
  have h := through_digit (check i) u
  rw [raw_G] at h
  omega

/-- Each exact ending returns to its original phase and value after four ticks. -/
theorem ending_returns (p : Pair) (h : Ending p) : steps p 4 = p := by
  have check : ∀ i : Phase, steps (i,0) 4 = (i,0) ∧ steps (i,1) 4 = (i,1) := by
    decide +kernel
  obtain ⟨i,u⟩ := p
  change u = 0 ∨ u = 1 at h
  rcases h with rfl|rfl
  · exact (check i).1
  · exact (check i).2

/-! ## Every orbit reaches zero or the two-phase system -/

private theorem even_entry (n y : Nat) (h : ¬ 2^n ∣ y) :
    ∃ t p, run 40338 (2*y) t = pack p := by
  induction n generalizing y with
  | zero => exact absurd (Nat.one_dvd y) h
  | succ n ih =>
    by_cases odd : y%2 = 1
    · refine ⟨0,(0,y/2),?_⟩
      change 2*y = 2 + 4*(y/2)
      omega
    · obtain ⟨z,rfl⟩ : ∃ z, y = 2*z := ⟨y/2, by omega⟩
      have nd : ¬ 2^n ∣ scan 13814 2 z := by
        rw [zerosC]
        intro d
        exact h (by rw [Nat.pow_succ']; exact Nat.mul_dvd_mul_left 2 d)
      obtain ⟨t,p,e⟩ := ih _ nd
      refine ⟨1+t,p,?_⟩
      have one : tick 40338 (2*(2*z)) = 2 * scan 13814 2 z := by
        rw [tick_even, tick_even, raw_C]
        omega
      rw [run_add]
      change run 40338 (tick 40338 (2*(2*z))) t = _
      rw [one]
      exact e

private theorem positive_even (y : Nat) (h : 0 < y) : ∃ t p, run 40338 (2*y) t = pack p := by
  apply even_entry y y
  intro d
  have := Nat.le_of_dvd h d
  have := @Nat.lt_two_pow_self y
  omega

private theorem zero_preimage (y : Nat) (h : tick 13814 y = 0) : y = 1 := by
  rw [tick_step flushes] at h
  by_cases odd : y%2 = 1
  · have lo : low y = 1 := Fin.ext odd
    rw [lo, show next 13814 0 1 = 2 by decide] at h
    have d := (zerosC (y/2) (y/2)).mp (by rw [h]; exact Nat.dvd_zero _)
    have : y/2 = 0 := by
      apply Classical.byContradiction
      intro nz
      have := Nat.le_of_dvd (by omega) d
      have := @Nat.lt_two_pow_self (y/2)
      omega
    omega
  · have lo : low y = 0 := Fin.ext (by change y%2 = 0; omega)
    have emit : ∀ b : Bit, out 13814 1 b = 1 := by decide
    rw [lo, show next 13814 0 0 = 1 by decide, scan_step flushes, emit] at h
    omega

/-- Zero is fixed and 3 maps to it. Every other seed joins the two-phase system. -/
theorem entry {x : Nat} (h0 : x ≠ 0) (h3 : x ≠ 3) : ∃ t p, run 40338 x t = pack p := by
  have cases : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases cases with h|h|h|h
  · obtain ⟨t,p,e⟩ := positive_even (x/2) (by omega)
    rw [show 2*(x/2) = x by omega] at e
    exact ⟨t,p,e⟩
  · refine ⟨0,(1,x/4),?_⟩
    change x = 1 + 4*(x/4)
    omega
  · refine ⟨0,(0,x/4),?_⟩
    change x = 2 + 4*(x/4)
    omega
  · have e : tick 40338 x = 2 * tick 13814 (x/2) := by
      rw [← tick_odd]
      congr 1
      omega
    have nz : tick 13814 (x/2) ≠ 0 := fun z => by
      have := zero_preimage _ z
      omega
    obtain ⟨t,p,hit⟩ := positive_even _ (Nat.pos_of_ne_zero nz)
    refine ⟨1+t,p,?_⟩
    rw [run_add]
    change run 40338 (tick 40338 x) t = _
    rw [e]
    exact hit

theorem zero_fixed : tick 40338 0 = 0 := by decide +kernel

theorem three_zero : tick 40338 3 = 0 := by decide +kernel

end SmallMachine40338
