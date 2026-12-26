import SmallMachine1494BoundaryInvariant

/-!
# Soundness of signed rank certificates for a finite cut

A vertex is specified by a height, phase and low block. A free rank
rules out vertices using arbitrary entering states. At a fixed height
a second rank uses only A-edges. On a cycle all ranks must be zero.

This is the generic implication used for the cut-27 control in
experiments/SmallMachine1494CutInvariant.py. The actual ranks are
checked in Python. They are not included in this file.
-/

namespace SmallMachine1494BoundaryRanks
open SmallMachineSlow (low)
open SmallMachine1494BoundaryInvariant
open ScannerDuality (steps Least)

/-- Signed ranks allow pruning both sources and sinks. -/
def Rise (i j : Int) : Prop := i < j ∨ (i = 0 ∧ j = 0)

theorem zero_on_cycle {r : Nat → Int} {n : Nat} (pos : 0 < n)
    (cycle : ∀ t, r (t+n) = r t) (edge : ∀ t, Rise (r t) (r (t+1))) (t : Nat) :
    r t = 0 := by
  have mono (k : Nat) : r (t+1) ≤ r (t+1+k) := by
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih =>
      have e := edge (t+1+k)
      unfold Rise at e
      rw [← Nat.add_assoc]
      omega
  have h := mono (n-1)
  rw [show t+1+(n-1) = t+n by omega,cycle] at h
  have e := edge t
  unfold Rise at e
  omega

/-- One edge built from the lowest cell and an edge one level higher.
q labels the lower end, a the fixed cut. The new destination bit is
the previous edge's low emission, just as in the indexed graph. -/
def Edge : Nat → Cell → Nat → Nat → Cell → Prop
  | 0, a, v, w, q => v = 0 ∧ w = 0 ∧ q = a
  | h+1, a, v, w, q => low v = decode q ∧
      Edge h a (v/2) (w/2) (M.next q.1 (low v), low w)

/-- Read the h bits of the current block from the successive columns. -/
def block : Nat → Column → Nat → Nat
  | 0, _, _ => 0
  | h+1, c, t => below c (block h (up c)) t

variable {p n h : Nat} {b c : Column}

theorem block_lt (h : Nat) (c : Column) (t : Nat) : block h c t < 2^h := by
  induction h generalizing c with
  | zero => exact Nat.zero_lt_one
  | succ h ih =>
    have := ih (up c)
    have := (decode (c t)).isLt
    rw [block,below,Nat.pow_succ]
    omega

theorem block_period (e : Repeats c n) (h t : Nat) : block h c (t+n) = block h c t := by
  induction h generalizing c with
  | zero => rfl
  | succ h ih => rw [block,block,below,below,e,ih e.upward]

theorem block_edge (h : Nat) (c : Column) (t : Nat) :
    Edge h (steps up c h t) (block h c t) (block h c (t+1)) (c t) := by
  induction h generalizing c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ h ih =>
    rw [Edge,block,block,below_low,below_low,below_div,below_div,ScannerDuality.steps_first]
    exact ⟨rfl,ih (up c)⟩

abbrev Rank := Nat → Nat → Nat → Int

/-- The certificate checks only phases below p and heights through n.
At unlisted vertices take a nonzero free rank. The last condition is a
particularly simple return check suitable for D: each phase has at most
one remaining block at a given height. -/
structure Certificate (b : Column) (p n : Nat) where
  free : Rank
  bottom : Rank
  pos : 0 < p
  clock : ∀ t, b (t%p) = b t
  nontrivial : ¬ Legal b
  root : ∀ t, t < p → free 0 t 0 = 0
  dead : ∀ t, t < p → ∀ v, v < 2^n → free n t v ≠ 0
  lift : ∀ k, k < n → ∀ t, t < p → ∀ v w q,
    v < 2^(k+1) → w < 2^(k+1) → Edge (k+1) (b t) v w q →
    free k t (v/2) = 0 → free k ((t+1)%p) (w/2) = 0 →
    Rise (free (k+1) t v) (free (k+1) ((t+1)%p) w)
  exactA : ∀ k, k < n → ∀ t, t < p → ∀ v w q,
    v < 2^(k+1) → w < 2^(k+1) → Edge (k+1) (b t) v w q → q.1 = 0 →
    free (k+1) t v = 0 → free (k+1) ((t+1)%p) w = 0 →
    Rise (bottom (k+1) t v) (bottom (k+1) ((t+1)%p) w)
  single : ∀ k, k < n → ∀ t, t < p → ∀ v w,
    v < 2^(k+1) → w < 2^(k+1) →
    free (k+1) t v = 0 → free (k+1) t w = 0 →
    bottom (k+1) t v = 0 → bottom (k+1) t w = 0 → v = w

variable (C : Certificate b p n)

private theorem repeated_rank (hp : 0 < p) (cyc : Cyclic c) (r : Rank) (h : Nat)
    (e : ∀ t, Rise (r h (t%p) (block h c t)) (r h ((t+1)%p) (block h c (t+1)))) :
    ∀ t, r h (t%p) (block h c t) = 0 := by
  obtain ⟨l,hl,rep⟩ := cyc
  have many (i : Nat) : Repeats c (l*i) := by
    induction i with
    | zero => intro t; rw [Nat.mul_zero,Nat.add_zero]
    | succ i ih => intro t; rw [Nat.mul_succ,← Nat.add_assoc,rep,ih]
  apply zero_on_cycle (r := fun t => r h (t%p) (block h c t)) (Nat.mul_pos hl hp) _ e
  intro t
  dsimp only
  rw [Nat.add_mul_mod_self_right,block_period (many p)]

theorem Certificate.survive (cyc : Cyclic c) (matchCut : steps up c h = b) :
    h < n ∧ ∀ t, C.free h (t%p) (block h c t) = 0 := by
  induction h generalizing c with
  | zero =>
    have live (t : Nat) := C.root (t%p) (Nat.mod_lt t C.pos)
    refine ⟨?_,live⟩
    have d := C.dead 0 C.pos 0 (Nat.two_pow_pos n)
    by_cases e : n = 0
    · subst n
      exact (d (C.root 0 C.pos)).elim
    omega
  | succ h ih =>
    obtain ⟨l,hl,rep⟩ := cyc
    obtain ⟨lt,prev⟩ := ih (c := up c) ⟨l,hl,rep.upward⟩
      (by rwa [← ScannerDuality.steps_first])
    have live : ∀ t, C.free (h+1) (t%p) (block (h+1) c t) = 0 := by
      apply repeated_rank C.pos ⟨l,hl,rep⟩
      intro t
      have e := block_edge (h+1) c t
      rw [matchCut,← C.clock t] at e
      have ok := C.lift h lt (t%p) (Nat.mod_lt t C.pos) _ _ _
        (block_lt _ _ _) (block_lt _ _ _) e
      rw [Nat.mod_add_mod] at ok
      exact ok (by rw [block,below_div]; exact prev t)
        (by rw [block,below_div]; exact prev (t+1))
    refine ⟨?_,live⟩
    by_cases e : h+1 = n
    · have d := C.dead (0%p) (Nat.mod_lt _ C.pos)
      subst n
      exact (d _ (block_lt _ _ _) (live 0)).elim
    omega

/-- The bottom rank is used only after the free check has succeeded.
A longer walk may have a different bottom state at every earlier level. -/
theorem Certificate.bottom_zero (cyc : Cyclic c) (a : Legal c)
    (matchCut : steps up c (h+1) = b) :
    ∀ t, C.bottom (h+1) (t%p) (block (h+1) c t) = 0 := by
  obtain ⟨lt,live⟩ := C.survive cyc matchCut
  apply repeated_rank C.pos cyc
  intro t
  have e := block_edge (h+1) c t
  rw [matchCut,← C.clock t] at e
  have ok := C.exactA h (by omega) (t%p) (Nat.mod_lt t C.pos) _ _ _
    (block_lt _ _ _) (block_lt _ _ _) e (a t)
  rw [Nat.mod_add_mod] at ok
  exact ok (live t) (live (t+1))

include C in
theorem Certificate.safe (cyc : Cyclic c) (a : Legal c)
    (matchCut : steps up c h = b) : Repeats c p := by
  cases h with
  | zero =>
    have eq : c = b := matchCut
    exact (C.nontrivial (eq ▸ a)).elim
  | succ h =>
    obtain ⟨lt,live⟩ := C.survive cyc matchCut
    have good := C.bottom_zero cyc a matchCut
    intro t
    have left := live (t+p)
    have ok := good (t+p)
    rw [Nat.add_mod_right] at left ok
    have same := C.single h (by omega) (t%p) (Nat.mod_lt _ C.pos) _ _
      (block_lt _ _ _) (block_lt _ _ _) left (live t) ok (good t)
    have e := congrArg low same
    rw [block,block,below_low,below_low] at e
    exact Prod.ext ((a _).trans (a _).symm) (by
      simpa only [decode,a (t+p),a t,if_true] using e)

include C in
theorem Certificate.invariant : Invariant b (fun c => ∃ h, steps up c h = b) p where
  seed := ⟨0,rfl⟩
  back := by
    rintro c _ ⟨h,e⟩
    exact ⟨h+1,by rw [ScannerDuality.steps_first,e]⟩
  safe := by
    rintro c cyc a ⟨h,e⟩
    exact C.safe cyc a e

include C in
theorem Certificate.period_dvd {x d : Nat} (least : Least M.tick x d) (a : Nat)
    (cut : column (steps M.tick x a) h = b) : d ∣ p :=
  C.invariant.period_dvd_of_rotation least a cut

end SmallMachine1494BoundaryRanks
