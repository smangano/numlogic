import SmallMachine1494Window
import SmallMachine1494SwapOrbit

/-!
# From a local window to an orbit of 1494

At the highest scanner disagreement j, bit j agrees at the given lag.
A swap of type a at tick t flips bit j−1 at tick t+1. Thus the first
row of flips is row 1 when row 0 means bit j. Apply the local theorem
provided at least n further bits remain, possibly down to bit zero.
-/

namespace SmallMachine1494Window
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryWitness (B D D_return)
open SmallMachine1494Propagation
open SmallMachine1494SwapOrbit (Highest)
open ScannerDuality (Periodic steps)

variable {k n x j l p h : Nat}

/-- A window of k successive phases modulo p, with any choice of origin. -/
def FitsArc (k p : Nat) (P : Nat → Prop) : Prop :=
  ∃ offset, ∀ t, P t → (t + offset) % p < k

/-- For p ≥ 3k, a distance from k to 2k cannot be shortened below k
by going around the other side of the circle. -/
theorem outside {t s : Nat} {P : Nat → Prop} (large : 3*k ≤ p)
    (gap : t+k ≤ s) (near : s ≤ t+2*k) (ft : P t) (fs : P s) : ¬ FitsArc k p P := by
  rintro ⟨off,w⟩
  have a := w t ft
  have b := w s fs
  have small : (t+off)%p + (s-t) < p := by omega
  have eq := Nat.mod_add_mod (t+off) p (s-t)
  rw [Nat.mod_eq_of_lt small,show t+off+(s-t) = s+off by omega] at eq
  omega

private def view (x j start : Nat) : Track :=
  fun i t => bit x (j-i) (start+t)

private theorem follows (start : Nat) (depth : n+1 ≤ j) :
    Follows k n (view x j start) := by
  intro i hi t _
  unfold view
  rw [show j-i = (j-(i+2))+2 by omega,show j-(i+1) = (j-(i+2))+1 by omega,
    ← Nat.add_assoc start t 1]
  exact bit_rule _ _ _

/-- Compare to a lag l on the union of bits j−i and j−(i+1). -/
def LagFlip (x j l i t : Nat) : Prop :=
  bit x (j-i) t ≠ bit x (j-i) (t+l) ∨ bit x (j-(i+1)) t ≠ bit x (j-(i+1)) (t+l)

private theorem flip_at {start i t : Nat}
    (f : Flip (view x j start) (view x j (start+l)) i t) :
    LagFlip x j l i (start+t) := by
  unfold Flip view at f
  rw [show start+l+t = start+t+l by omega] at f
  exact f

/-- No phase restrictions on the two witnesses. In particular the
interval may straddle the end of a period. -/
theorem at_birth (bound : Bound k n) (depth : n+1 ≤ j)
    (same : ∀ t, bit x j (t+l) = bit x j t) {start : Nat}
    (birth : bit x (j-1) (start+k) ≠ bit x (j-1) (start+k+l)) :
    ∃ i ≤ n, ∃ t s, start ≤ t ∧ t+k ≤ s ∧ s ≤ start+2*k ∧
      LagFlip x j l i t ∧ LagFlip x j l i s := by
  have eq (t : Nat) (_ : t ≤ 2*k) : view x j start 0 t = view x j (start+l) 0 t := by
    unfold view
    rw [Nat.sub_zero,show start+l+t = start+t+l by omega,same]
  have ne : view x j start 1 k ≠ view x j (start+l) 1 k := by
    unfold view
    rw [show start+l+k = start+k+l by omega]
    exact birth
  obtain ⟨i,hi,t,_,s,hs,gap,ft,fs⟩ := bound (follows _ depth) (follows _ depth) eq ne
  exact ⟨i,hi,start+t,start+s,by omega,by omega,by omega,flip_at ft,flip_at fs⟩

/-- A swap may be too close to tick zero. Use a later copy of that
same swap so the rectangle has k ticks of history on both sides. -/
private theorem center (cy : Cyclic (column x j)) (top : Highest x j l) (k : Nat) :
    ∃ start, bit x (j-1) (start+k) ≠ bit x (j-1) (start+k+l) := by
  obtain ⟨p,pos,r⟩ := cy
  obtain ⟨t,_,run⟩ := top.first
  have a : SmallMachine1494Swap.SwapA (column x j (t+1)) (column x j (t+1+l)) := run.1
  have later (m : Nat) : ∃ u ≥ m, SmallMachine1494Swap.SwapA
      (column x j u) (column x j (u+l)) := by
    induction m with
    | zero => exact ⟨t+1,Nat.zero_le _,a⟩
    | succ m ih =>
      obtain ⟨u,hu,b⟩ := ih
      exact ⟨u+p,by omega,by rw [show u+p+l=u+l+p by omega,r,r]; exact b⟩
  obtain ⟨u,hu,b⟩ := later k
  have d := top.depth
  rw [show j = (j-1)+1 by omega] at b
  refine ⟨u+1-k,?_⟩
  rw [show u+1-k+k = u+1 by omega]
  exact swapA_flip b

/-- A pair of adjacent bit rows escapes every k-tick arc. Different
pairs may choose different offsets, including windows crossing phase 0. -/
def Escapes (x j l k n p : Nat) : Prop :=
  ∃ i ≤ n, ¬ FitsArc k p (LagFlip x j l i)

theorem from_highest (bound : Bound k n) (cy : Cyclic (column x j))
    (top : Highest x j l) (depth : n+1 ≤ j) (large : 3*k ≤ p) :
    Escapes x j l k n p := by
  obtain ⟨start,b⟩ := center cy top k
  obtain ⟨i,hi,t,s,ht,gap,hs,ft,fs⟩ :=
    at_birth bound depth (bit_repeats_below cy top.agrees) b
  exact ⟨i,hi,outside large gap (by omega) ft fs⟩

/-- Both thresholds for a hypothetical failure of 48-tick return
under B. The thresholds 7 and 9 are conditional. We project all laps
modulo 48 without assuming that 48 is a period of the orbit. -/
theorem under_B (cyc : Periodic M.tick x) (cut : column x h = B)
    (bad : steps M.tick x 48 ≠ x) :
    ∃ j < h, Highest x j 48 ∧
      (7 ≤ j → Escapes x j 48 2 6 48) ∧ (9 ≤ j → Escapes x j 48 3 8 48) := by
  obtain ⟨j,lt,top⟩ := SmallMachine1494SwapOrbit.under_B cyc cut bad
  obtain ⟨p,hp,r⟩ := cyc
  have cy : Cyclic (column x j) := ⟨p,hp,repeats r j⟩
  exact ⟨j,lt,top,fun d => from_highest two cy top d (by decide),
    fun d => from_highest three cy top d (by decide)⟩

/-- A genuine nonvacuous control at the half-period of D. -/
theorem D_control : Escapes D 27 24 2 6 24 ∧ Escapes D 27 24 3 8 24 := by
  have cy : Cyclic (column D 27) := ⟨48,by decide,repeats D_return 27⟩
  exact ⟨from_highest two cy SmallMachine1494SwapOrbit.D_control (by decide) (by decide),
    from_highest three cy SmallMachine1494SwapOrbit.D_control (by decide) (by decide)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
/-- The first four bit rows of the control, in one half-period. -/
theorem D_phases : ∀ t : Fin 24,
    bit D 27 t.val = bit D 27 (t.val+24) ∧
    (bit D 26 t.val ≠ bit D 26 (t.val+24) ↔ t.val = 9) ∧
    (bit D 25 t.val ≠ bit D 25 (t.val+24) ↔ t.val = 9) ∧
    (bit D 24 t.val ≠ bit D 24 (t.val+24) ↔
      t.val = 9 ∨ t.val = 10 ∨ t.val = 15 ∨ t.val = 18) := by
  decide +kernel

end SmallMachine1494Window
