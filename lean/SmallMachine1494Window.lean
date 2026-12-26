import SmallMachine1494WindowSource
import SmallMachine1494WindowTrace

/-!
# How long can a new disagreement stay narrow?

Claude's K = 2 and K = 3 bounds, proved in a small rectangle instead
of constructing the moving-window graph. Read rows from high to low.
Row 0 agrees, row 1 differs at the central tick, and n further rows
follow the bit rule. The theorem exhibits two flips in the union of a
pair of adjacent rows, separated by at least K ticks. It needs no row
below the last one and places no restriction on the background.
-/

namespace SmallMachine1494Window
open SmallMachine1494Propagation (Rule)
open SmallMachine1494Resolution (check refute)

/-- The local update is imposed only where all five cells are visible. -/
def Follows (k n : Nat) (a : Track) : Prop :=
  ∀ i < n, ∀ t < 2*k,
    Rule (a i t) (a (i+1) t) (a (i+2) t) (a (i+1) (t+1)) (a (i+2) (t+1))

def Flip (a b : Track) (i t : Nat) : Prop :=
  a i t ≠ b i t ∨ a (i+1) t ≠ b (i+1) t

/-- Only ticks 0 through 2k are used. Different pairs of rows are free
to choose completely different windows. -/
def Bound (k n : Nat) : Prop :=
  ∀ {a b : Track}, Follows k n a → Follows k n b →
    (∀ t ≤ 2*k, a 0 t = b 0 t) → a 1 k ≠ b 1 k →
    ∃ i ≤ n, ∃ t ≤ 2*k, ∃ s ≤ 2*k, t+k ≤ s ∧ Flip a b i t ∧ Flip a b i s

private theorem converse {a b : Track} {i t : Nat} (h : Flip a b i t) : Flip b a i t :=
  h.imp Ne.symm Ne.symm

private theorem from_trace {k n : Nat} {xs : List Nat} (hk : k ≤ 3)
    (ok : check (source k n) xs = true) : Bound k n := by
  have impossible {a b : Track} (box : Box k n a b) : False := by
    obtain ⟨f,h⟩ := source_sound hk box
    exact refute _ h ok
  intro a b left right agree birth
  refine @Decidable.byContradiction _ (by unfold Flip; infer_instance) ?_
  intro h
  have narrow (i : Nat) (hi : i ≤ n) (t s : Nat) (gap : t+k ≤ s) (hs : s ≤ 2*k)
      (ft : Flip a b i t) (fs : Flip a b i s) : False :=
    h ⟨i,hi,t,by omega,s,hs,gap,ft,fs⟩
  by_cases orient : a 1 k = true
  · exact impossible (a := a) (b := b) ⟨agree,birth,orient,left,right,narrow⟩
  · have other : b 1 k = true :=
      (by decide : ∀ x y : Bool, x ≠ y → x ≠ true → y = true) _ _ birth orient
    exact impossible (a := b) (b := a)
      ⟨fun t ht => (agree t ht).symm,birth.symm,other,right,left,
       fun i hi t s gap hs ft fs => narrow i hi t s gap hs (converse ft) (converse fs)⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
private theorem verify_two : check (source 2 6) trace2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 16000 in
private theorem verify_three : check (source 3 8) trace3 = true := by decide +kernel

/-- At most five additional rows can stay within two-tick windows. -/
theorem two : Bound 2 6 := from_trace (by decide) verify_two

/-- At most seven additional rows can stay within three-tick windows. -/
theorem three : Bound 3 8 := from_trace (by decide) verify_three

/- One row less is possible in each finite rectangle. A row of 2k+1
bits starts at its earliest tick in the least significant bit. -/
private def unpack (k z : Nat) : Track := fun i t => z.testBit ((2*k+1)*i+t)

private theorem shorter {a b : Track} {k n : Nat} (left : Follows k n a)
    (right : Follows k n b) (eq : ∀ t ≤ 2*k, a 0 t = b 0 t) (ne : a 1 k ≠ b 1 k)
    (thin : ¬ ∃ i ≤ n, ∃ t ≤ 2*k, ∃ s ≤ 2*k, t+k ≤ s ∧ Flip a b i t ∧ Flip a b i s) :
    ¬ Bound k n := by
  exact fun bound => thin (bound left right eq ne)

/-- Sharpness in the five-tick rectangle alone. -/
theorem five_possible : ¬ Bound 2 5 := by
  apply shorter (a := unpack 2 0x6fc27db94) (b := unpack 2 0x7e461cb14)
  all_goals try simp only [Follows,Flip]
  all_goals decide +kernel

/-- Sharpness in the seven-tick rectangle alone. -/
theorem seven_possible : ¬ Bound 3 7 := by
  apply shorter (a := unpack 3 0x457ff708c4d55cf4) (b := unpack 3 0x7d2fd7c847d758f4)
  all_goals try simp only [Follows,Flip]
  all_goals decide +kernel

end SmallMachine1494Window
