import SmallMachineProgram
import SmallMachineSpacing

/-!
# Prescribing an infinite subsequence of parities at fixed width

The wire chosen at tick t first affects the parity at tick t+k.
To make a wire choice available every eight ticks, follow each
chosen pair by three pairs that restore a free entrance.
The stream lives in the guarded low graph.
-/

namespace SmallMachineStream
open SmallMachineFiveArithmetic SmallMachinePairCarry SmallMachineReturns
open SmallMachineSpacing SmallMachineProgram

variable {k : Nat} {x a : Nat → Nat}

/-- No future wire can change these k input parities. -/
theorem before (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (i t : Nat) (small : t<k) : x (i+t)%2 = bit (x i) t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [show i+t.succ=i+1+t by omega,ih _ (by omega),step]
    exact (actual_bit (x:=nextLow (2^k) (x i) (a i)) (t:=t) (k:=k)
      (1-a i) (by omega) rfl).symm.trans (actual_bit (x:=x i) (a i) small rfl)

private theorem lift_wire (l y b : Nat) :
    nextLow (2^(l+1)) y b = rule false (y+2^(l+1)*b) % 2^(l+1) := by
  rw [nextLow,Nat.pow_succ',Nat.mul_div_cancel_left _ (by decide),Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one y with e|o
  · rw [rule,if_pos e,rule,if_pos (by omega),
      show (y+2*(2^l*b))/2=y/2+2^l*b by omega]
  · have s := shortcut (y/2)
    rw [show 2*(y/2)+1=y by omega] at s
    have d := shortcut (y/2+2^l*b)
    rw [show 2*(y/2+2^l*b)+1=y+2*(2^l*b) by omega] at d
    rw [show rule false (y+2*(2^l*b))=rule false y+2^l*b+2*2^l*b by
          rw [Nat.mul_assoc]; omega, Nat.add_mul_mod_self_left]

/-- Exactly one extra wire determines the next parity. -/
theorem delayed (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (pos : 0<k) (i : Nat) :
    x (i+k)%2 = bit (x i+2^k*a i) k := by
  cases k with
  | zero => omega
  | succ l =>
    rw [show i+l.succ=i+1+l by omega,before step _ _ (by omega),step,bit]
    have h := lift_wire l (x i) (a i)
    exact (actual_bit (x:=nextLow (2^(l+1)) (x i) (a i)) (t:=l)
      (k:=l+1) 0 (by omega) rfl).symm.trans
        (actual_bit 0 (by omega) (by rw [h,Nat.mod_mod]))

def choose (k y : Nat) (b : Fin 2) : Nat :=
  if bit y k = b.val then 0 else 1

theorem hit (k y : Nat) (b : Fin 2) :
    bit (y+2^k*choose k y b) k = b.val := by
  have flip := (first_difference (x:=y) (d:=k) (b:=0) (y:=y+2^k) (by simp)).2
  have := b.isLt
  unfold choose
  split <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] <;> omega

/-- The controller reads the next requested bit every fourth pair. -/
def select (k : Nat) (w : Nat → Fin 2) (i y : Nat) :=
  if i%4=0 then choose k y (w (i/4)) else repair (2^k) y

def state (k s : Nat) (w : Nat → Fin 2) : Nat → Nat
  | 0 => s
  | i+1 => let y := state k s w i
           pair (2^k) y (select k w i y)

def control (k s : Nat) (w : Nat → Fin 2) (i : Nat) :=
  select k w i (state k s w i)

def mid (k s : Nat) (w : Nat → Fin 2) (i : Nat) :=
  nextLow (2^k) (state k s w i) (control k s w i)

def row (k s : Nat) (w : Nat → Fin 2) (t : Nat) :=
  if t%2=0 then state k s w (t/2) else mid k s w (t/2)

def wire (k s : Nat) (w : Nat → Fin 2) (t : Nat) :=
  if t%2=0 then control k s w (t/2) else 0

variable {s : Nat} (w : Nat → Fin 2)

theorem row_even (i : Nat) : row k s w (2*i)=state k s w i ∧
    wire k s w (2*i)=control k s w i := by
  simp [row,wire]

theorem row_odd (i : Nat) : row k s w (2*i+1)=mid k s w i ∧
    wire k s w (2*i+1)=0 := by
  simp [row,wire,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]

theorem row_step (i : Nat) :
    row k s w (i+1) = nextLow (2^k) (row k s w i) (wire k s w i) := by
  obtain ⟨j,h|h⟩ : ∃ j, i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
  · rw [h,(row_odd w j).1,(row_even w j).1,(row_even w j).2]; rfl
  · rw [h,show 2*j+1+1=2*(j+1) by omega,(row_even w _).1,
        (row_odd w j).1,(row_odd w j).2]; rfl

theorem bound (lt : s<2^k) (i : Nat) : state k s w i < 2^k := by
  induction i with
  | zero => exact lt
  | succ i ih => exact pair_lt ih

theorem fixed (i : Nat) (h : i%4≠0) :
    state k s w (i+1) = heal (2^k) (state k s w i) := by
  simp [state,select,h,heal]

theorem free (hk : 2≤k) (lt : s<2^k) (start : delta (2^k) s=false) (i : Nat) :
    delta (2^k) (state k s w (4*i))=false := by
  cases i with
  | zero => exact start
  | succ i =>
    rw [Nat.mul_succ, fixed w (4*i+3) (by omega),fixed w (4*i+2) (by omega),
        fixed w (4*i+1) (by omega)]
    exact reset (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)) (bound w lt _)

theorem legal (hk : 2≤k) (lt : s<2^k) (start : delta (2^k) s=false) (i : Nat) :
    control k s w i<2 ∧ (control k s w i≠0 ∨ delta (2^k) (state k s w i)=false) := by
  unfold control select
  split
  · refine ⟨by unfold choose; split <;> decide,.inr ?_⟩
    simpa only [show 4*(i/4)=i by omega] using free w hk lt start (i/4)
  · exact ⟨repair_bit _ _,repair_guard _ _⟩

theorem path (hk : 2≤k) (lt : s<2^k) (start : delta (2^k) s=false) (i : Nat) :
    ∃ cost, Path (2^k) s (state k s w i) cost := by
  induction i with
  | zero => exact ⟨_,.nil s⟩
  | succ i ih =>
    obtain ⟨cost,p⟩ := ih
    obtain ⟨b,g⟩ := legal w hk lt start i
    exact ⟨_,p.append (.edge (bound w lt i) b g)⟩

/-- A single stream works for all positions. It starts at any free residue. -/
theorem readout (hk : 2≤k) (i : Nat) :
    row k s w (8*i+k)%2 = (w i).val := by
  rw [show 8*i=2*(4*i) by omega,delayed (row_step w) (by omega),
      (row_even w _).1,(row_even w _).2]
  simp only [control,select,show 4*i%4=0 by omega, if_true,show 4*i/4=i by omega,hit]

theorem stream (hk : 2≤k) :
    (∀ i, control k 0 w i<2 ∧
        (control k 0 w i≠0 ∨ delta (2^k) (state k 0 w i)=false)) ∧
    (∀ i, ∃ cost, Path (2^k) 0 (state k 0 w i) cost) ∧
    (∀ i, row k 0 w (8*i+k)%2 = (w i).val) := by
  have lt : 0<2^k := Nat.pow_pos (by decide)
  have h : delta (2^k) 0=false := by simp [delta]
  exact ⟨legal w hk lt h,path w hk lt h,readout w hk⟩

end SmallMachineStream
