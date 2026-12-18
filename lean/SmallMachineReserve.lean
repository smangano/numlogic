import SmallMachineStream
import SmallMachineRepay

/-!
# An exact account of the weight available on a return

Pair i can select the input parity k ticks later unless its control is
forced. The reserve counts the parities in this phase which are already
fixed. In even widths a forced entrance has to be charged to the preceding
pair. The correction term below ensures each local bonus is nonnegative.
-/

namespace SmallMachineReserve
open SmallMachineProgram SmallMachineStream SmallMachinePairCarry
open SmallMachineFiveArithmetic SmallMachineReturns SmallMachineSpacing

variable {k x y a : Nat}

/-- Sum every other parity of the ordinary shortcut trajectory. -/
def count (x p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count x p n + bit x (2*n+p)

def forced (k x : Nat) := (delta (2^k) x).toNat
def offset (k x : Nat) := if k%2=0 then forced k x else 0
def reserve (k x : Nat) : Int :=
  (count x (k%2) (k/2) : Int) - offset k x

/-- A temporary tick sequence for one edge, padded with zeros. -/
private def ticks (k x a : Nat) : Nat → Nat
  | 0 => x
  | i+1 => nextLow (2^k) (ticks k x a i) (if i=0 then a else 0)

private theorem steps (k x a i : Nat) :
    ticks k x a (i+1) = nextLow (2^k) (ticks k x a i)
      ((fun j => if j=0 then a else 0) i) := rfl

theorem shift_bit (hk : 2≤k) (x a i : Nat) (room : 2+i≤k) :
    bit (pair (2^k) x a) i =
      if 2+i=k then bit (x+2^k*a) k else bit x (2+i) := by
  have h := before (steps k x a) 2 i (by omega)
  rw [show pair (2^k) x a=ticks k x a 2 by rfl,← h]
  split
  · rename_i e
    rw [e]
    simpa only [Nat.zero_add,if_true] using delayed (steps k x a) (by omega) 0
  · have e := before (steps k x a) 0 (2+i) (by omega)
    rwa [Nat.zero_add] at e

private theorem shift_aux (x a p n : Nat) (room : 2*n+p<k) :
    count (pair (2^k) x a) p n + bit x p = count x p (n+1) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),
        show 2+(2*n+p)=2*(n+1)+p by omega,
        Nat.add_right_comm,ih (by omega),count.eq_2 x p (n+1)]

theorem shift (hk : 2≤k) (x a : Nat) :
    count (pair (2^k) x a) (k%2) (k/2) + bit x (k%2) =
      count x (k%2) (k/2) + bit (x+2^k*a) k := by
  let n := k/2-1
  have h := shift_aux (k:=k) x a (k%2) n (by unfold n; omega)
  rw [show k/2=n+1 by unfold n; omega,count,
      shift_bit hk _ _ _ (by unfold n; omega),if_pos (by unfold n; omega),
      Nat.add_right_comm,h]

theorem pair_parity (hk : 2≤k) (x a : Nat) :
    nextLow (2^k) x a % 2 = bit x 1 := by
  exact actual_bit (k:=k) (x:=x) (t:=1) a (by omega) rfl

theorem paid (hk : 2≤k) (x a : Nat) :
    forced k (pair (2^k) x a) ≤ bit x 1 := by
  let m := nextLow (2^k) x a
  have b : m<2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [← pair_parity hk x a]
  change forced k (nextLow (2^k) m 0) ≤ m%2
  rcases Nat.mod_two_eq_zero_or_one m with he|ho
  · have h : nextLow (2^k) m 0=m/2 := by
      rw [nextLow,rule,if_pos he,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
    rw [h,forced,delta,decide_eq_false (by omega)]
    simp
  · rw [ho,forced]
    cases delta (2^k) (nextLow (2^k) m 0) <;> decide

theorem forced_le (k x : Nat) : forced k x ≤ x%2 := by
  unfold forced delta
  by_cases h : x%2=1 ∧ 2*2^k≤3*x+1
  · simp [h]
  · rw [decide_eq_false h]; simp

private theorem limits (x p n : Nat) :
    count x p n≤n ∧ (0<n → bit x p≤count x p n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have top (x i : Nat) : bit x i≤1 := by
      induction i generalizing x with
      | zero => rw [bit]; omega
      | succ j h => rw [bit]; exact h _
    have := top x (2*n+p)
    rw [count]
    by_cases h : n=0
    · subst n; simp [count]; exact top _ _
    · omega

theorem bounds (hk : 2≤k) (x : Nat) :
    0≤reserve k x ∧ reserve k x≤(↑(k/2 : Nat) : Int) := by
  obtain ⟨b,h⟩ := limits x (k%2) (k/2)
  specialize h (by omega)
  unfold reserve offset
  split
  · rename_i e
    rw [e,bit] at h
    rw [e] at b ⊢
    have := forced_le k x
    omega
  · omega

def delayedBit (k x a : Nat) := bit (x+2^k*a) k
def gain (k x a : Nat) : Int :=
  weight x (nextLow (2^k) x a) + reserve k (pair (2^k) x a) - reserve k x

/-- The gain splits into an uncharged odd input and the delayed choice.
For even widths, a forced next entrance is paid for by the middle tick. -/
theorem account (hk : 2≤k) (x a : Nat) :
    gain k x a =
      (if k%2=0 then (bit x 1 : Int) - forced k (pair (2^k) x a)
       else (↑(x%2 : Nat) : Int) - forced k x) +
      ((delayedBit k x a : Int) + forced k x - 1) := by
  have h := shift hk x a
  unfold gain weight reserve delayedBit offset
  rw [pair_parity hk]
  rcases Nat.mod_two_eq_zero_or_one k with e|o
  · rw [e,bit] at h
    simp only [e,if_true]; omega
  · rw [o] at h
    simp only [o,if_neg (by decide : ¬ (1:Nat)=0)]; omega

/-- A deviation means a free wire chose the delayed even parity. -/
def debit (k x a : Nat) : Nat :=
  if forced k x=0 ∧ delayedBit k x a=0 then 1 else 0

theorem cost (hk : 2≤k) (x a : Nat) : -(debit k x a : Int) ≤ gain k x a := by
  rw [account hk]
  have := paid hk x a
  have := forced_le k x
  unfold debit
  split <;> split <;> omega

def greedy (k x : Nat) := if delta (2^k) x then 1 else choose k x 1

theorem legal (k x : Nat) : greedy k x<2 ∧ (greedy k x≠0 ∨ delta (2^k) x=false) := by
  cases h : delta (2^k) x <;> simp [greedy,h,choose] <;> split <;> decide

theorem free_gain (hk : 2≤k) (x : Nat) : 0≤gain k x (greedy k x) := by
  have h := cost hk x (greedy k x)
  have e : debit k x (greedy k x)=0 := by
    unfold debit
    cases c : delta (2^k) x
    · simp [greedy,c,delayedBit,hit]
    · simp [forced,c]
  simpa [e] using h

/-- An ordinary legal path augmented with the number of deviations. -/
inductive Route (k : Nat) : Nat → Nat → Int → Nat → Prop
  | nil (x : Nat) : Route k x x 0 0
  | step {x a y w n} (small : x<2^k) (binary : a<2)
      (ok : a≠0 ∨ delta (2^k) x=false)
      (rest : Route k (pair (2^k) x a) y w n) :
      Route k x y (weight x (nextLow (2^k) x a)+w) (debit k x a+n)

variable {w : Int} {n : Nat}

theorem budget (hk : 2≤k) (r : Route k x y w n) :
    Path (2^k) x y w ∧ reserve k x ≤ w + reserve k y + (n : Int) := by
  induction r with
  | nil => exact ⟨.nil _,by simp⟩
  | @step x a y w n small binary ok _ ih =>
    have e := cost hk x a
    unfold gain at e
    exact ⟨(Path.edge small binary ok).append ih.1, by omega⟩

theorem no_loss (hk : 2≤k) (r : Route k x x w 0) : 0≤w := by
  have h := (budget hk r).2
  omega

theorem zero (k : Nat) : reserve k 0=0 := by
  have e (i : Nat) : bit 0 i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [bit,show rule false 0=0 by rfl,ih]
  have f (i : Nat) : count 0 (k%2) i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [count,ih,e]
  simp [reserve,offset,forced,delta,f]

theorem sufficient {credit : Int} (hk : 2≤k) (r : Route k x 0 w n)
    (enough : (n : Int) < reserve k x + credit) :
    SmallMachineRepay.Affordable (2^k) x credit := by
  obtain ⟨p,e⟩ := budget hk r
  rw [zero] at e
  exact ⟨_,p,by omega⟩

end SmallMachineReserve
