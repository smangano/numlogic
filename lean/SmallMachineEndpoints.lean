import SmallMachineSurplus

/-!
# Many different endpoints with exactly the same score

The final floor(k/2) pairs can be replaced without changing any input
parity up to the endpoint. After three repairs the remaining controls
can encode floor(k/8) independent bits in the endpoint's future parities.
-/

namespace SmallMachineEndpoints
open SmallMachineProgram SmallMachineSpacing SmallMachineStream
open SmallMachineSurplus SmallMachinePairCarry SmallMachineReturns

variable {s k n u : Nat}

def score (s n : Nat) : Int := (tally (bit s) 0 (2*n) : Int) - n

/-- Every message can be read from the endpoint alone. -/
def Encodes (k s n u : Nat) : Prop :=
  ∀ w : Nat → Fin 2, ∃ y, y<2^k ∧ Path (2^k) s y (score s n) ∧
    ∀ i, 8*i<2*u → bit y (k-2*u+8*i)=(w i).val

theorem same_score {x a : Nat → Nat}
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i)) (room : n≤k) :
    tally (parity x) 0 n = tally (bit (x 0)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,ih (by omega),parity,before step 0 n (by omega),Nat.zero_add]

theorem from_free (hk : 2≤k) (lt : s<2^k) (start : delta (2^k) s=false)
    (room : 2*n≤k) : Encodes k s n n := by
  intro w
  have legalRows (i : Nat) :
      wire k s w (2*i) < 2 ∧
      (wire k s w (2*i) ≠ 0 ∨ delta (2^k) (row k s w (2*i))=false) ∧
      wire k s w (2*i+1)=0 := by
    rw [(row_even w i).1,(row_even w i).2]
    have e := legal w hk lt start i
    exact ⟨e.1,e.2,(row_odd w i).2⟩
  have init : row k s w 0 = s := rfl
  have path := weighed (row_step w) (init.symm ▸ lt : row k s w 0 < 2^k) legalRows n
  rw [same_score (row_step w) room,init,(row_even w n).1] at path
  refine ⟨_,bound w lt n,path,?_⟩
  intro i hi
  rw [← (row_even w n).1,← before (row_step w) (2*n) _ (by omega),
    show 2*n+(k-2*n+8*i)=8*i+k by omega, readout w hk]

private theorem first_pair (a : Nat) (room : 2*(n+1)≤k) :
    tally (bit s) 0 (2*(n+1)) =
      s%2+(nextLow (2^k) s a)%2 + tally (bit (pair (2^k) s a)) 0 (2*n) := by
  rw [show 2*(n+1)=2+2*n by omega, split_tally]
  have e : tally (bit s) 0 2 = s%2+(nextLow (2^k) s a)%2 := by
    have h : nextLow (2^k) s a%2=bit s 1 :=
      actual_bit (k:=k) (x:=s) (t:=1) a (by omega) rfl
    rw [h,tally,tally,tally,Nat.zero_add,Nat.zero_add]
    rfl
  rw [e]
  suffices ∀ j≤2*n, tally (bit s) 2 j=tally (bit (pair (2^k) s a)) 0 j from
    congrArg _ (this _ (Nat.le_refl _))
  intro j
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro h
    rw [tally,tally,ih (by omega),Nat.zero_add,show 2+j=j+1+1 by omega]
    have p := actual_bit (k:=k) (t:=j+1+1) (x:=s) a (by omega) rfl
    rw [actual] at p
    -- The second tick must be unwired. For a first control 0 the
    -- alternating reference trajectory uses 1 there instead.
    have q := actual_bit (k:=k) (x:=nextLow (2^k) s a) (t:=j+1) (1-a) (by omega) rfl
    have r := actual_bit (k:=k) (x:=nextLow (2^k) s a) (t:=j+1) 0 (by omega) rfl
    rw [← p,← show actual k (nextLow (2^k) s a) 0 (j+1) =
        actual k (nextLow (2^k) s a) (1-a) (j+1) from r.trans q.symm,
        actual]
    exact congrArg _ (actual_bit (k:=k) (t:=j) (x:=pair (2^k) s a) (1-0) (by omega) rfl)

theorem add_repair (lt : s<2^k) (room : 2*(n+1)≤k)
    (enc : Encodes k (heal (2^k) s) n u) : Encodes k s (n+1) u := by
  intro w
  obtain ⟨y,small,p,h⟩ := enc w
  have e := Path.edge lt (repair_bit (2^k) s) (repair_guard _ _)
  have q := e.append p
  refine ⟨y,small,?_,h⟩
  rw [show score s (n+1) = weight s (nextLow (2^k) s (repair (2^k) s)) +
        score (heal (2^k) s) n by
    unfold score weight heal
    rw [first_pair (repair (2^k) s) room]; omega]
  exact q

theorem endpoints (lt : s<2^k) (hk : 6≤k) :
    ∀ w : Nat → Fin 2, ∃ y, y<2^k ∧ Path (2^k) s y (score s (k/2)) ∧
      ∀ i<k/8, bit y (6+k%2+8*i)=(w i).val := by
  let r := k/2-3
  have hq : 2^k%4=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 2≤k))
  have e := from_free (n:=r) (by omega : 2≤k) (heal_lt (heal_lt (heal_lt lt)))
    (reset hq lt) (by unfold r; omega)
  have h := add_repair lt (by unfold r; omega)
    (add_repair (heal_lt lt) (by unfold r; omega)
      (add_repair (heal_lt (heal_lt lt)) (by unfold r; omega) e))
  rw [show r+1+1+1=k/2 by unfold r; omega] at h
  intro w
  obtain ⟨y,small,p,data⟩ := h w
  refine ⟨y,small,p,fun i hi => ?_⟩
  rw [← show k-2*r=6+k%2 by unfold r; omega]
  exact data _ (by unfold r; omega)

/-- Preserve the weight of an arbitrary path with at least floor(k/2)
pairs, replacing its last floor(k/2) pairs. -/
theorem replace_tail {x a : Nat → Nat} (hk : 6≤k)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (lt : x 0 < 2^k)
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0)
    (n : Nat) (long : k/2≤n) (w : Nat → Fin 2) :
    ∃ y, y<2^k ∧ Path (2^k) (x 0) y ((tally (parity x) 0 (2*n) : Int)-n) ∧
      ∀ i<k/8, bit y (6+k%2+8*i)=(w i).val := by
  let j := n-k/2
  have l : x (2*j)<2^k := by
    cases h : 2*j with
    | zero => exact lt
    | succ t => rw [step]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨y,small,tail,read⟩ := endpoints l hk w
  have pre := weighed step lt legal j
  have first (i : Nat) (bound : i≤k) :
      tally (parity x) (2*j) i = tally (bit (x (2*j))) 0 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [tally,tally,ih (by omega),parity,before step _ _ (by omega),Nat.zero_add]
  refine ⟨y,small,?_,read⟩
  rw [show 2*n=2*j+2*(k/2) by unfold j; omega,split_tally,first _ (by omega)]
  have h := pre.append tail
  unfold score at h
  rw [Int.natCast_add,show (n : Int)=(j : Int)+(↑(k/2 : Nat) : Int) by unfold j; omega,
      show ∀ a b c d : Int, a+b-(c+d)=(a-c)+(b-d) by intros; omega]
  exact h

end SmallMachineEndpoints
