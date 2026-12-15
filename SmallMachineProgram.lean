import SmallMachineRecursive

/-!
# Prescribing the parity word after 1110

The width is chosen recursively. Each step increases the width and
appends one requested parity to the part of the word we control.
The width is fixed throughout each walk.
-/

namespace SmallMachineProgram
open SmallMachineRecursive SmallMachineFiveArithmetic SmallMachinePairCarry
open SmallMachineReturns

/-- Input parity at zero-based time t under shortcut Collatz. -/
def bit (x : Nat) : Nat → Nat
  | 0 => x%2
  | t+1 => bit (rule false x) t

/-- The corresponding bit in the actual pair graph. All pair controls
are one, which is always legal. Intermediate ticks use zero. -/
def actual (k x a : Nat) : Nat → Nat
  | 0 => x%2
  | t+1 => actual k (nextLow (2^k) x a) (1-a) t

private theorem branch (x : Nat) :
    2*rule false x=(1+2*(x%2))*x+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [rule,if_pos h,h]; omega
  · have e := shortcut (x/2)
    rw [show 2*(x/2)+1=x by omega] at e
    rw [h,e]; omega

theorem actual_bit {x y k t : Nat} (a : Nat) (room : t<k)
    (matchLow : x%2^(t+1)=y%2^(t+1)) :
    actual k x a t = bit y t := by
  induction t generalizing x y a with
  | zero => exact matchLow
  | succ t ih =>
    rw [actual,bit]
    apply ih _ (by omega)
    have even : 2 ∣ 2^(t+1+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
    have eq := congrArg (·%2) matchLow
    dsimp only at eq
    rw [Nat.mod_mod_of_dvd _ even,Nat.mod_mod_of_dvd _ even] at eq
    have both : (2*rule false x)%2^(t+1+1)=(2*rule false y)%2^(t+1+1) := by
      rw [branch,branch,eq,← Nat.mod_add_mod,← Nat.mul_mod_mod _ x,matchLow,
          Nat.mul_mod_mod,Nat.mod_add_mod]
    rw [Nat.pow_succ' (n:=t+1),Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at both
    have skip : 2^(t+1) ∣ 2^k/2*a := by
      rw [show k=(k-1).succ by omega,Nat.pow_succ' (n:=k-1),Nat.mul_div_cancel_left _ (by decide)]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    rw [nextLow,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
        Nat.add_mod,Nat.mod_eq_zero_of_dvd skip,Nat.add_zero,Nat.mod_mod]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) both

/-- A change at place d first changes the parity at tick d. -/
theorem first_difference {x y d b : Nat} (step : y=x+2^d*(2*b+1)) :
    (∀ i<d, bit x i=bit y i) ∧ bit x d + bit y d = 1 := by
  induction d generalizing x y b with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at step
            exact ⟨by intros; omega,by simp only [bit]; omega⟩
  | succ d ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at step
    have parity : x%2=y%2 := by omega
    have next : ∃ c, rule false y=rule false x+2^d*(2*c+1) := by
      have hx := branch x
      have hy := branch y
      rw [← parity] at hy
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · rw [h] at hx hy
        exact ⟨b, by omega⟩
      · rw [h] at hx hy
        exact ⟨3*b+1,by rw [show 2^d*(2*(3*b+1)+1) = 3*(2^d*(2*b+1)) by grind]; omega⟩
    obtain ⟨c,hc⟩ := next
    obtain ⟨same,diff⟩ := ih hc
    refine ⟨?_,diff⟩
    intro i hi
    cases i with
    | zero => exact parity
    | succ i => exact same i (by omega)

theorem index_step (m s : Nat) : ∃ b : Nat,
    X (s+2^m) = X s+2^(m+4)*(2*b+1) := by
  obtain ⟨d,h⟩ := lift m
  have odd : (3*59049^s*(2*d+1))%2=1 := by
    rw [Nat.mul_mod,Nat.mul_mod 3,Nat.pow_mod,show 59049%2=1 by decide,
        Nat.one_pow,show (2*d+1)%2=1 by omega]
  let b := 3*59049^s*(2*d+1)
  refine ⟨b/2,?_⟩
  rw [show 2*(b/2)+1=b by dsimp [b]; omega, X,X,Nat.pow_add,h,
      show m+4=(m+3).succ by omega,Nat.pow_succ]
  dsimp [b]
  grind

/-- Either candidate leaves all earlier parities unchanged. They
disagree at exactly the place currently requested. -/
theorem branches (m s : Nat) :
    let a := s+2^m
    let b := s+2^(m+1)
    (∀ i<m+4, bit (X s) i=bit (X a) i ∧ bit (X s) i=bit (X b) i) ∧
    bit (X a) (m+4)+bit (X b) (m+4)=1 := by
  obtain ⟨_,ha⟩ := index_step m s
  obtain ⟨_,hb⟩ := index_step (m+1) s
  obtain ⟨p,q⟩ := first_difference ha
  have r := (first_difference hb).1
  exact ⟨fun i hi => ⟨p i hi,r i (by omega)⟩, by
    rw [← r (m+4) (by omega),Nat.add_comm]
    exact q⟩

def schedule (w : Nat → Fin 2) : Nat → Nat
  | 0 => 1
  | m+1 =>
    let s := schedule w m
    if bit (X (s+2^m)) (m+4) = (w m).val then s+2^m else s+2^(m+1)

theorem schedule_size (w : Nat → Fin 2) (m : Nat) :
    2^m ≤ schedule w m ∧ schedule w m < 2^(m+1) := by
  induction m with
  | zero => simp [schedule]
  | succ m ih =>
    simp only [schedule,Nat.pow_succ] at *
    split <;> omega

theorem schedule_increases (w : Nat → Fin 2) (m : Nat) :
    schedule w m < schedule w (m+1) := by
  have := schedule_size w m
  have := schedule_size w (m+1)
  omega

theorem schedule_bit (w : Nat → Fin 2) (m : Nat) :
    ∀ i<m, bit (X (schedule w m)) (i+4)=(w i).val := by
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro i hi
    obtain ⟨same,toggle⟩ := branches m (schedule w m)
    rw [schedule]
    by_cases last : i=m
    · subst i
      have := (w m).isLt
      split <;> omega
    · obtain ⟨ha,hb⟩ := same (i+4) (by omega)
      split
      · exact ha.symm.trans (ih _ (by omega))
      · exact hb.symm.trans (ih _ (by omega))

private theorem initial (s : Nat) :
    bit (X s) 0=1 ∧ bit (X s) 1=1 ∧ bit (X s) 2=1 ∧ bit (X s) 3=0 := by
  have h : X s%16 = 7 := by
    rw [X,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,show 59049%16=9 by decide]
    have aux : 9^s%16=1 ∨ 9^s%16=9 := by
      induction s with
      | zero => exact .inl rfl
      | succ s ih =>
        rw [Nat.pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    rcases aux with a|a <;> rw [a] <;> decide
  have eq (i : Nat) (hi : i<4) : bit (X s) i = bit 7 i := by
    have low : X s%2^(i+1)=7%2^(i+1) := by
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show i+1≤4 by omega)),
          show 2^4=16 by decide,h]
    exact (actual_bit (k:=4) 1 hi (x:=X s) (y:=X s) rfl).symm.trans (actual_bit 1 hi low)
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  decide +kernel

/-- For each requested bit, choose the next strictly larger width.
At the resulting fixed width, start at a reachable residue and read
1110 followed by the prescribed prefix. No path search is involved. -/
theorem prescribe (w : Nat → Fin 2) (m : Nat) :
    let s := schedule w m
    let p := actual (K s) (X s) 1
    (∃ v : Int, Path (2^(K s)) 0 (X s) v) ∧
      p 0=1 ∧ p 1=1 ∧ p 2=1 ∧ p 3=0 ∧ ∀ i<m, p (i+4)=(w i).val := by
  let s := schedule w m
  have room : m+4<K s := by
    have := (schedule_size w m).1
    have := Nat.lt_two_pow_self (n:=m)
    unfold K s
    omega
  have eq (i : Nat) (hi : i<m+4) :
      actual (K s) (X s) 1 i = bit (X s) i := actual_bit 1 (by omega) rfl
  obtain ⟨v,_,hv⟩ := (accessible s).2
  obtain ⟨a,b,c,d⟩ := initial s
  exact ⟨⟨v,hv⟩,(eq 0 (by omega)).trans a,(eq 1 (by omega)).trans b,
    (eq 2 (by omega)).trans c,(eq 3 (by omega)).trans d,
    fun i hi => (eq (i+4) (by omega)).trans (schedule_bit w m i hi)⟩

end SmallMachineProgram
