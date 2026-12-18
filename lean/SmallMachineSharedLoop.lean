import SmallMachineShared

/-!
# A shared two-pair loop and simultaneous positive returns

At Q=2^(8+10j), a common return through (9Q−38)/11 suffices for
both this width and the next. The example at j=4 uses 28 laps.
-/
namespace SmallMachineSharedLoop
open SmallMachineShared SmallMachinePairCarry SmallMachineFiveArithmetic
open SmallMachineReturns SmallMachineRepay SmallMachineSpacing SmallMachineZero

variable {Q x y z a : Nat} {u v : Int}

def base (Q : Nat) := (9*Q-38)/11

private theorem step {m : Nat} (lt : x<Q) (ha : a<2) (guard : permit Q x a)
    (e : nextLow Q x a=m) (f : nextLow Q m 0=y) (g : weight x m=u) :
    Low Q x y u := by
  have l := Low.edge lt ha guard
  rw [pair,e,f,g] at l
  exact l

private theorem odd (ho : x%2=1) : rule false x=(3*x+1)/2 := by
  have e := shortcut (x/2)
  rw [show 2*(x/2)+1=x by omega] at e
  omega

theorem lap (d : Nat) : Low (256+44*d) (206+36*d) (206+36*d) 1 := by
  have a : Low (256+44*d) (206+36*d) (91+16*d) 0 := by
    apply step (a:=1) (m:=231+40*d) (by omega) (by decide)
    · unfold permit; omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have b : Low (256+44*d) (91+16*d) (206+36*d) 1 := by
    apply step (a:=0) (m:=137+24*d) (by omega) (by decide)
    · simp only [permit,delta,decide_eq_false_iff_not]; omega
    · rw [nextLow,odd (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  exact a.append b

theorem shape (j : Nat) : ∃ d, 2^(8+10*j)=256+44*d := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨d,e⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,e,show (2:Nat)^10=1024 by decide]
    exact ⟨5952+1024*d,by omega⟩

theorem loop (j : Nat) : Low (2^(8+10*j)) (base (2^(8+10*j))) (base (2^(8+10*j))) 1 := by
  obtain ⟨d,e⟩ := shape j
  rw [e,show base (256+44*d)=206+36*d by unfold base; omega]
  exact lap d

theorem repeat_lap {Q z : Nat} (p : Low Q z z 1) (n : Nat) :
    Low Q z z (↑n+1) := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    rw [Int.natCast_succ]; exact ih.append p

theorem connected (j : Nat) (into : Low (2^(8+10*j)) 0 (base (2^(8+10*j))) u)
    (back : Low (2^(8+10*j)) (base (2^(8+10*j))) 0 v) :
    Profitable (2^(8+10*j)) ∧ Profitable (2^(9+10*j)) := by
  let n := (-u-v).toNat
  have g : 0<u+((n:Int)+1)+v := by unfold n; omega
  have ev : 2^(8+10*j)%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1≤8+10*j by omega))
  have mod3 : 2^(8+10*j)%3=1 := by
    rw [show 8+10*j=2*(4+5*j) by omega,SmallMachinePhase.even_power]
  have p := (into.append (repeat_lap (loop j) n)).append back
  obtain ⟨l,h⟩ := both ev mod3 p
  rw [show 9+10*j=(8+10*j)+1 by omega,Nat.pow_succ' (n:=8+10*j)]
  exact ⟨⟨_,g,l⟩,⟨_,g,h⟩⟩

def check (Q : Nat) : List Nat → Nat → Nat → Int → Bool
  | [], x, y, u => decide (x<Q ∧ x=y ∧ u=0)
  | a::rest, x, y, u =>
    decide (x<Q ∧ a<2 ∧ (a≠0 ∨ delta Q x=false) ∧ (a=0 ∨ x%2=0 ∨ Q≤3*x+1)) &&
    check Q rest (pair Q x a) y (u-weight x (nextLow Q x a))

theorem sound {w : List Nat} (h : check Q w x y u=true) : Low Q x y u := by
  induction w generalizing x u with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    rw [← h.2.1,h.2.2]; exact .nil h.1
  | cons a w ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lt,ha,ok⟩,t⟩ := h
    have l := (Low.edge lt ha ok).append (ih t)
    rw [show weight x (nextLow Q x a)+(u-weight x (nextLow Q x a))=u by omega] at l
    exact l

structure Example where
  into : List Nat
  u : Int
  back : List Nat
  v : Int

def sample : Nat → Example
  | 0 => ⟨[1,1,0,1,0,1,0,0,1,0,0,0,1,0,1],-8,[0,1,0,1,0,0,1,0,1,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,1],-10⟩
  | 1 => ⟨[1,0,1,0,0,1,0,0,1,0,0,1,0,0,0,1,0,1,0,0,0,1,1,1,0,0,0,0,0,1,0,0,1,0,1],-13,[0,1,0,1,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,1,1,0,1,1,1,1,1,1,1,1,1],-10⟩
  | 2 => ⟨[1,1,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,1,0,0,1,0,1,0,1,0,1,0,1],-24,[0,1,0,0,0,0,0,0,1,1,1,1,0,0,1,1,1,0,1,0,1,0,0,0,0,1,1,1,1,1,0,1,1,0,1,1,1,1,1,1,1,1],0⟩
  | 3 => ⟨[1,0,1,0,0,1,0,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,0,1,0,0,0,0,0,1,0,1,1,0,0,1,1,1,1,0,0,0,0,1,1,0,0,1,1,0,1],-20,[0,1,0,1,1,1,0,0,1,1,0,0,1,1,1,1,1,0,0,0,1,0,0,0,0,0,0,1,0,0,1,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,1,1,0,1,1,1,1],0⟩
  | 4 => ⟨[1,1,1,1,1,1,1,0,1,1,0,1,0,0,1,0,0,1,0,0,1,1,0,1,0,0,1,0,1,0,0,0,1,1,1,1,0,0,0,0,0,0,1,0,1,0,0,1,1,0,0,0,0,0,1,0,0,1,0,1],-35,[1,1,1,1,1,1,0,0,1,1,0,0,0,0,1,1,1,1,1,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,1,1],8⟩
  | _ => ⟨[],0,[],0⟩

def valid (j : Nat) : Bool :=
  let c := sample j
  let Q := 2^(8+10*j)
  check Q c.into 0 (base Q) c.u && check Q c.back (base Q) 0 c.v

set_option maxHeartbeats 2000000 in
theorem audit : (List.range 5).all valid=true := by decide +kernel

theorem twins {j : Nat} (h : j<5) :
    Profitable (2^(8+10*j)) ∧ Profitable (2^(9+10*j)) := by
  have ok := List.all_eq_true.mp audit j (List.mem_range.mpr h)
  simp only [valid,Bool.and_eq_true] at ok
  exact connected j (sound ok.1) (sound ok.2)

theorem fortyEight : Profitable (2^48) ∧ Profitable (2^49) :=
  twins (j:=4) (by decide)

end SmallMachineSharedLoop
