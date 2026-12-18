import SmallMachinePrelude
import SmallMachineSurplus

/-!
# A fixed launch with two forced final controls

Ten pair controls 0011011110 determine the first 24 rows after loading.
The guards at ticks 20 and 22 require the next two controls to be 1.
The coefficients are independent of the width once k ≥ 25.
-/

namespace SmallMachineLaunch133
open SmallMachinePairCarry SmallMachineSurplus SmallMachinePrelude

def control : Nat → Nat
  | 2 | 3 | 5 | 6 | 7 | 8 => 1
  | _ => 0

variable {k t c : Nat} {x a : Nat → Nat}

private theorem tick (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (room : t<k) (row : x t+1=c*2^(k-t)) :
    x (t+1)+1=update (2^t) c (a t)*2^(k-(t+1)) ∧
    (delta (2^k) (x t)=true ↔ 2*2^t < 3*c) := by
  have pos : 0<2^(k-(t+1)) := Nat.pow_pos (by decide)
  have size : 2^k=2*2^t*2^(k-(t+1)) := by
    rw [← Nat.pow_succ',← Nat.pow_add,show t+1+(k-(t+1))=k by omega]
  rw [show k-t=k-(t+1)+1 by omega,Nat.pow_succ'] at row
  rw [step,size]
  exact ⟨(SmallMachineSurplus.advance (Nat.pow_pos (by decide)) pos row _).2,
    SmallMachineSurplus.guard pos row⟩

private theorem pair (hk : 25≤k)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (zero : ∀ i, a (2*i+1)=0)
    (i b d e : Nat) (room : i<12) (row : x (2*i)+1=b*2^(k-2*i))
      (use : a (2*i)=d)
      (formula : update (2^(2*i+1)) (update (2^(2*i)) b d) 0=e) :
      x (2*(i+1))+1=e*2^(k-2*(i+1)) := by
    have h₁ := (tick step (by omega) row).1
    have h₂ := (tick step (by omega) h₁).1
    rw [use,zero i,formula] at h₂
    rw [Nat.mul_succ]
    exact h₂

private theorem rows (hk : 25≤k)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (zero : ∀ i, a (2*i+1)=0)
    (start : 3*x 0+26=2^k) (fixed : ∀ i<10, a (2*i)=control i) :
    x 6+1=19*2^(k-6) ∧ x 20+1=729531*2^(k-20) ∧ tally (parity x) 0 6=2 ∧
    delta (2^k) (x 0)=false ∧ delta (2^k) (x 2)=false ∧
    delta (2^k) (x 8)=false ∧ delta (2^k) (x 18)=false := by
  have size : 2^k = 64*2^(k-6) := by
    rw [show (64:Nat)=2^6 by decide,← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have init : ∀ i, i<6 → a i=wire 0 0 1 i := by
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact fixed 0 (by decide)
    · exact zero 0
    · exact fixed 1 (by decide)
    · exact zero 1
    · exact fixed 2 (by decide)
    · exact zero 2
  obtain ⟨first,second,_,p0,p1,p2,p3,p4,p5,h⟩ :=
    odd_prelude (Nat.pow_pos (by decide)) (start.trans size)
      (by decide : 0<2) (by decide : 0<2) (by decide : 1<2)
      (fun i hi => by rw [step,size,init i hi])
  have c6 : x 6+1=19*2^(k-6) := h
  have c8 := pair hk step zero 3 19 1 107 (by decide) c6 (fixed 3 (by decide)) (by decide)
  have c10 := pair hk step zero 4 107 0 963 (by decide) c8 (fixed 4 (by decide)) (by decide)
  have c12 := pair hk step zero 5 963 1 1499 (by decide) c10 (fixed 5 (by decide)) (by decide)
  have c14 := pair hk step zero 6 1499 1 1203 (by decide) c12 (fixed 6 (by decide)) (by decide)
  have c16 := pair hk step zero 7 1203 1 59979 (by decide) c14 (fixed 7 (by decide)) (by decide)
  have c18 := pair hk step zero 8 59979 1 81059 (by decide) c16 (fixed 8 (by decide)) (by decide)
  have c20 := pair hk step zero 9 81059 0 729531 (by decide) c18 (fixed 9 (by decide)) (by decide)
  refine ⟨c6,c20,by simp [tally,parity,p0,p1,p2,p3,p4,p5],
    by rw [size]; exact first, by rw [size]; exact second,?_,?_⟩
  · rw [← Bool.not_eq_true,(tick step (by omega) c8).2]; decide
  · rw [← Bool.not_eq_true,(tick step (by omega) c18).2]; decide

theorem row24 (hk : 25≤k)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0)
    (start : 3*x 0+26=2^k) (fixed : ∀ i<10, a (2*i)=control i) :
    x 6+1=19*2^(k-6) ∧ x 24+1=1420331*2^(k-24) ∧ tally (parity x) 0 6=2 := by
  obtain ⟨c6,c20,count,_⟩ := rows hk step (fun i => (legal i).2.2) start fixed
  refine ⟨c6,?_,count⟩
  have forced (i b : Nat) (room : i<12) (row : x (2*i)+1=b*2^(k-2*i))
      (large : 2*2^(2*i)<3*b) : a (2*i)=1 := by
    have g := (tick step (by omega) row).2.mpr large
    obtain ⟨bit,guarded,_⟩ := legal i
    simp [g] at guarded
    omega
  have c22 := pair hk step (fun i => (legal i).2.2) 10 729531 1 3420051 (by decide) c20
    (forced 10 729531 (by decide) c20 (by decide)) (by decide)
  exact pair hk step (fun i => (legal i).2.2) 11 3420051 1 1420331 (by decide) c22
    (forced 11 3420051 (by decide) c22 (by decide)) (by decide)


/-- Use control 1 at every pair after the ten prescribed choices. -/
theorem attainable (hk : 25≤k) (odd : k%2=1) :
    ∃ x a : Nat → Nat, SmallMachineReturns.Path (2^k) 0 (x 0) (-(↑(k/2 : Nat) : Int)) ∧
      3*x 0+26=2^k ∧ (∀ i, x (i+1)=nextLow (2^k) (x i) (a i)) ∧
      (∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false) ∧ a (2*i+1)=0) ∧
      (∀ i<10, a (2*i)=control i) := by
  have h := loading (k/2) 1 (by omega)
  rw [show 2*(k/2)+1=k by omega] at h
  obtain ⟨s,_,start,path⟩ := h
  let a (t : Nat) := if t%2=0 then (if t/2<10 then control (t/2) else 1) else 0
  let x (t : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) s (fun i z => nextLow (2^k) z (a i)) t
  have step (i : Nat) : x (i+1)=nextLow (2^k) (x i) (a i) := rfl
  have zero (i : Nat) : a (2*i+1)=0 := by simp [a,show (2*i+1)%2=1 by omega]
  have fixed (i : Nat) (hi : i<10) : a (2*i)=control i := by simp [a,hi]
  have init : 3*x 0+26=2^k := start
  obtain ⟨_,_,_,g₀,g₂,g₈,g₁₈⟩ := rows hk step zero init fixed
  refine ⟨x,a,path,init,step,?_,fixed⟩
  intro i
  refine ⟨?_,?_,zero i⟩
  · by_cases hi : i<10
    · have small : ∀ j : Fin 10, control j.val<2 := by decide
      rw [fixed _ hi]; exact small ⟨i,hi⟩
    · simp [a,hi]
  · by_cases hi : i<10
    · rw [fixed _ hi]
      by_cases c : control i ≠ 0
      · exact .inl c
      right
      have check : ∀ j : Fin 10, control j.val=0 →
          j.val=0 ∨ j.val=1 ∨ j.val=4 ∨ j.val=9 := by decide
      rcases check ⟨i,hi⟩ (show control i=0 by omega) with h|h|h|h <;>
        change i=_ at h <;> subst i
      · exact g₀
      · exact g₂
      · exact g₈
      · exact g₁₈
    · left; simp [a,hi]

end SmallMachineLaunch133
