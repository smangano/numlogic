import SmallMachineAfter
import SmallMachineLongOdd

/-!
# Scaling the first controls of an odd run

A row has x+1 = c * 2^(k-t). Set H = 2^t and B = 2^(k-t-1).
Each new wire updates c by a formula independent of the width.
These lemmas justify the reduction in claude/machines/switch_credit.py.
The coverage computation itself is external to Lean.
-/

namespace SmallMachineSurplus
open SmallMachineFiveArithmetic SmallMachinePairCarry SmallMachineProgram
open SmallMachineAfter SmallMachineStream SmallMachineReturns

variable {H B c z k t : Nat}

/-- The representative is in [1, 2*H], including the upper endpoint. -/
def update (H c a : Nat) := (3*c+a*H-1)%(2*H)+1

theorem guard (pos : 0<B) (row : z+1=c*(2*B)) :
    delta (2*H*B) z = true ↔ 2*H < 3*c := by
  rw [show c*(2*B)=2*(c*B) by grind] at row
  have cmp : 2*H*B < 3*c*B ↔ 2*H < 3*c := Nat.mul_lt_mul_right pos
  rw [Nat.mul_assoc 3] at cmp
  simp only [delta,decide_eq_true_eq]
  omega

theorem advance (hp : 0<H) (pos : 0<B) (row : z+1=c*(2*B)) (a : Nat) :
    z%2=1 ∧ nextLow (2*H*B) z a+1 = update H c a*B := by
  rw [show c*(2*B)=2*(c*B) by grind] at row
  refine ⟨by omega,?_⟩
  have h := shortcut (z/2)
  rw [show 2*(z/2)+1=z by omega] at h
  have pc : 0<c := by cases c <;> simp_all
  have lower : B ≤ c*B := Nat.le_mul_of_pos_left B pc
  have hl : rule false z + (2*H*B)/2*a = (3*c+a*H-1)*B+(B-1) := by
    rw [Nat.mul_assoc 2 H, Nat.mul_div_cancel_left _ (by decide),
        Nat.sub_mul, Nat.one_mul,Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc a,
        Nat.mul_comm (H*B) a]
    omega
  rw [nextLow,hl,update,Nat.add_mul,Nat.one_mul]
  let n := 3*c+a*H-1
  have sm := Nat.mod_lt n (show 0<2*H by omega)
  have sl := Nat.mul_le_mul_right B (show n%(2*H)+1≤2*H by omega)
  rw [Nat.add_mul,Nat.one_mul] at sl
  rw [show n*B+(B-1)=(n%(2*H)*B+(B-1))+2*H*B*(n/(2*H)) by
        have h' := congrArg (·*B) (Nat.mod_add_div n (2*H))
        dsimp only at h'
        rw [Nat.add_mul, Nat.mul_right_comm (2*H) _ B] at h'
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  dsimp [n]
  omega

/-- The same loading word works for even and odd widths. -/
theorem loading (r p : Nat) (large : 3≤r) :
    ∃ y, y<2^(2*r+p) ∧ 3*y+13*2^p = 2^(2*r+p) ∧
      Path (2^(2*r+p)) 0 y (-(r : Int)) := by
  obtain ⟨d,h,e⟩ := SmallMachineLongOdd.launch_digits (r-3)
  rw [Nat.sub_add_cancel large] at h e
  obtain ⟨lt,path⟩ := SmallMachinePlace.write_digits h (b:=2^p) (Nat.pow_pos (by decide))
  rw [Nat.pow_add,Nat.pow_mul,show 2^2=4 by decide]
  refine ⟨_,Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by decide)),?_,path⟩
  rw [← Nat.mul_assoc,← Nat.add_mul,e]

variable {x a : Nat → Nat}

def tally (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f i n + f (i+n)

def parity (x : Nat → Nat) (i : Nat) := x i % 2

theorem split_tally (f : Nat → Nat) (n m : Nat) :
    tally f 0 (n+m)=tally f 0 n + tally f n m := by
  induction m with
  | zero => simp [tally]
  | succ m ih => rw [← Nat.add_assoc,tally,ih,tally,Nat.zero_add,Nat.add_assoc]

/-- A legal sequence of pairs has weight equal to its tally minus its length. -/
theorem weighed (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (lt : x 0 < 2^k)
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0) (n : Nat) :
    Path (2^k) (x 0) (x (2*n)) ((tally (parity x) 0 (2*n) : Int)-n) := by
  induction n with
  | zero => simpa [tally] using (Path.nil (Q:=2^k) (x 0))
  | succ n ih =>
    have bound : x (2*n) < 2^k := by
      cases e : 2*n with
      | zero => exact lt
      | succ j => rw [step]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨b,g,h⟩ := legal n
    have edge := Path.edge bound b g
    rw [← step,← h,← step] at edge
    rw [Nat.mul_succ,tally,tally,Nat.zero_add,Nat.zero_add]
    have q := ih.append edge
    unfold weight at q
    unfold parity at *
    rw [show ((tally (fun i => x i % 2) 0 (2*n) + x (2*n)%2 + x (2*n+1)%2 : Nat) : Int)
        - (↑(n+1 : Nat) : Int) = (tally (fun i => x i % 2) 0 (2*n) : Int) - n +
        ((x (2*n)%2 : Nat) + ((x (2*n+1)%2 : Nat) : Int) - 1) by omega]
    exact q

theorem after_tally {m : Nat} (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (room : m≤t) (early : t≤k) (row : x t+1=c*2^(k-t))
    (eq : (z+1)%2^m=(c*3^(k-t))%2^m) :
    tally (parity x) k m=tally (bit z) 0 m := by
  have h := (after_odd step early row).2
  have aux := congrArg (·%2^m) h
  dsimp only at aux
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 room),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 room),← eq] at aux
  have pos : 0<2^m := Nat.pow_pos (by decide)
  have low := congrArg (fun v => (v+(2^m-1))%2^m) aux
  dsimp only at low
  rw [Nat.mod_add_mod,Nat.mod_add_mod,show x k+1+(2^m-1)=x k+2^m by omega,
    show z+1+(2^m-1)=z+2^m by omega,Nat.add_mod_right,Nat.add_mod_right] at low
  suffices ∀ i≤m, tally (parity x) k i=tally (bit z) 0 i from this m (Nat.le_refl m)
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro hi
    have same := congrArg (·%2^(i+1)) low
    dsimp only at same
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi)] at same
    rw [tally,tally,ih (by omega),Nat.zero_add,parity,before step _ _ (by omega)]
    exact congrArg _ ((actual_bit (k:=k) (x:=x k) (t:=i) 0 (by omega) rfl).symm.trans
      (actual_bit 0 (by omega) same))

/-- One successful finite score is enough. The prefix ending at time b
has two odd inputs. Its next k-b inputs are odd. A second, later row
at time m fixes the m parities after time k. -/
theorem positive {r p j b m d : Nat}
    (width : k=2*r+p) (pre : b=5+p) (extra : m+p=2*j)
    (size : b≤m) (room : m≤k)
    (step : ∀ i, x (i+1)=nextLow (2^k) (x i) (a i))
    (lt : x 0 < 2^k)
    (legal : ∀ i, a (2*i)<2 ∧ (a (2*i) ≠ 0 ∨ delta (2^k) (x (2*i))=false)
        ∧ a (2*i+1)=0)
    (load : Path (2^k) 0 (x 0) (-(r : Int)))
    (start : tally (parity x) 0 b=2) (row₁ : x b+1=d*2^(k-b))
    (row₂ : x m+1=c*2^(k-m))
    (eq : (z+1)%2^m=(c*3^(k-m))%2^m) (win : j+4≤tally (bit z) 0 m) :
    ∃ cost : Int, 0<cost ∧ Path (2^k) 0 (x (k+m)) cost := by
  have ones := (after_odd step (show b≤k by omega) row₁).1
  have run (n : Nat) (limit : b+n≤k) : tally (parity x) b n=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tally,ih (by omega),parity,ones _ (by omega) (by omega)]
  have score := split_tally (parity x) b (k-b)
  rw [Nat.add_sub_of_le (by omega),start,run _ (by omega)] at score
  have tail := after_tally step (Nat.le_refl m) room row₂ eq
  have path := load.append (weighed step lt legal (r+j))
  rw [show 2*(r+j)=k+m by omega,split_tally,score,tail] at path
  exact ⟨_,by omega,path⟩

end SmallMachineSurplus
