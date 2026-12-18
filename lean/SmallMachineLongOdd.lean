import SmallMachinePlace

/-!
# A contiguous run of k−6 odd inputs at every odd width k ≥ 7

Write k = 2n+7. The first n+3 controls are 1,0,1 followed by n ones.
Then three zero controls give parity 01,01,00 and reach 6·4^n−1.
From there constant pair control 1 gives n pairs 11 and one pair 10.
The total weight from zero through the final even tick is always −4.
-/

namespace SmallMachineLongOdd
open SmallMachinePlace SmallMachineProgram SmallMachineReturns
open SmallMachinePairCarry SmallMachineFiveArithmetic

theorem launch_digits (n : Nat) :
    ∃ d, Digits (n+3) d ∧ 3*d+13=4^(n+3) := by
  induction n with
  | zero =>
    exact ⟨17, .add 1 (by decide) (.add 0 (by decide) (.add 1 (by decide) .empty)),
      by decide⟩
  | succ n ih =>
    obtain ⟨d,hd,e⟩ := ih
    rw [show n.succ+3=(n+3).succ by omega]
    exact ⟨_, .add 1 (by decide) hd, by rw [Nat.pow_succ 4 (n+3)]; omega⟩

private theorem unwrapped {Q x y : Nat} (bound : y<Q)
    (step : 2*y=if x%2=0 then x else 3*x+1) : nextLow Q x 0=y := by
  have e : rule false x=y := by
    split at step
    · rw [rule,if_pos (by omega)]; omega
    · have h := shortcut (x/2)
      rw [show 2*(x/2)+1=x by omega] at h
      omega
  rw [nextLow,e,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt bound]

private theorem plain {Q x m y : Nat} {w : Int}
    (small : 2*x<Q) (mid : m<Q) (last : y<Q)
    (a : 2*m=if x%2=0 then x else 3*x+1)
    (b : 2*y=if m%2=0 then m else 3*m+1)
    (hw : weight x m=w) : Path Q x y w :=
  edge (a:=0) (by omega) (by decide) (Or.inr (by simp [delta]; omega))
    (unwrapped mid a) (unwrapped last b) hw

theorem prelude {x b : Nat} (pos : 0<b) (eq : 3*x+26=128*b) :
    Path (128*b) x (6*b-1) (-1) := by
  have a : Path (128*b) x (32*b-6) 0 := by
    apply plain (m:=x/2) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have c : Path (128*b) (32*b-6) (24*b-4) 0 := by
    apply plain (m:=16*b-3) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  have d : Path (128*b) (24*b-4) (6*b-1) (-1) := by
    apply plain (m:=12*b-2) (by omega) (by omega) (by omega)
      (by split <;> omega) (by split <;> omega) (by unfold weight; omega)
  exact (a.append c).append d

theorem entry (n : Nat) :
    Path (2^(2*n+7)) 0 (6*4^n-1) (-(n : Int)-4) := by
  obtain ⟨d,hd,e⟩ := launch_digits n
  have p := (write_digits hd (b:=2) (by decide)).2
  rw [Nat.pow_add,show 4^3=64 by decide] at e p
  rw [show 4^n*64*2=128*4^n by omega] at p
  have q := p.append (prelude (b:=4^n) (Nat.pow_pos (by decide)) (by omega))
  rw [Nat.pow_add, Nat.pow_mul,show 2^2=4 by decide,show 2^7=128 by decide,
    Nat.mul_comm (4^n),show -(n : Int)-4= -((n+3 : Nat) : Int)+ -1 by omega]
  exact q

private theorem ordinary {x m d : Nat} (od : d%2=1) (v : x+1=2^m*d) :
    (∀ i<m, bit x i=1) ∧ bit x m=0 := by
  induction m generalizing x d with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at v
    exact ⟨by intros; omega, by rw [bit]; omega⟩
  | succ m ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at v
    have e := shortcut (x/2)
    rw [show 2*(x/2)+1=x by omega] at e
    have h : rule false x+1=2^m*(3*d) := by
      rw [show 2^m*(3*d)=3*(2^m*d) by grind]
      omega
    obtain ⟨first,last⟩ := ih (by omega) h
    refine ⟨?_,by rw [bit]; exact last⟩
    intro i hi
    cases i with
    | zero => rw [bit]; omega
    | succ i => rw [bit]; exact first i (by omega)

/-- The very next input after the prescribed odd inputs is even. -/
theorem exact_run (n : Nat) :
    let p := actual (2*n+7) (6*4^n-1) 1
    (∀ i<2*n+1, p i=1) ∧ p (2*n+1)=0 := by
  have pos : 0<4^n := Nat.pow_pos (by decide)
  have eq : 6*4^n-1+1=2^(2*n+1)*3 := by
    rw [Nat.pow_succ,Nat.pow_mul,show 2^2=4 by decide]; omega
  obtain ⟨a,b⟩ := ordinary (by decide : 3%2=1) eq
  dsimp only
  exact ⟨fun i hi => (actual_bit 1 (by omega) rfl).trans (a i hi),
    (actual_bit 1 (by omega) rfl).trans b⟩

/-- Endpoint of j pairs with control one on every pair. -/
def finish (k x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => finish k (nextLow (2^k) (nextLow (2^k) x 1) 0) j

theorem run_path {k x n : Nat} (lt : x<2^k)
    (od : ∀ i<2*n+1, actual k x 1 i=1)
    (ev : actual k x 1 (2*n+1)=0) :
    Path (2^k) x (finish k x (n+1)) (n : Int) := by
  induction n generalizing x with
  | zero =>
    have hx : x%2=1 := od 0 (by decide)
    have hm : nextLow (2^k) x 1%2=0 := ev
    exact edge lt (by decide : 1<2) (Or.inl (by decide)) rfl rfl
      (by simp [weight,hx,hm])
  | succ n ih =>
    have hx : x%2=1 := od 0 (by omega)
    have hm : nextLow (2^k) x 1%2=1 := od 1 (by omega)
    let z := nextLow (2^k) (nextLow (2^k) x 1) 0
    have a : Path (2^k) x z 1 := edge lt (by decide : 1<2) (Or.inl (by decide))
      rfl rfl (by simp [weight,hx,hm])
    have b : Path (2^k) z (finish k z (n+1)) (n : Int) := by
      apply ih (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      · intro i hi
        exact od (i+2) (by omega)
      · rw [show 2*(n+1)+1=2*n+1+2 by omega] at ev
        exact ev
    rw [show (n.succ : Int) = 1+(n : Int) by omega]
    exact a.append b

theorem long_odd (n : Nat) :
    let k := 2*n+7
    let x := 6*4^n-1
    let y := finish k x (n+1)
    let p := actual k x 1
    Path (2^k) 0 x (-(n : Int)-4) ∧
    (∀ i<2*n+1, p i=1) ∧ p (2*n+1)=0 ∧
    Path (2^k) x y (n : Int) ∧ Path (2^k) 0 y (-4) := by
  obtain ⟨od,ev⟩ := exact_run n
  have lt : 6*4^n-1 < 2^(2*n+7) := by
    have pos : 0<4^n := Nat.pow_pos (by decide)
    rw [Nat.pow_add,Nat.pow_mul,show 2^2=4 by decide,show 2^7=128 by decide]
    omega
  have b := run_path lt od ev
  refine ⟨entry n,od,ev,b,?_⟩
  rw [show (-4 : Int) = -(n : Int)-4+n by omega]
  exact (entry n).append b

/-- The first seven ticks depend on just three of the launch digits. -/
private theorem low_three {n d : Nat} (hd : Digits (n+3) d) :
    Digits 3 (d%64) := by
  induction n generalizing d with
  | zero =>
    have lt : d<64 := (write_digits hd (b:=1) (by decide)).1
    rwa [Nat.mod_eq_of_lt lt]
  | succ n ih =>
    cases hd with
    | add a _ h =>
      rw [show n.succ+2=n+3 by omega, Nat.pow_add,
        show 4^3=64 by decide,Nat.mul_comm _ 64,Nat.mul_assoc,Nat.add_mul_mod_self_left]
      exact ih h

def firstSeven (p : Nat → Nat) := p 0+p 1+p 2+p 3+p 4+p 5+p 6

private theorem check_three {d : Nat} (h : Digits 3 d) :
    let p := bit (2*d)
    firstSeven p ≤ 3 ∧ p 5+p 6 ≤ 1 := by
  have table : ∀ a b c : Fin 2,
      let p := bit (2*(a.val+4*b.val+16*c.val))
      firstSeven p ≤ 3 ∧ p 5+p 6 ≤ 1 := by decide +kernel
  cases h with
  | add c hc h =>
    cases h with
    | add b hb h =>
      cases h with
      | add a ha h =>
        cases h
        simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.pow_one]
          using table ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩

/-- At most k−4 of the first k inputs can be odd. An all-odd suffix
of these inputs can start no earlier than time 6. -/
theorem obstruction {n d k : Nat} (hd : Digits (n+3) d) (large : 7≤k) :
    let p := actual k (2*d) 1
    firstSeven p ≤ 3 ∧ p 5+p 6 ≤ 1 := by
  have eq (i : Nat) (hi : i<7) : actual k (2*d) 1 i = bit (2*(d%64)) i := by
    apply actual_bit 1 (by omega)
    have dvd := Nat.pow_dvd_pow 2 (show i+1≤7 by omega)
    rw [← Nat.mod_mod_of_dvd (2*d) dvd,← Nat.mod_mod_of_dvd (2*(d%64)) dvd]
    rw [show 2^7=2*64 by decide, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  dsimp only [firstSeven]
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
  exact check_three (low_three hd)

end SmallMachineLongOdd
