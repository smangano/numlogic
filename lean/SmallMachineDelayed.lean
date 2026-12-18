import SmallMachineProgram

/-!
# Exact forward update for both delayed parities

At width k keep h, the result of k ordinary shortcut ticks from
the current vertex, and s, the number of odd inputs in those ticks.
After a wire and a wrap, the last new parity and the updated h and s
are obtained from one affine correction and a single ordinary tick.
The identity is written with the wrap term on the left.
-/
namespace SmallMachineDelayed
open SmallMachineFiveArithmetic SmallMachinePairCarry SmallMachineProgram

def finish (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => finish (rule false x) n

def ones (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x%2 + ones (rule false x) n

theorem last (x n : Nat) :
    finish x (n+1)=rule false (finish x n) ∧
    ones x (n+1)=ones x n+finish x n%2 ∧ bit x n=finish x n%2 := by
  induction n generalizing x with
  | zero => simp [finish,ones,bit]
  | succ n ih =>
    obtain ⟨f,g,h⟩ := ih (rule false x)
    refine ⟨f,?_,h⟩
    change x%2+ones (rule false x) (n+1)=
      x%2+ones (rule false x) n+finish (rule false x) n%2
    rw [g,Nat.add_assoc]

private theorem shift (x z : Nat) :
    rule false (x+2*z)=rule false x+3^(x%2)*z := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [rule,if_pos (by omega),rule,if_pos e,e]; simp; omega
  · have h := shortcut (x/2+z)
    have j := shortcut (x/2)
    rw [show 2*(x/2+z)+1=x+2*z by omega] at h
    rw [show 2*(x/2)+1=x by omega] at j
    rw [h,j,e]; omega

theorem transport (x z k : Nat) :
    ones (x+2^k*z) k=ones x k ∧
    finish (x+2^k*z) k=finish x k+3^(ones x k)*z := by
  induction k generalizing x z with
  | zero => simp [finish,ones]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    have e : (x+2*(2^k*z))%2=x%2 := by omega
    obtain ⟨a,b⟩ := ih (rule false x) (3^(x%2)*z)
    simp only [ones,finish,e,shift,Nat.mul_left_comm (3^(x%2)) (2^k),a,b,Nat.pow_add]
    rw [Nat.mul_assoc,Nat.mul_left_comm]; exact ⟨trivial,rfl⟩

def wraps (x a t : Nat) := (rule false x+2^t*a)/2^(t+1)

/-- Width t+1. The intermediate v on the next row satisfies
v + 3^(s−p) · 2c = h + 3^(s−p) · a. In particular this includes
a negative correction when 2c exceeds the control. -/
theorem update (x a t : Nat) :
    let y := nextLow (2^(t+1)) x a
    let s := ones x (t+1)
    let v := finish y t
    let p := x%2
    v+3^(s-p)*(2*wraps x a t)=finish x (t+1)+3^(s-p)*a ∧
    bit y t=v%2 ∧ finish y (t+1)=rule false v ∧ ones y (t+1)=s-p+v%2 := by
  dsimp only
  let y := nextLow (2^(t+1)) x a
  have h : y+2^t*(2*wraps x a t) = rule false x+2^t*a := by
    unfold y nextLow wraps
    rw [show 2^(t+1)/2=2^t by rw [Nat.pow_succ',Nat.mul_div_cancel_left _ (by decide)],
      ← Nat.mul_assoc,← Nat.pow_succ,Nat.mod_add_div]
  obtain ⟨u,b⟩ := transport y (2*wraps x a t) t
  obtain ⟨u',b'⟩ := transport (rule false x) a t
  rw [h,u'] at u
  rw [h,b',← u] at b
  obtain ⟨f,g,j⟩ := last y t
  rw [ones,finish,Nat.add_sub_cancel_left]
  exact ⟨b.symm,j,f,by rw [← u] at g; exact g⟩

end SmallMachineDelayed
