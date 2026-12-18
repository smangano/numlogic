import SmallMachineReturns

/-!
# Positive loops can lie outside the component of zero at infinitely many widths

Two sets of 16 and 24 residues respectively are closed under taking legal
predecessors. Each contains a positive five-pair loop and excludes zero.
All rows and each modulus are affine functions of one parameter.
-/

namespace SmallMachineIsolated
open SmallMachineReturns SmallMachinePairCarry SmallMachineFiveArithmetic

variable {Q x y a m d : Nat}

private theorem odd_eval (ho : x%2=1) : rule false x = (3*x+1)/2 := by
  have h := shortcut (x/2)
  rw [show 2*(x/2)+1 = x by omega] at h
  omega

private theorem reduce_lt {z : Nat} (lt : z < 2*Q) :
    z%Q = z ∨ z%Q+Q = z := by
  by_cases h : z < Q
  · exact .inl (Nat.mod_eq_of_lt h)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    right; omega

private theorem incoming (lt : x<Q) (bit : a<2) (ev : Q%2=0)
    (guard : a≠0 ∨ delta Q x=false) (eq : nextLow Q x a=m) :
    x=2*m ∨ x+Q=2*m ∨ 3*x+1=2*m ∨ 3*x+1+Q=2*m ∨ 3*x+1=2*m+Q := by
  rw [nextLow] at eq
  simp [delta] at guard
  rcases Nat.mod_two_eq_zero_or_one x with hx|hx
  · rw [rule,if_pos hx,Nat.mod_eq_of_lt] at eq
    · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
        simp only [Nat.mul_zero,Nat.mul_one] at eq <;> omega
    · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> simp <;> omega
  · rw [odd_eval hx] at eq
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · rw [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)] at eq
      omega
    · rw [Nat.mul_one] at eq
      have h := reduce_lt (Q:=Q) (z:=(3*x+1)/2+Q/2) (by omega)
      omega

private theorem outgoing (lt : m<Q) (eq : nextLow Q m 0=y) :
    m=2*y ∨ 3*m+1=2*y ∨ 3*m+1=2*y+2*Q := by
  rw [nextLow,Nat.mul_zero,Nat.add_zero] at eq
  rcases Nat.mod_two_eq_zero_or_one m with hm|hm
  · rw [rule,if_pos hm,Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · rw [odd_eval hm] at eq
    have h := reduce_lt (Q:=Q) (z:=(3*m+1)/2) (by omega)
    omega

def modulus (d : Nat) := 1024+95580*d

def root (d : Nat) := 295+27216*d

def region (d x : Nat) : Prop :=
  x=156+13284*d ∨ x=243+22032*d ∨ x=295+27216*d ∨ x=393+36288*d ∨
  x=548+49572*d ∨ x=549+49572*d ∨ x=624+53136*d ∨ x=665+61236*d ∨
  x=667+62148*d ∨ x=730+66096*d ∨ x=734+68148*d ∨ x=865+80244*d ∨
  x=886+81648*d ∨ x=927+86436*d ∨ x=972+88128*d ∨ x=978+90864*d

set_option maxHeartbeats 5000000 in
private theorem preimage (lt : x<modulus d) (mid : m<modulus d)
    (i : x=2*m ∨ x+modulus d=2*m ∨ 3*x+1=2*m ∨ 3*x+1+modulus d=2*m ∨ 3*x+1=2*m+modulus d)
    (o : m=2*y ∨ 3*m+1=2*y ∨ 3*m+1=2*y+2*modulus d) (hy : region d y) :
    region d x := by
  unfold modulus at *
  unfold region at *
  rcases hy with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst y <;> omega

theorem closed {w : Int} (path : Path (modulus d) x y w) (hy : region d y) :
    region d x := by
  induction path with
  | nil => exact hy
  | append _ _ a b => exact a (b hy)
  | @edge z a lt bit guard =>
    have h := Nat.mod_lt (rule false z + modulus d/2*a) (show 0<modulus d by omega)
    exact preimage lt h (incoming lt bit (by unfold modulus; omega) guard rfl)
        (outgoing h rfl) hy

theorem inaccessible (d : Nat) (w : Int) :
    ¬ Path (modulus d) 0 (root d) w := by
  intro p
  have h := closed p (Or.inr (Or.inr (Or.inl rfl)))
  unfold region at h
  omega

/-- The five controls 01010 give the pairs 11,10,11,00,10. -/
theorem positive (d : Nat) : Path (modulus d) (root d) (root d) 1 := by
  unfold modulus root
  have e₁ : Path (1024+95580*d) (295+27216*d) (665+61236*d) 1 := by
    apply edge (a:=0) (m:=443+40824*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₂ : Path (1024+95580*d) (665+61236*d) (243+22032*d) 0 := by
    apply edge (a:=1) (m:=486+44064*d) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,odd_eval (by omega),Nat.mul_one,
          show (3*(665+61236*d)+1)/2 + (1024+95580*d)/2 = 486+44064*d+(1024+95580*d) by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₃ : Path (1024+95580*d) (243+22032*d) (548+49572*d) 1 := by
    apply edge (a:=0) (m:=365+33048*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₄ : Path (1024+95580*d) (548+49572*d) (393+36288*d) (-1) := by
    apply edge (a:=1) (m:=786+72576*d) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₅ : Path (1024+95580*d) (393+36288*d) (295+27216*d) 0 := by
    apply edge (a:=0) (m:=590+54432*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  exact (((e₁.append e₂).append e₃).append e₄).append e₅

set_option exponentiation.threshold 3200 in
theorem shape (j : Nat) : ∃ d, 2^(10+3132*j) = modulus d := by
  have hm : (2:Nat)^3132%23895=1 := by decide +kernel
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨d,hd⟩ := ih
    let a := 2^3132/23895
    have h : 2^3132 = 1+23895*a := by
      have e := Nat.mod_add_div (2^3132) 23895
      rw [hm] at e
      exact e.symm
    refine ⟨d*2^3132+256*a,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,hd]
    unfold modulus
    rw [Nat.add_mul, Nat.mul_add 95580, Nat.mul_assoc 95580]
    omega

/-- For an unbounded arithmetic progression of switch positions there
is a positive loop with no path from residue zero to that loop. -/
theorem isolated (j : Nat) :
    let Q := 2^(10+3132*j)
    ∃ y<Q, Path Q y y 1 ∧ ∀ w : Int, ¬ Path Q 0 y w := by
  obtain ⟨d,hd⟩ := shape j
  dsimp only
  rw [hd]
  exact ⟨root d,by unfold root modulus; omega,positive d,inaccessible d⟩


/-! Even among switch positions 5 modulo 10, a positive loop
need not be reachable. Keep the controls and change the parity word. -/
namespace Odd

def modulus (d : Nat) := 41828+95580*d

def root (d : Nat) := 11915+27216*d

def region (d x : Nat) : Prop :=
  x=5295+12096*d ∨ x=5832+13284*d ∨ x=7239+16524*d ∨ x=9651+22032*d ∨
  x=11915+27216*d ∨ x=15886+36288*d ∨ x=20943+47856*d ∨ x=21002+47988*d ∨
  x=21180+48384*d ∨ x=21181+48384*d ∨ x=21716+49572*d ∨ x=21718+49572*d ∨
  x=21807+49824*d ∨ x=22879+52272*d ∨ x=23328+53136*d ∨ x=23594+53892*d ∨
  x=26810+61236*d ∨ x=28002+63984*d ∨ x=28954+66096*d ∨ x=28956+66096*d ∨
  x=29829+68148*d ∨ x=31458+71856*d ∨ x=35746+81648*d ∨ x=38604+88128*d

set_option maxHeartbeats 10000000 in
private theorem preimage (lt : x<modulus d) (mid : m<modulus d)
    (i : x=2*m ∨ x+modulus d=2*m ∨ 3*x+1=2*m ∨ 3*x+1+modulus d=2*m ∨ 3*x+1=2*m+modulus d)
    (o : m=2*y ∨ 3*m+1=2*y ∨ 3*m+1=2*y+2*modulus d) (hy : region d y) :
    region d x := by
  unfold modulus at *
  unfold region at *
  rcases hy with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst y <;> omega

theorem closed {w : Int} (path : Path (modulus d) x y w) (hy : region d y) :
    region d x := by
  induction path with
  | nil => exact hy
  | append _ _ a b => exact a (b hy)
  | @edge z a lt bit guard =>
    have h := Nat.mod_lt (rule false z + modulus d/2*a) (show 0<modulus d by omega)
    exact preimage lt h (incoming lt bit (by unfold modulus; omega) guard rfl)
        (outgoing h rfl) hy

theorem inaccessible (d : Nat) (w : Int) :
    ¬ Path (modulus d) 0 (root d) w := by
  intro p
  have h := closed p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  unfold region at h
  omega

/-- Controls 01010 now give pairs 11,01,11,00,01. -/
theorem positive (d : Nat) : Path (modulus d) (root d) (root d) 1 := by
  unfold modulus root
  have e₁ : Path (41828+95580*d) (11915+27216*d) (26810+61236*d) 1 := by
    apply edge (a:=0) (m:=17873+40824*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₂ : Path (41828+95580*d) (26810+61236*d) (9651+22032*d) 0 := by
    apply edge (a:=1) (m:=34319+78408*d) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,
          show (3*(34319+78408*d)+1)/2 = 9651+22032*d+(41828+95580*d) by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · unfold weight; omega
  have e₃ : Path (41828+95580*d) (9651+22032*d) (21716+49572*d) 1 := by
    apply edge (a:=0) (m:=14477+33048*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₄ : Path (41828+95580*d) (21716+49572*d) (15886+36288*d) (-1) := by
    apply edge (a:=1) (m:=31772+72576*d) (by omega) (by decide) (Or.inl (by decide))
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  have e₅ : Path (41828+95580*d) (15886+36288*d) (11915+27216*d) 0 := by
    apply edge (a:=0) (m:=7943+18144*d) (by omega) (by decide)
    · right; simp [delta]; omega
    · rw [nextLow,rule,if_pos (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [nextLow,odd_eval (by omega),Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
      omega
    · unfold weight; omega
  exact (((e₁.append e₂).append e₃).append e₄).append e₅

set_option exponentiation.threshold 3200 in
theorem shape (j : Nat) : ∃ d, 2^(1355+3132*j) = modulus d := by
  have hm : (2:Nat)^3132%23895=1 := by decide +kernel
  induction j with
  | zero =>
    refine ⟨2^1355/95580,?_⟩
    have h : (2:Nat)^1355%95580=41828 := by decide +kernel
    have e := Nat.mod_add_div (2^1355) 95580
    rw [h] at e
    exact e.symm
  | succ j ih =>
    obtain ⟨d,hd⟩ := ih
    let a := 2^3132/23895
    have h : 2^3132 = 1+23895*a := by
      have e := Nat.mod_add_div (2^3132) 23895
      rw [hm] at e
      exact e.symm
    refine ⟨d*2^3132+10457*a,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,hd]
    unfold modulus
    rw [Nat.add_mul, Nat.mul_add 95580, Nat.mul_assoc 95580]
    omega

theorem isolated (j : Nat) :
    let Q := 2^(1355+3132*j)
    ∃ y<Q, Path Q y y 1 ∧ ∀ w : Int, ¬ Path Q 0 y w := by
  obtain ⟨d,hd⟩ := shape j
  dsimp only
  rw [hd]
  exact ⟨root d,by unfold root modulus; omega,positive d,inaccessible d⟩

theorem five_mod_ten (j : Nat) :
    let Q := 2^(5+10*(135+1566*j))
    ∃ y<Q, Path Q y y 1 ∧ ∀ w : Int, ¬ Path Q 0 y w := by
  rw [show 5+10*(135+1566*j)=1355+3132*(5*j) by omega]
  exact isolated (5*j)

end Odd
end SmallMachineIsolated
