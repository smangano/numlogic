import Std

/-!
# A finite cutoff for zero columns, independent of the width

The lookahead, divided by the ratio C of modulus to window power,
obeys 4g' = g + 3^s a with a in {0,1}. Once it is small, one
explicit power of four forces it out of that interval.
-/
namespace SmallMachineSilent

def Run (M : Nat) : Nat → Nat → Nat → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ z a, a≤1 ∧ 4*z=x+3*M*a ∧ Run M n z y

variable {M n x y : Nat}

theorem split (a b : Nat) (r : Run M (a+b) x y) :
    ∃ z, Run M a x z ∧ Run M b z y := by
  induction a generalizing x with
  | zero => exact ⟨x,rfl,by simpa using r⟩
  | succ a ih =>
    rw [Nat.succ_add,Run] at r
    obtain ⟨z,t,u,e,p⟩ := r
    obtain ⟨w,c,d⟩ := ih p
    exact ⟨w,⟨z,t,u,e,c⟩,d⟩

theorem bounds (r : Run M n x y) :
    (∃ a, 4^n*y=x+3*M*a) ∧ 4^n*y+M ≤ x+4^n*M := by
  induction n generalizing x with
  | zero => change x=y at r; subst x; exact ⟨⟨0,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨z,t,u,e,p⟩ := r
    obtain ⟨⟨a,l⟩,b⟩ := ih p
    have v := Nat.mul_le_mul_left (3*M) u
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 4 (4^n)]
    exact ⟨⟨t+4*a,by rw [l]; grind⟩,by omega⟩

theorem unit (r : Run M n x y) (h : x%3≠0) : y%3≠0 := by
  obtain ⟨a,e⟩ := (bounds r).1
  rw [Nat.mul_assoc] at e
  have t := congrArg (·%3) e
  dsimp only at t
  intro g
  rw [Nat.mul_mod,g,Nat.mul_zero] at t
  omega

/-- One third of the order already detects that a unit cannot repeat. -/
theorem lift (j : Nat) : ∃ u : Nat,
    4^(3^j)=1+3^(j+1)*u ∧ u%3=1 := by
  induction j with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,l,h⟩ := ih
    let b := 3^j*u
    refine ⟨u*(1+3*b+3*b*b),?_,?_⟩
    · rw [Nat.pow_succ 3 j,Nat.pow_mul,l,Nat.pow_succ 3 j,
          Nat.pow_succ 3 (j+1),Nat.pow_succ 3 j]
      change (1+3^j*3*u)^3=_
      unfold b
      grind
    · rw [Nat.mul_mod,h]
      rw [Nat.mul_assoc 3 b b]
      omega

theorem no_repeat (j : Nat) (r : Run (3^(j+1)) (3^j) x y)
    (h : x%3≠0) (b : x≤3^(j+1)) : False := by
  let m := 3^(j+1)
  obtain ⟨u,l,h3⟩ := lift j
  obtain ⟨⟨a,e⟩,g⟩ := bounds r
  have v := unit r h
  have z : y≤m := by
    have q : 0<4^(3^j) := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_left _ q
    unfold m
    omega
  rw [l,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm 3, Nat.mul_assoc] at e
  have rem := congrArg (·%m) e
  change (y+m*(u*y))%m=(x+m*(3*a))%m at rem
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at rem
  have md : m%3=0 := by unfold m; rw [Nat.pow_succ]; omega
  have xx : x<m := by change x≤m at b; omega
  have yy : y<m := by omega
  rw [Nat.mod_eq_of_lt yy,Nat.mod_eq_of_lt xx] at rem
  rw [rem,Nat.add_right_inj] at e
  have p := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) e
  have t := congrArg (·%3) p
  dsimp only at t
  rw [Nat.mul_mod,h3,Nat.one_mul] at t
  omega

theorem limit (j : Nat) (r : Run (3^(j+1)) (j+4+3^j) x y)
    (h : x%3≠0) (b : x≤3^(j+2)+6) : False := by
  obtain ⟨z,a,c⟩ := split _ _ r
  apply no_repeat j c (unit a h)
  have g := (bounds a).2
  have p : 3^(j+2)+6 < 4^(j+4) := by
    clear g a c b r
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+2=j+2+1 by omega,show j+1+4=j+4+1 by omega,Nat.pow_succ 3 (j+2),Nat.pow_succ 4 (j+4)]
      omega
  apply Nat.le_of_not_gt
  intro e
  have t := Nat.mul_le_mul_left (4^(j+4)) (show 3^(j+1)+1 ≤ z by omega)
  rw [Nat.mul_add, Nat.mul_one] at t
  have u := Nat.le_trans t (Nat.le_trans (Nat.le_add_right _ _) g)
  rw [Nat.add_comm (4^(j+4)*_) _] at u
  have w := Nat.le_of_add_le_add_right u
  omega
end SmallMachineSilent
