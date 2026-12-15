import SmallMachineReturnFork

/-!
# An odd ordinary endpoint forces a large enough entrance

The first lemma controls the size of the entrance at a positive wire.
There is one odd first input, it either has odd successor or follows an
odd input, and all other first inputs are even. The odd endpoint then
cannot come entirely from the accumulated ordinary constants.

The remaining lemmas multiply the pair bounds to give the control
tradeoff. Identifying these hypotheses at each rotation of an A/B
cycle is a separate argument in the accompanying note.
-/
namespace SmallMachineInjection
open SmallMachineReturnFork SmallMachineDelayed SmallMachineProgram SmallMachineFiveArithmetic

variable {u n i : Nat}

private theorem skip (x i j : Nat) : bit (finish x i) j=bit x (i+j) := by
  induction i generalizing x with
  | zero => simp [finish]
  | succ i ih => rw [finish,ih,Nat.succ_add,bit]

private theorem glue (x i j : Nat) :
    finish x (i+j)=finish (finish x i) j ∧
    ones x (i+j)=ones x i + ones (finish x i) j := by
  induction i generalizing x with
  | zero => simp [finish,ones]
  | succ i ih =>
    obtain ⟨e,h⟩ := ih (rule false x)
    rw [Nat.succ_add,finish,ones,finish,ones,e,h,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

private theorem regular (u n : Nat) (e : ∀ j<n, bit u (2*j)=0) :
    4^n*finish u (2*n)+2*3^ones u (2*n) ≤ 3^ones u (2*n)*u+2*4^n ∧
    ones u (2*n) ≤ n ∧
    (finish u (2*n)%3=2 ∨
      (ones u (2*n)=0 ∧ 4^n*finish u (2*n)=u ∧ u%3≠2)) := by
  induction n generalizing u with
  | zero =>
    simp [ones,finish]
    omega
  | succ n ih =>
    have p : u%2=0 := e 0 (by omega)
    have a : rule false u=u/2 := by rw [rule,if_pos p]
    let y := rule false (rule false u)
    have t (j : Nat) (l : j<n) : bit y (2*j)=0 := by
      have h := e (j+1) (by omega)
      rwa [show 2*(j+1)=2*j+1+1 by omega,bit,bit] at h
    obtain ⟨b,c,d⟩ := ih _ t
    rw [show 2*(n+1)=2*n+1+1 by omega,finish,finish,ones,ones,p,Nat.zero_add,Nat.pow_succ']
    change 4*4^n*finish y (2*n)+_≤_ ∧ _ ∧ _
    rcases Nat.mod_two_eq_zero_or_one (rule false u) with q|q
    · have r : 4*y=u := by unfold y; rw [rule,if_pos q]; omega
      rw [q,Nat.zero_add,Nat.mul_assoc]
      rw [show rule false (rule false u)=y from rfl]
      have g := congrArg (3^ones y (2*n) * ·) r
      dsimp only at g
      rw [Nat.mul_left_comm] at g
      refine ⟨by omega,by omega,?_⟩
      rcases d with o|⟨f,h,l⟩
      · exact .inl o
      · right; rw [h,r]; omega
    · have r : 4*y=3*u+2 := by change 4*T (rule false u)=_; rw [odd_rule q]; omega
      rw [q,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
      rw [show rule false (rule false u)=y from rfl]
      have g := congrArg (3^ones y (2*n) * ·) r
      dsimp only at g
      rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm _ 3] at g
      rw [Nat.mul_assoc 3 _ u]
      exact ⟨by omega,by omega, .inl (d.resolve_right (by omega))⟩

private theorem marker (a : u%2=1) (good : rule false u%2=1 ∨ u%3=2)
    (post : ∀ j<n, bit (rule false (rule false u)) (2*j)=0)
    (odd : finish (rule false (rule false u)) (2*n)%2=1) :
    let R := 3^(1+rule false u%2+ones (rule false (rule false u)) (2*n))
    12*4^n + 32*R ≤ 16*(R*u) := by
  let y := rule false (rule false u)
  have first : rule false u=(3*u+1)/2 := odd_rule a
  cases n with
  | zero =>
    simp only [Nat.pow_zero,ones,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (rule false u) with h|h <;> rw [h] <;>
      simp only [Nat.add_zero,show (3:Nat)^(1+1)=9 by rfl,Nat.pow_one] <;> omega
  | succ n =>
    let t := ones y (2*(n+1))
    let f := finish y (2*(n+1))
    obtain ⟨b,c,d⟩ := regular _ _ post
    change 4^(n+1)*f+2*3^t ≤ 3^t*y+2*4^(n+1) at b
    change t ≤ _ at c
    change f%3=2 ∨ (t=0 ∧ 4^(n+1)*f=y ∧ y%3≠2) at d
    change f%2=1 at odd
    have z : 4*3^t≤3*4^(n+1) := by
      have p := Nat.pow_le_pow_right (by decide : 0<3) c
      have q : 3^n≤4^n := Nat.pow_le_pow_left (by decide) n
      rw [Nat.pow_succ'] at p
      rw [Nat.pow_succ']
      omega
    have big (h : f%3=2) : 5*4^(n+1)≤4^(n+1)*f := by
      rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ (by omega)
    change 12*4^(n+1)+32*3^(1+rule false u%2+t)≤16*(3^(1+rule false u%2+t)*u)
    rw [Nat.pow_add 3 _ t,Nat.mul_assoc (3^(1+_))]
    rcases Nat.mod_two_eq_zero_or_one (rule false u) with h|h
    · have g : 4*y=3*u+1 := by unfold y; rw [rule,if_pos h]; omega
      have e := congrArg (3^t * ·) g
      dsimp only at e
      rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_one] at e
      rw [h]; simp only [Nat.add_zero,Nat.pow_one]
      rcases d with l|⟨j,r,_⟩
      · have := big l; omega
      · rw [j,Nat.pow_zero]
        have i := Nat.mul_le_mul_left (4^(n+1)) (show 1≤f by omega)
        rw [Nat.mul_one] at i
        have : 4≤4^(n+1) := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤n+1 by omega)
        omega
    · have g : 4*y=9*u+5 := by change 4*T (rule false u)=_; rw [odd_rule h]; omega
      have e := congrArg (3^t * ·) g
      dsimp only at e
      rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm _ 9] at e
      have := big (d.resolve_right (by omega))
      rw [h,show (3:Nat)^(1+1)=9 by rfl]
      omega

/-- If the parity word has only one odd first tick, adjacent to
another odd tick, an odd endpoint cannot be created by the accumulated
ordinary constants. This is inequality (2) of the control tradeoff. -/
theorem entrance (pos : i<n) (mark : bit u (2*i)=1)
    (other : ∀ j<n, j≠i → bit u (2*j)=0)
    (touch : bit u (2*i+1)=1 ∨ (0<i ∧ bit u (2*i-1)=1))
    (odd : finish u (2*n)%2=1) :
    3*4^n ≤ 16*(3^ones u (2*n)*u) := by
  let a := n-i-1
  let y := finish u (2*i)
  let z := rule false (rule false y)
  let v := 1+rule false y%2+ones z (2*a)
  have m : y%2=1 := ((last u (2*i)).2.2.symm).trans mark
  have good : rule false y%2=1 ∨ y%3=2 := by
    rcases touch with f|⟨l,f⟩
    · left; rw [← skip u (2*i) 1] at f; exact f
    · right
      rw [(last u _).2.2] at f
      have g : y=T (finish u (2*i-1)) := by
        rw [← show finish u (2*i-1+1)=T (finish u (2*i-1)) from (last _ _).1,
          show 2*i-1+1=2*i by omega]
      rw [g,odd_rule f]; omega
  have w : 2*n=2*i+(2*a+1+1) := by unfold a; omega
  have post (j : Nat) (h : j<a) : bit z (2*j)=0 := by
    have g := other (i+j+1) (by unfold a at h; omega) (by omega)
    rw [show 2*(i+j+1)=2*i+(2*j+1+1) by omega,← skip,bit,bit] at g
    exact g
  have b := (regular u i (fun j h => other j (by omega) (by omega))).1
  rw [w,(glue _ _ _).1,finish,finish] at odd
  have p : 12*4^a + 32*3^v ≤ 16*(3^v*y) := marker m good post odd
  have o : ones u (2*n)=ones u (2*i)+v := by
    rw [w,(glue _ _ _).2,ones,ones,← Nat.add_assoc (finish u (2*i)%2),m]
  rw [o,Nat.pow_add,Nat.mul_comm (3^ones _ _),Nat.mul_assoc (3^v)]
  have h := Nat.mul_le_mul_left (4^i) p
  have l := Nat.mul_le_mul_left (3^v) b
  change 3^v*(4^i*y+_)≤_ at l
  rw [Nat.mul_add,Nat.mul_left_comm _ 12,Nat.mul_left_comm _ 32,
      Nat.mul_left_comm _ 16,Nat.mul_left_comm (4^i) (3^v)] at h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ 2 (4^i),Nat.mul_comm (3^v) (4^i)] at l
  rw [show n=i+(a+1) by unfold a; omega,Nat.pow_add 4,Nat.pow_succ',Nat.mul_left_comm _ 4]
  omega

/-- An upper bound from the pair equation in units of Q. The variable
c is the positive part of the signed coefficient. The last hypothesis
is the entrance lower bound whenever c is positive. -/
def PairBound (Q M x y p q c : Nat) :=
  3≤x ∧ p≤1 ∧ q≤1 ∧ c≤3^q ∧
  4*y≤3^(p+q)*x+3^q*p+2*q+c*Q ∧ (0<c → Q≤64*M*(x-2))

def boost (c : Nat) := if c=0 then 0 else 1

theorem scale {Q M x y p q c : Nat} (big : 0<M)
    (h : PairBound Q M x y p q c) :
    3^(p*q)*4*(y-2) ≤ 3^(p+q)*8^(p*q)*(65*M)^boost c*(x-2) := by
  obtain ⟨a,b,d,e,g,l⟩ := h
  have z : x-2≤M*(x-2) := Nat.le_mul_of_pos_left _ big
  by_cases v : c=0
  · subst c
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;>
      rcases (show q=0 ∨ q=1 by omega) with rfl|rfl <;>
      simp [boost] at * <;> omega
  · have f := l (by omega)
    rw [Nat.mul_assoc] at f
    have t := Nat.mul_le_mul_right Q e
    rw [boost,if_neg v,Nat.pow_one,Nat.mul_assoc _ (65*M),Nat.mul_assoc 65]
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;>
      rcases (show q=0 ∨ q=1 by omega) with rfl|rfl <;>
      simp at * <;> omega

/-- Pair bounds collected from x to y with counters for the number
of pairs, odd inputs, positive wire terms, and 11 pairs respectively. -/
inductive Segment (Q M : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (x : Nat) : Segment Q M x x 0 0 0 0
  | cons {x y z p q c n s b r : Nat} (pair : PairBound Q M x y p q c)
      (tail : Segment Q M y z n s b r) :
      Segment Q M x z (n+1) (s+(p+q)) (b+boost c) (r+p*q)

theorem product {Q M x y n s b r : Nat} (big : 0<M) (h : Segment Q M x y n s b r) :
    3^r*4^n*(y-2) ≤ 3^s*8^r*(65*M)^b*(x-2) := by
  induction h with
  | nil => simp
  | @cons x y z p q c n s b r h t ih =>
    have a := Nat.mul_le_mul_left (3^(p*q)*4) ih
    have d := Nat.mul_le_mul_left (3^s*8^r*(65*M)^b) (scale big h)
    rw [Nat.pow_add,Nat.pow_succ,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by grind)) a)
      (Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans d (Nat.le_of_eq (by grind))))

/-- Inequality (1) from the paper given the individual pair bounds,
at most one pair 11, and the lower bound at the next encounter. -/
theorem tradeoff {Q x y n s b r t : Nat} (lt : x<Q)
    (h : Segment Q (3^(s+t)) x y n s b r) (one : r≤1)
    (finishBound : Q≤64*3^(t+1)*(y-2)) :
    2^(2*n) ≤ 512*3^(s+t)*(65*3^(s+t))^b := by
  have g := product (Nat.pow_pos (by decide)) h
  let M := 3^s*(65*3^(s+t))^b
  have u : 3*(4^n*(y-2))≤8*(M*(x-2)) := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at g
      unfold M
      omega
    · simp only [Nat.pow_one] at g
      rw [Nat.mul_assoc 3,Nat.mul_comm _ 8,Nat.mul_assoc 8,Nat.mul_assoc 8] at g
      exact g
  have a := Nat.mul_le_mul_left (4^n) finishBound
  have d := Nat.mul_le_mul_left (64*3^t) u
  have e := Nat.mul_le_mul_left (512*3^(s+t)*(65*3^(s+t))^b) (show x-2≤Q by omega)
  rw [Nat.pow_succ] at a
  unfold M at d
  rw [Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<Q)
  change 4^n*Q ≤ _
  simp only [Nat.pow_add] at a d e ⊢
  exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq (by grind))
    (Nat.le_trans d (Nat.le_trans (Nat.le_of_eq (by grind)) e)))

end SmallMachineInjection
