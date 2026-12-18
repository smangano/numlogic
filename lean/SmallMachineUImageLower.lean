import SmallMachineUImage

/-!
# Constructing every permitted exhaustion state

A packed word with odd weight has an odd inverse under Gray encoding.
If that inverse has even weight, appending a packed one at its low end
toggles the weight and adds exactly one halving of the packed word.
-/
namespace SmallMachineU.Image
open SmallMachineRegular

variable {s x z : Nat}

theorem build (n : Nat) (f : Nat → Bool) (tail : ∀ i, n ≤ i → f i = false) :
    ∃ x : Nat, Sparse x ∧ ∀ i, x.testBit (2*i) = f i := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,fun _ => by simp,fun i => ?_⟩
    simp [tail i (by omega)]
  | succ n ih =>
    obtain ⟨y, hy, ey⟩ := ih (fun i => f (i+1)) (fun i hi => tail _ (by omega))
    have b : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
    let x := 4*y+(f 0).toNat
    have h : x/2/2 = y := by unfold x; omega
    refine ⟨x,?_,?_⟩
    · intro i
      cases i with
      | zero =>
        change x.testBit 1 = false
        rw [Nat.testBit_succ,Nat.testBit_zero,decide_eq_false_iff_not]
        unfold x; omega
      | succ i =>
        rw [show 2*(i+1)+1=2*i+1+1+1 by omega,Nat.testBit_succ,Nat.testBit_succ,h,hy]
    · intro i
      cases i with
      | zero =>
        change x.testBit 0 = _
        rw [Nat.testBit_zero]
        unfold x
        cases f 0 <;> simp <;> omega
      | succ i =>
        rw [show 2*(i+1)=2*i+1+1 by omega,Nat.testBit_succ,Nat.testBit_succ,h,ey]

private theorem packed_ext {y : Nat} (a : Sparse x) (b : Sparse y)
    (eq : ∀ i, x.testBit (2*i) = y.testBit (2*i)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · rw [show i=2*(i/2) by omega]; apply eq
  · rw [show i=2*(i/2)+1 by omega,a,b]

/-- Inverse Gray bits are suffix XORs of the target. -/
private theorem inverse (h : Shape s z) :
    ∃ x, Sparse x ∧ x%2 = 1 ∧ orbit x 2 = z := by
  obtain ⟨hw,hz,wt⟩ := h
  have tail (i : Nat) (hi : s ≤ i) : weight z i = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases a : i+1=s
      · rw [a,wt]
      have w := ih (by omega)
      have topz := (top z (2*s-2) (by omega)).2 (2*i) (by omega)
      rw [weight,w,topz]; rfl
  obtain ⟨x,hx,e⟩ := build s (fun i => !(weight z i)) (fun i hi => by simp [tail i hi])
  have ho : x%2 = 1 := by
    have a := e 0
    simpa [Nat.testBit_zero,weight] using a
  refine ⟨x,hx,ho,packed_ext hx.pair hz ?_⟩
  intro i
  rw [hx.odd_pair ho,e,e,weight]
  cases weight z i <;> cases z.testBit (2*i) <;> rfl

private theorem insert (a : Sparse x) :
    Sparse (4*x+1) ∧ ∀ i, (4*x+1).testBit (2*(i+1)) = x.testBit (2*i) := by
  have h : (4*x+1)/2/2=x := by omega
  constructor
  · intro i
    cases i with
    | zero =>
      change (4*x+1).testBit 1 = false
      rw [Nat.testBit_succ,Nat.testBit_zero,decide_eq_false_iff_not]
      omega
    | succ i =>
      rw [show 2*(i+1)+1=2*i+1+1+1 by omega,Nat.testBit_succ,Nat.testBit_succ,h,a]
  · intro i
    rw [show 2*(i+1)=2*i+1+1 by omega,Nat.testBit_succ,Nat.testBit_succ,h]

private theorem toggle (a : Sparse x) (i : Nat) :
    weight (4*x+1) (i+1) = !(weight x i) := by
  induction i with
  | zero =>
    have h : (4*x+1)%2=1 := by omega
    simp [weight,Nat.testBit_zero,h]
  | succ i ih =>
    rw [weight,ih,weight,(insert a).2]
    cases weight x i <;> cases x.testBit (2*i) <;> rfl

private theorem extra (a : Sparse x) (o : x%2 = 1) :
    orbit (4*x+1) 4 = orbit x 2 := by
  obtain ⟨b,e⟩ := insert a
  have h : (4*x+1)%2=1 := by omega
  have c := b.odd_pair h
  have k : orbit (4*x+1) 2 % 2 = 0 := by
    have l := c 0
    rw [e, Nat.mul_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,o,h] at l
    simp at l
    omega
  rw [show 4=2+2 by rfl,orbit_add]
  apply packed_ext b.pair.pair a.pair
  intro i
  rw [b.pair.even_pair k,c,e,e,a.odd_pair o]

/-- Construct n+1 packed odd steps. The last inverse needs no weight adjustment. -/
private theorem repeat_inverse (n : Nat) (h : Shape s z) :
    ∃ x q, Sparse x ∧ 0 < x ∧ orbit x (2*q) = z ∧
      q ≤ 2*n+1 ∧ width x + 2*(n+1) = width z + 2*q := by
  induction n generalizing z s with
  | zero =>
    obtain ⟨x,a,o,e⟩ := inverse h
    have d := width_even (positive (show 0 < x by omega)) a.even_next
    rw [width_odd o,show U (U x) = z from e] at d
    exact ⟨x,1,a,by omega,e,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨x,a,o,e⟩ := inverse h
    have d := width_even (positive (show 0 < x by omega)) a.even_next
    rw [width_odd o,show U (U x) = z from e] at d
    have hw := h.1
    cases w : weight x s with
    | true =>
      obtain ⟨y,q,b,p,r,t,u⟩ := ih (z:=x) (s:=s) ⟨by omega,a,w⟩
      refine ⟨y,q+1,b,p,?_,by omega,by omega⟩
      rw [Nat.mul_succ,orbit_add,r,e]
    | false =>
      have hw' : width (4*x+1) = width x + 2 := by
        rw [width,if_neg (by omega),width.eq_1 ((4*x+1)/2),if_neg (by omega),
          show (4*x+1)/2/2=x by omega]
      have w' : weight (4*x+1) (s+1) = true := by rw [toggle a,w]; rfl
      obtain ⟨y,q,b,p,r,t,u⟩ :=
        ih (z:=4*x+1) (s:=s+1) ⟨by omega,(insert a).1,w'⟩
      refine ⟨y,q+2,b,p,?_,by omega,by omega⟩
      rw [show 2*(q+2)=2*q+4 by omega,orbit_add,r,extra a o,e]

/-- Every permitted output has a witness of width at most 4s−3. -/
theorem lower_packed (h : Shape s z) :
    ∃ x q, 0 < x ∧ Sparse x ∧ width x + 1 = 2*q ∧ q ≤ 2*s-1 ∧
      orbit x (2*q) = z ∧ ones x (2*q) = s := by
  have hw := h.1
  obtain ⟨x,q,a,p,r,t,u⟩ := repeat_inverse (s-1) h
  have len : width x + 1 = 2*q := by omega
  have c := clock p (2*q)
  rw [r] at c
  exact ⟨x,q,p,a,len,by omega,r,by omega⟩

theorem lower_short (h : Shape s z) :
    ∃ x, 0 < x ∧ width x ≤ 4*s-3 ∧ ones x (width x) = s ∧ orbit x (width x) = 2*z := by
  have hw := h.1
  obtain ⟨x,q,p,a,len,t,r,_⟩ := lower_packed h
  have odd : orbit x (width x) % 2 = 0 := by
    have b (m : Nat) : Sparse (orbit x (2*m)) := by
      induction m with
      | zero => exact a
      | succ i ih => rw [Nat.mul_succ,orbit_add]; exact ih.pair
    rw [show width x = 2*(q-1)+1 by omega,orbit]
    exact (b _).even_next
  have c := clock p (width x)
  have d := width_even (orbit_pos p (width x)) odd
  have f : U (orbit x (width x)) = z := by
    rw [← len,orbit] at r
    exact r
  rw [f] at d
  rw [even_U odd] at f
  exact ⟨x,p,by omega,by omega,by omega⟩

theorem lower (h : Shape s z) : Reached s (2*z) := by
  obtain ⟨x,p,_,c,e⟩ := lower_short h
  exact ⟨x,p,c,e⟩

end SmallMachineU.Image
