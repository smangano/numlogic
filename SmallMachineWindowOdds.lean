import SmallMachineApproach

/-!
# Odd ticks in a window ending at the four-tick loop

Regardless of the starting residue, the last r pairs before reaching
the target at switch k = 2r+1 must contain a growing number of odd
ticks. We bound each run of all-even pairs in terms of the number of
odd ticks still to come.
-/

namespace SmallMachineWindowOdds
open SmallMachineApproach SmallMachinePairCarry SmallMachineFiveArithmetic
open SmallMachineTail SmallMachineZero

variable {Q x y z n u g r t : Nat}

private theorem zero_pair {a : Nat} (even : Q%2=0) (lt : x<Q) (bit : a<2)
    (zero : x%2 + (nextLow Q x a)%2 = 0) :
    4*nextLow Q (nextLow Q x a) 0 = x+Q*a := by
  have hx : x%2=0 := by omega
  have hm : (nextLow Q x a)%2=0 := by omega
  rw [nextLow,rule,if_pos hm,Nat.mul_zero,Nat.add_zero]
  have h : nextLow Q x a < Q := Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt (by omega)]
  have he : 2*nextLow Q x a = x+Q*a := by
    rw [nextLow,rule,if_pos hx]
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  omega

/-- Accumulate the controls of an all-even run, starting with the
least significant base-four digit. -/
private theorem accumulate {w X i : Nat} (even : Q%2=0)
    (run : Walk Q x y g u) (zero : u=0)
    (eq : 4^i*x=w+Q*X) (sp : Sparse i X) :
    ∃ Z, 4^(i+g)*y=w+Q*Z ∧ Sparse (i+g) Z := by
  induction run generalizing i X with
  | nil => exact ⟨_,eq,sp⟩
  | @cons x a y t u lt bit _ rest ih =>
    have pair := zero_pair (a:=a) even lt bit (by omega)
    rw [show i+(t+1)=i+1+t by omega]
    apply ih (by omega) _ (sp.extend bit)
    rw [Nat.pow_succ,Nat.mul_assoc,pair,Nat.mul_add,eq]
    grind

private theorem initial_run (walk : Walk Q x y n u) :
    ∃ z g t, n=g+t ∧ Walk Q x z g 0 ∧ Walk Q z y t u ∧
      (t=0 ∨ ∃ w m v, t=m+1 ∧ v<u ∧ Walk Q w y m v) := by
  induction walk with
  | nil x => exact ⟨x,0,0,rfl,.nil x,.nil x,.inl rfl⟩
  | @cons x a y t u lt bit guard rest ih =>
    by_cases h : x%2 + (nextLow Q x a)%2 = 0
    · obtain ⟨z,g,l,hl,pre,tail,after⟩ := ih
      rw [h,Nat.zero_add]
      refine ⟨z,g+1,l,by omega,?_,tail,after⟩
      have e := Walk.cons lt bit guard pre
      rw [h] at e
      exact e
    · exact ⟨x,0,t+1,by omega,.nil x,.cons lt bit guard rest,
        .inr ⟨_,t,u,rfl,by omega,rest⟩⟩

theorem run_bound (target : 11*y+19=3*(2*4^r)) (lt : x < 2*4^r)
    (run : Walk (2*4^r) x z g 0) (tail : Walk (2*4^r) z y t u) (size : g+t ≤ r) :
    g ≤ 3+4*3^(u-1) := by
  let Q := 2*4^r
  let D := 11*3^u
  have pos : 0<Q := by dsimp [Q]; omega
  have even : Q%2=0 := by dsimp [Q]; omega
  obtain ⟨X,eq,sp⟩ := accumulate (w:=x) (i:=0) (X:=0) even run rfl
    (by simp) ⟨by decide,by simp⟩
  rw [Nat.zero_add] at eq sp
  obtain ⟨c,h,hc,nz,small⟩ := path_constant target even tail
  have sum : Q*(4^g*c) = Q*(D*X) + (D*x+4^g*h) := by
    rw [Nat.mul_left_comm Q, hc]
    grind
  have le : D*X ≤ 4^g*c := Nat.le_of_mul_le_mul_left
    (show Q*(D*X) ≤ Q*(4^g*c) by omega) pos
  let K := 4^g*c-D*X
  have k_eq : D*X+K=4^g*c := Nat.add_sub_of_le le
  have q_eq : Q*K = D*x+4^g*h := by
    rw [← k_eq,Nat.mul_add] at sum
    omega
  have knz : K%11≠0 := by
    intro hz
    have prod : (4^g*h)%11=0 := by
      have q0 : (Q*K)%11=0 := by rw [Nat.mul_mod,hz]; simp
      rw [q_eq,show D*x=11*(3^u*x) by rw [Nat.mul_assoc], Nat.add_comm,
          Nat.add_mul_mod_self_left] at q0
      exact q0
    suffices ∀ a : Nat, (4^a*h)%11≠0 from this g prod
    intro a
    induction a with
    | zero => simpa using nz
    | succ a ih =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod]
      have := Nat.mod_lt (4^a*h) (show 0<11 by decide)
      omega
  have height : 3*K ≤ 3^u*4^4 := by
    have low : D*x ≤ Q*(11*3^u) := by
      rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_left _ (by omega)
    have high : 4^g*h ≤ Q*(12*3^u) := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ small)
      have ub := Nat.mul_le_mul_left (24*3^u) (Nat.pow_le_pow_right (n:=4) (by decide) size)
      rw [Nat.pow_add] at ub
      dsimp [Q]
      grind
    have kbound : K ≤ 23*3^u := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [q_eq,show 23*3^u=11*3^u+12*3^u by omega,Nat.mul_add]
      exact Nat.add_le_add low high
    rw [show 4^4=256 by decide]
    omega
  have := sparse_limit sp (show 4^g ∣ 11*3^u*X+K from ⟨c,k_eq⟩) knz height
  omega

/-- A window ending at the target, from any starting residue. -/
theorem window (target : 11*y+19=3*(2*4^r))
    (walk : Walk (2*4^r) x y n u) (size : n ≤ r) :
    n ≤ 4*u+5+2*3^u := by
  induction u using Nat.strongRecOn generalizing x n with
  | ind u ih =>
    by_cases trivial : n=0
    · omega
    have lt : x<2*4^r := by cases walk with
      | nil => contradiction
      | cons h _ _ _ => exact h
    obtain ⟨z,g,t,hn,pre,tail,last⟩ := initial_run walk
    have bound := run_bound target lt pre tail (by omega)
    rcases last with h | ⟨w,m,v,ht,hv,rest⟩
    · cases u with
      | zero => simp at bound ⊢; omega
      | succ u =>
        rw [Nat.pow_succ]
        simp only [Nat.succ_sub_one] at bound
        omega
    · have rem := ih v hv rest (by omega)
      have pow := Nat.pow_le_pow_right (n:=3) (by decide) (show v ≤ u-1 by omega)
      have shift : 3^u=3^(u-1)*3 := by
        rw [← Nat.pow_succ,show (u-1).succ=u by omega]
      omega

private theorem suffix (walk : Walk Q x y n u) (size : r ≤ n) :
    ∃ z v, v≤u ∧ Walk Q z y r v := by
  induction walk with
  | nil x => exact ⟨x,0,by omega,by rw [show r=0 by omega]; exact .nil _⟩
  | @cons x a y t u lt bit guard rest ih =>
    by_cases cut : r≤t
    · obtain ⟨z,v,h,w⟩ := ih cut
      exact ⟨z,v,by omega,w⟩
    · rw [show r=t+1 by omega]
      exact ⟨x,_,Nat.le_refl _,.cons lt bit guard rest⟩

/-- No restriction on the length n of the approach. Only the last
r pairs are counted. In particular a bounded number of odd ticks in
those pairs is impossible at unbounded widths. -/
theorem final_window {j : Nat}
    (walk : Walk (2^(5+10*j)) 0 (anchor (2^(5+10*j))) n u) :
    ∃ z v, v≤u ∧ Walk (2^(5+10*j)) z (anchor (2^(5+10*j))) (2+5*j) v ∧
      2+5*j ≤ 4*v+5+2*3^v := by
  have eq := at_anchor j
  rw [width j] at walk eq ⊢
  obtain ⟨_,hn,_⟩ := approach_bound eq walk
  obtain ⟨z,v,le,tail⟩ := suffix (r:=2+5*j) walk (by omega)
  exact ⟨z,v,le,tail,window eq tail (Nat.le_refl _)⟩

end SmallMachineWindowOdds
