import SmallMachineSingleFamily

/-!
# One parity word, six phases of the exact minimum time

At every width k≥5 take the same prefix 011 and fill the rest with
zeros. Each start is a one-bit extension of its predecessor. Its minimum
emptying time is unbounded even though it drops back to one or two
immediately after every long case.
-/
namespace SmallMachineSingleLift
open SmallMachineSingle SmallMachineSingleTime SmallMachineSingleFamily
open SmallMachineSingleStart SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve SmallMachineFiveArithmetic

variable {k x : Nat}

def factor : Nat → Nat
  | 0 => 1
  | 1 => 5
  | 2 => 7
  | 3 => 8
  | 4 => 4
  | _ => 2

def seed (k : Nat) := (factor (k%6)*2^k-10)/9
def time (k : Nat) := if k%3=0 then k/2+1 else 2-k%2

private theorem cases6 (j : Nat) (h : j<6) :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega

private theorem table (j : Nat) (h : j<6) :
    1≤factor j ∧ factor j≤8 ∧ (factor j*2^j)%9=1 ∧
    (2*factor ((j+1)%6)=factor j ∨ 2*factor ((j+1)%6)=factor j+9) := by
  rcases cases6 j h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem period (m : Nat) : 2^(6*m)%9=1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem equation (hk : 5≤k) : 9*seed k+10=factor (k%6)*2^k := by
  obtain ⟨b,_,e,_⟩ := table (k%6) (by omega)
  have l : 32≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have h := Nat.mul_le_mul_right (2^k) b
  rw [Nat.one_mul] at h
  have r : (factor (k%6)*2^k)%9=1 := by
    rw [show 2^k=2^(k%6+6*(k/6)) by congr 1; omega]
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_mod,period,e]
  unfold seed
  omega

theorem lift (hk : 5≤k) :
    seed (k+1)=seed k ∨ seed (k+1)=seed k+2^k := by
  have b := equation (k:=k+1) (by omega)
  rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm (factor _),
      show (k+1)%6=(k%6+1)%6 by omega] at b
  have c := equation hk
  rcases (table (k%6) (by omega)).2.2.2 with h|h
  · rw [h] at b; omega
  · rw [h,Nat.add_mul] at b; omega

theorem pattern (hk : 5≤k) :
    seed k<2^k ∧ size k (seed k)=1 ∧ seed k%8=6 ∧
    bit (seed k) 1=1 ∧ bit (seed k) 2=1 ∧
    (∀ i, 3≤i → i<k → bit (seed k) i=0) ∧ bit (seed k) k=factor (k%6)%2 := by
  have e := equation hk
  obtain ⟨n,u⟩ : ∃ n, k=n+3 := ⟨k-3,by omega⟩
  have t : 9*seed k+10=8*(2^n*factor (k%6)) := by
    rw [e,Nat.mul_comm (factor _),show 2^k=2^n*8 by rw [u,Nat.pow_add],
        Nat.mul_comm (2^n) 8,Nat.mul_assoc]
  have p := profile t
  rw [← u] at p
  have high := Nat.mul_le_mul_right (2^k) (table (k%6) (by omega)).2.1
  exact ⟨by omega,total hk p.1 p.2.1 p.2.2.1 p.2.2.2.1,p⟩

private theorem middle {Q d : Nat} (g : Q%8=0) (m : x%8=6)
    (e : 9*x+10=d*Q) (t : d=5 ∨ d=7 ∨ d=4 ∨ d=2) :
    delta Q (pair Q x (d%2))=false := by
  have mid : nextLow Q x (d%2)=x/2+Q/2*(d%2) := by
    rw [nextLow,rule,if_pos (by omega),Nat.mod_eq_of_lt]
    rcases t with rfl|rfl|rfl|rfl <;> omega
  let z := x/2+Q/2*(d%2)
  have odd : z%2=1 := by unfold z; rw [show Q/2=4*(Q/8) by omega,Nat.mul_assoc]; omega
  have a := shortcut (z/2)
  rw [show 2*(z/2)+1=z by omega] at a
  have raw : 12*rule false z+4=(d+9*(d%2))*Q := by
    unfold z at *
    rcases t with rfl|rfl|rfl|rfl <;> omega
  rw [pair,mid,nextLow,Nat.mul_zero,Nat.add_zero,delta,decide_eq_false_iff_not]
  change ¬ (rule false z%Q%2=1 ∧ 2*Q≤3*(rule false z%Q)+1)
  generalize rule false z=y at raw ⊢
  by_cases h : Q≤y
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show y-Q<Q by
      rcases t with rfl|rfl|rfl|rfl <;> omega)]
    rcases t with rfl|rfl|rfl|rfl <;> omega
  · rw [Nat.mod_eq_of_lt (show y<Q by omega)]
    rcases t with rfl|rfl|rfl|rfl <;> omega

theorem fast (hk : 5≤k) (f : k%3≠0) :
    delta (2^k) (play k (seed k))=false := by
  obtain ⟨_,_,e,_,_,_,p⟩ := pattern hk
  have g : delta (2^k) (seed k)=false := by
    rw [delta,decide_eq_false_iff_not]; omega
  rw [play,free_wire g,p]
  apply middle
    (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 3≤k by omega))) e (equation hk)
  rcases cases6 (k%6) (by omega) with a|a|a|a|a|a <;> first | omega | rw [a]; decide

def Minimum (k x n : Nat) :=
  (∃ w y, Steps k x w y ∧ size k y=0 ∧ w.length=n) ∧
  (∀ w y, Steps k x w y → size k y=0 → n≤w.length)

private theorem slow (h : Optimal k x) : Minimum k x (k/2+1) := by
  obtain ⟨_,_,l,p,m⟩ := h
  exact ⟨⟨_,_,p.sound.1,SmallMachineSingleFamily.zero k,l⟩,m⟩

/-- Exact optimum for the same parity prefix at every width. The long
cases are also optimal for hitting the zero residue itself. -/
theorem exact_time (hk : 5≤k) : Minimum k (seed k) (time k) := by
  obtain ⟨lt,sz,e,q,p,_⟩ := pattern hk
  unfold time
  split
  · rename_i d
    apply slow
    apply optimal (by omega)
    have h := equation hk
    rcases (show k%6=0 ∨ k%6=3 by omega) with a|a
    · rw [a,factor,Nat.one_mul] at h; exact .inl ⟨by omega,h⟩
    · rw [a,factor] at h; exact .inr ⟨by omega,h⟩
  rename_i d
  have g := fast hk d
  have t : size k (run k (2-k%2) (seed k))=0 := by
    rcases Nat.mod_two_eq_zero_or_one k with a|a
    · rw [a]; exact prompt hk sz (by simpa [a]) (by simp [survives,g])
    · rw [a]
      change size k (play k (seed k))=0
      have u := (balance hk (seed k) (wire k (seed k))).2 a
      have b := (lawful k (seed k)).2.2
      have z := forced_le k (seed k)
      have c : forced k (play k (seed k))=0 := by simp [forced,g]
      unfold play at *
      omega
  obtain ⟨s,l⟩ := valid lt (2-k%2)
  refine ⟨⟨_,_,s,t,l⟩,?_⟩
  intro w y r v
  cases r with
  | stop => omega
  | @step _ y a w _ _ _ j =>
    rw [List.length_cons]
    cases w with
    | cons => rw [List.length_cons]; omega
    | nil =>
      cases j with
      | stop =>
        have b := (balance hk (seed k) a).1
        simp only [List.length_nil]
        omega

end SmallMachineSingleLift
