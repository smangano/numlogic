import SmallMachineSingle

/-!
# The last floor(k/2) controls of an emptying path are determined

This statement has no cap or single-one hypothesis. Once the residue
at the beginning of the suffix is known, there is only one possible
word of the specified length. For a single one just behind the front,
a failed two-pair attempt rules out an entire rotation.
-/
namespace SmallMachineSingleTime
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve

variable {k x y z i n a : Nat} {w v : List Nat}

inductive Steps (k : Nat) : Nat → List Nat → Nat → Prop
  | stop {x} (lt : x<2^k) : Steps k x [] x
  | step {x y a w} (lt : x<2^k) (b : a<2) (g : a≠0 ∨ delta (2^k) x=false)
      (tail : Steps k (pair (2^k) x a) w y) : Steps k x (a::w) y

def policy (k : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => wire k x :: policy k n (play k x)

theorem valid (lt : x<2^k) (n : Nat) :
    Steps k x (policy k n x) (run k n x) ∧ (policy k n x).length=n := by
  induction n generalizing x with
  | zero => exact ⟨.stop lt,rfl⟩
  | succ n ih =>
    obtain ⟨h,d⟩ := ih (x:=play k x) (pair_lt lt)
    exact ⟨.step lt (lawful k x).1 (lawful k x).2.1 h,by simp [policy,d]⟩

theorem fixed (hk : 5≤k) (p : Steps k x w y) (room : 2*w.length+i<k) :
    bit y i=bit x (2*w.length+i) := by
  induction p with
  | stop => simp
  | step lt b g t ih =>
    simp only [List.length_cons] at room ⊢
    rw [ih (by omega),shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    congr 1; omega

private theorem in_count {p} (hi : i<n) : bit x (2*i+p)≤count x p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : n=i
    · subst n; omega
    have := ih (by omega)
    omega

theorem first_zero (hk : 5≤k) (p : Steps k (pair (2^k) x a) w y)
    (room : w.length<k/2) (e : size k y=0) : delayedBit k x a=0 := by
  let j := k/2-1-w.length
  have u := in_count (x:=y) (p:=k%2) (n:=k/2) (i:=j) (by unfold j; omega)
  rw [fixed hk p (by unfold j; omega),
      show 2*w.length+(2*j+k%2)=k-2 by unfold j; omega,inserted hk] at u
  unfold size at e
  omega

theorem unique (hk : 5≤k) (p : Steps k x w y)
    (room : w.length≤k/2) (e : size k y=0) :
    w=policy k w.length x ∧ y=run k w.length x := by
  induction p with
  | stop => exact ⟨rfl,rfl⟩
  | @step x y a w lt b g t ih =>
    simp only [List.length_cons] at room ⊢
    have z := first_zero hk t room e
    have d : a=wire k x := by
      cases f : delta (2^k) x
      · rw [free_wire f]
        rw [delay_formula _ _ _ b] at z
        split at z <;> omega
      · rw [wire,f,if_pos rfl]
        simp [f] at g
        omega
    subst a
    obtain ⟨r,s⟩ := ih (by omega) e
    rw [policy,run]
    exact ⟨congrArg (List.cons _) r,s⟩

theorem suffix (hk : 5≤k) (p : Steps k x (v++w) y)
    (room : w.length≤k/2) (e : size k y=0) :
    ∃ z, Steps k x v z ∧ w=policy k w.length z ∧ y=run k w.length z := by
  induction v generalizing x with
  | nil =>
    rw [List.nil_append] at p
    have lt : x<2^k := by cases p <;> assumption
    exact ⟨x,.stop lt,unique hk p room e⟩
  | cons a v ih =>
    rw [List.cons_append] at p
    cases p with
    | step lt b g t =>
      obtain ⟨z,r,h⟩ := ih t
      exact ⟨z,.step lt b g r,h⟩

theorem wait (hk : 5≤k) (sz : size k x=1) (h : survives k x=true)
    (p : Steps k x w y) (e : size k y=0) : k/2<w.length := by
  apply Nat.lt_of_not_le
  intro room
  obtain ⟨_,s⟩ := unique hk p room e
  simp only [survives,Bool.and_eq_true,decide_eq_true_eq] at h
  have g : forced k (play k x)=1 := by simp [forced,h.1]
  have t : delayedBit k (play k x) (wire k (play k x))=1 := by
    rw [delay_formula _ _ _ (lawful _ _).1,wire,h.1,if_pos rfl,h.2]; rfl
  have lt : x<2^k := by cases p <;> assumption
  subst y
  generalize hw : w.length=m at *
  cases m with
  | zero => rw [run] at e; omega
  | succ m =>
    rw [run] at e
    cases m with
    | zero =>
      rw [run] at e
      have q := forced_le k (play k x)
      have r := (in_count (x:=play k x) (p:=0) (n:=k/2) (i:=0) (by omega))
      simp [bit] at r
      unfold size at e
      rcases Nat.mod_two_eq_zero_or_one k with b|b <;> rw [b] at e <;> omega
    | succ n =>
      rw [run] at e
      obtain ⟨u,j⟩ := valid (x:=play k (play k x)) (pair_lt (pair_lt lt)) n
      unfold play at u j e
      have z := first_zero hk u (by omega) e
      unfold play at t
      omega

theorem prompt (hk : 5≤k) (sz : size k x=1) (mark : bit x (2-k%2)=1)
    (h : survives k x=false) : size k (run k 2 x)=0 := by
  change size k (play k (play k x))=0
  apply Nat.eq_zero_of_not_pos
  intro pos
  have r := decrease hk x
  have d := decrease hk (play k x)
  have a := balance hk x (wire k x)
  have b := balance hk (play k x) (wire k (play k x))
  have q := paid (k:=k) (by omega) (play k x) (wire k (play k x))
  have w := (lawful k x).2.2
  have v := (lawful k (play k x)).2.2
  have p := forced_le k (play k x)
  have one : k%2=0 → play k x%2=1 := by
    intro e
    rw [← bit.eq_1,play,shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    simpa [e] using mark
  have mid : k%2=1 → bit x 1=1 := by intro e; simpa [e] using mark
  have u : forced k (play k x)=1 ∧ delayedBit k (play k x) (wire k (play k x))=1 := by
    unfold play at *
    omega
  have f : delta (2^k) (play k x)=true := by
    cases c : delta (2^k) (play k x) <;> simp [forced,c] at u ⊢
  have j := u.2
  rw [delay_formula _ _ _ (lawful _ _).1,wire,f,if_pos rfl] at j
  have t := SmallMachineMinimize.bit_le (play k x) k
  simp [survives,f] at h
  split at j <;> omega

/-- An exact gap in first emptying times. Either two pairs suffice,
or even an unrestricted path takes more than floor(k/2) pairs. -/
theorem gap (hk : 5≤k) (lt : x<2^k) (sz : size k x=1) (mark : bit x (2-k%2)=1) :
    survives k x=true ↔
      ∀ w y, Steps k x w y → size k y=0 → k/2<w.length := by
  refine ⟨fun h _ _ p e => wait hk sz h p e, ?_⟩
  intro h
  cases u : survives k x
  · obtain ⟨p,l⟩ := valid lt 2
    have := h _ _ p (prompt hk sz mark u)
    omega
  · rfl

end SmallMachineSingleTime
