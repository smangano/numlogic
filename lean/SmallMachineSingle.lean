import SmallMachineThin

/-!
# Two possible return times of a solitary one

A counterexample to reaching an empty window can be observed just before
the one reaches the front. Each such observation gives TWO further ones,
at separations L and L-1. Only the even-width shortcut needs a second slot.
All statements concern the guarded low graph. No weight bound is assumed.
-/
namespace SmallMachineSingle
open SmallMachineProgram SmallMachinePairCarry SmallMachineSpacing SmallMachineStream
open SmallMachineThin SmallMachineReserve SmallMachineReturns SmallMachineHome

variable {k x y a c i n : Nat}

def cap (k : Nat) := 2 - k%2
def L (k : Nat) := (k+1)/2

inductive Capped (k c : Nat) : Nat → Nat → Prop
  | stop {x} (lt : x<2^k) (cost : size k x≤c) : Capped k c x x
  | step {x y a} (lt : x<2^k) (cost : size k x≤c) (b : a<2)
      (g : a≠0 ∨ delta (2^k) x=false)
      (tail : Capped k c (pair (2^k) x a) y) : Capped k c x y

theorem Capped.reach (h : Capped k c x y) : Reach k x y := by
  induction h with
  | stop lt _ => exact ⟨lt,_,.nil _⟩
  | step lt _ b g _ ih =>
    obtain ⟨l,_,t⟩ := ih
    exact ⟨l,_,(Path.edge lt b g).append t⟩

theorem Capped.append {z} (p : Capped k c x y) (q : Capped k c y z) :
    Capped k c x z := by
  induction p with
  | stop => exact q
  | step lt cost b g _ ih => exact .step lt cost b g (ih q)

theorem Capped.raise {d} (p : Capped k c x y) (le : c≤d) :
    Capped k d x y := by
  induction p with
  | stop lt h => exact .stop lt (Nat.le_trans h le)
  | step lt h b g _ ih => exact .step lt (Nat.le_trans h le) b g ih

def Emptyable (k c x : Nat) := ∃ y, Capped k c x y ∧ size k y=0
def Blocked (k x : Nat) := x<2^k ∧ size k x≤cap k ∧ ¬ Emptyable k (cap k) x
def Stuck (k x : Nat) := Blocked k x ∧ size k x=1
def Spot (k x : Nat) := Stuck k x ∧ bit x (2-k%2)=1

theorem Blocked.pos (s : Blocked k x) : 0<size k x := by
  apply Nat.pos_of_ne_zero
  intro h
  exact s.2.2 ⟨x,.stop s.1 s.2.1,by omega⟩

theorem Blocked.edge (s : Blocked k x) (b : a<2)
    (g : a≠0 ∨ delta (2^k) x=false) (cost : size k (pair (2^k) x a)≤cap k) :
    Blocked k (pair (2^k) x a) := by
  refine ⟨pair_lt s.1,cost,?_⟩
  rintro ⟨y,p,e⟩
  exact s.2.2 ⟨y,.step s.1 s.2.1 b g p,e⟩

def wire (k x : Nat) := if delta (2^k) x then 1 else choose k x 0
def play (k x : Nat) := pair (2^k) x (wire k x)
def run (k : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => run k n (play k x)

theorem lawful (k x : Nat) : wire k x<2 ∧ (wire k x≠0 ∨ delta (2^k) x=false) ∧
    delayedBit k x (wire k x) ≤ forced k x := by
  cases h : delta (2^k) x
  · simp only [wire,h,Bool.false_eq_true,if_false,forced,Bool.toNat_false,delayedBit]
    exact ⟨by unfold choose; split <;> decide,.inr trivial, Nat.le_of_eq (hit k x 0)⟩
  · simp only [wire,h,if_true,forced,Bool.toNat_true,delayedBit]
    exact ⟨by decide,.inl (by decide), SmallMachineMinimize.bit_le _ _⟩

theorem balance (hk : 5≤k) (x a : Nat) :
    (k%2=0 → size k (pair (2^k) x a) + x%2 = size k x + delayedBit k x a) ∧
    (k%2=1 → size k (pair (2^k) x a) + forced k x + bit x 1 =
      size k x + delayedBit k x a + forced k (pair (2^k) x a)) := by
  have t := shift (k:=k) (by omega) x a
  unfold size delayedBit
  constructor <;> intro e <;> rw [e] at t ⊢
  · rw [bit] at t; omega
  · omega

theorem decrease (hk : 5≤k) (x : Nat) : size k (play k x) ≤ size k x := by
  have le := (lawful k x).2.2
  have q := paid (k:=k) (by omega) x (wire k x)
  have p := forced_le k x
  have b := balance hk x (wire k x)
  unfold play
  omega

theorem Stuck.next (hk : 5≤k) (s : Stuck k x) : Stuck k (play k x) := by
  have d := decrease hk x
  have t := s.1.edge (lawful k x).1 (lawful k x).2.1 (Nat.le_trans d s.1.2.1)
  exact ⟨t, Nat.le_antisymm (Nat.le_trans d (Nat.le_of_eq s.2)) t.pos⟩

theorem Stuck.run (hk : 5≤k) (s : Stuck k x) (n : Nat) :
    Stuck k (run k n x) := by
  induction n generalizing x with
  | zero => exact s
  | succ n ih => exact ih (s.next hk)

/-- On a trapped minimum all the slack in the balance is zero. -/
theorem rigid (hk : 5≤k) (s : Stuck k x) :
    delayedBit k x (wire k x)=forced k x ∧
    (k%2=0 → forced k x=x%2) ∧
    (k%2=1 → forced k (play k x)=bit x 1) := by
  have t := (s.next hk).2
  have e := s.2
  have b := balance hk x (wire k x)
  have d := (lawful k x).2.2
  have p := forced_le k x
  have q := paid (k:=k) (by omega) x (wire k x)
  unfold play at *
  omega

private theorem prefix_two (x p : Nat) (room : 2≤n) :
    bit x p + bit x (2+p) ≤ count x p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : n=1
    · simp [e,count]
    have := ih (by omega)
    omega

private theorem flag (k x : Nat) : forced k x=0 ↔ delta (2^k) x=false := by
  cases h : delta (2^k) x <;> simp [forced,h]

theorem Spot.free (hk : 5≤k) (s : Spot k x) :
    delta (2^k) x=false ∧ (k%2=0 → x%2=0) := by
  have h := s.1.2
  have m := s.2
  have b := prefix_two (n:=k/2) x (k%2) (by omega)
  have g := forced_le k x
  rw [← flag]
  unfold size at h
  rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e] at h m b
  · rw [bit] at b
    simp only [Nat.sub_zero, Nat.add_zero] at m b
    omega
  · simp only [show 2-1=1 by decide] at m
    omega

theorem Spot.guard (hk : 5≤k) (s : Spot k x) : forced k (play k x)=1 := by
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · rw [(rigid hk (s.1.next hk)).2.1 e, ← bit.eq_1]
    unfold play
    rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    simpa [e] using s.2
  · rw [(rigid hk s.1).2.2 e]
    simpa [e] using s.2

theorem Spot.bits (hk : 5≤k) (s : Spot k x) :
    bit x 1=1 ∧ bit x 2=1 := by
  have g := s.guard hk
  have p := forced_le k (play k x)
  have q := paid (k:=k) (by omega) x (wire k x)
  rw [← bit.eq_1] at p
  unfold play at p g
  rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)] at p
  have b := SmallMachineMinimize.bit_le x 1
  simp only [Nat.add_zero] at p
  have d := SmallMachineMinimize.bit_le x 2
  omega

theorem delay_formula (k x a : Nat) (ha : a<2) :
    delayedBit k x a = if bit x k=a then 0 else 1 := by
  have d := (first_difference (x:=x) (d:=k) (b:=0) (y:=x+2^k) (by simp)).2
  have b := SmallMachineMinimize.bit_le x k
  have h := SmallMachineMinimize.bit_le (x+2^k) k
  unfold delayedBit
  rcases (show a=0 ∨ a=1 by omega) with e|e <;> simp only [e,Nat.mul_one,Nat.mul_zero,Nat.add_zero] <;>
    split <;> omega

theorem free_wire (h : delta (2^k) x=false) : wire k x = bit x k := by
  have b := SmallMachineMinimize.bit_le x k
  simp only [wire,h,Bool.false_eq_true,if_false,choose,Fin.val_zero]
  split <;> omega

def survives (k x : Nat) : Bool :=
  delta (2^k) (play k x) && decide (bit (play k x) k=0)

theorem Spot.test (hk : 5≤k) (s : Spot k x) : survives k x = true := by
  have g := s.guard hk
  have f : delta (2^k) (play k x)=true := by
    cases h : delta (2^k) (play k x) <;> simp [forced,h] at g ⊢
  have d := (rigid hk (s.1.next hk)).1
  rw [g,delay_formula _ _ _ (lawful _ _).1,wire,f,if_pos rfl] at d
  have b := SmallMachineMinimize.bit_le (play k x) k
  simp only [survives,f,Bool.true_and,decide_eq_true_eq]
  split at d <;> omega

/-- Read a marked parity before it can change. -/
theorem transport (hk : 5≤k) (x i n : Nat) (room : 2*n+i<k) :
    bit (run k n x) i = bit x (2*n+i) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih _ (by omega),play,shift_bit (by omega) _ _ _ (by omega),
        if_neg (by omega)]
    congr 1
    omega

theorem inserted (hk : 5≤k) (x a : Nat) :
    bit (pair (2^k) x a) (k-2) = delayedBit k x a := by
  rw [shift_bit (by omega) _ _ _ (by omega),if_pos (by omega)]
  rfl

private theorem mark {p} (h : count x p n>0) :
    ∃ i, i<n ∧ bit x (2*i+p)=1 := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    rw [count] at h
    by_cases b : count x p n>0
    · obtain ⟨j,l,t⟩ := ih b
      exact ⟨j,by omega,t⟩
    have := SmallMachineMinimize.bit_le x (2*n+p)
    exact ⟨n,by omega,by omega⟩

/-- Any counterexample yields an encounter within one rotation. -/
theorem encounter (hk : 5≤k) (s : Stuck k x) :
    ∃ n, n<L k ∧ Spot k (run k n x) := by
  have h := s.2
  unfold size at h
  unfold L
  by_cases d : forced k x=1
  · have g := (rigid hk s).1.trans d
    refine ⟨(k+1)/2-2+1,by omega, s.run hk _,?_⟩
    rw [run,transport hk _ _ _ (by omega),
        show 2*((k+1)/2-2)+(2-k%2)=k-2 by omega,play,inserted hk,g]
  have t := forced_le k x
  have f : forced k x=0 := by omega
  rw [f,Nat.mul_zero,Nat.add_zero] at h
  obtain ⟨j,l,u⟩ := mark (show 0<count x (k%2) (k/2) by omega)
  have pos : 0<j+k%2 := by
    by_cases e : k%2=0
    · have z := (rigid hk s).2.1 e
      by_cases a : j=0
      · simp [a,e,bit] at u
        omega
      omega
    omega
  refine ⟨j+k%2-1,by omega,s.run hk _,?_⟩
  rw [transport hk _ _ _ (by omega),show 2*(j+k%2-1)+(2-k%2)=2*j+k%2 by omega,u]

def A (k x : Nat) := run k (L k) x
def change (k x : Nat) := pair (2^k) x (1-wire k x)
def B (k x : Nat) := run k (L k-2) (change k x)

theorem Spot.ordinary (hk : 5≤k) (s : Spot k x) : Spot k (A k x) := by
  have d := (rigid hk (s.1.next hk)).1.trans (s.guard hk)
  refine ⟨s.1.run hk _,?_⟩
  unfold A L
  rw [show (k+1)/2=(k+1)/2-2+1+1 by omega,run,run,
      transport hk _ _ _ (by omega),show 2*((k+1)/2-2)+(2-k%2)=k-2 by omega]
  exact (inserted hk (play k x) _).trans d

theorem Spot.exchange (hk : 5≤k) (s : Spot k x) :
    Blocked k (change k x) ∧ size k (change k x)=cap k ∧
    delta (2^k) (change k x)=false ∧ bit (change k x) (k-2)=1 := by
  have b := (lawful k x).1
  have w := s.free hk
  have d : delayedBit k x (1-wire k x)=1 := by
    rw [delay_formula _ _ _ (by omega),free_wire w.1,if_neg (by omega)]
  have g : delta (2^k) (change k x)=false := by
    have u := free_successor (Q:=2^k) (x:=x)
      (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 2≤k by omega))) s.1.1.1
    have v := s.guard hk
    rw [play,forced] at v
    unfold change
    rcases (show wire k x=0 ∨ wire k x=1 by omega) with e|e
    · rw [e] at v ⊢
      exact u.resolve_left (fun h => by simp [h] at v)
    · rw [e] at v ⊢
      exact u.resolve_right (fun h => by simp [h] at v)
  have c : size k (change k x)=cap k := by
    have t := balance hk x (1-wire k x)
    have p := w.2
    have q := (s.bits hk).1
    have h := s.1.2
    have z := (flag k x).mpr w.1
    have u := (flag _ _).mpr g
    unfold change at *
    unfold cap
    omega
  exact ⟨s.1.1.edge (by omega) (.inr w.1) (Nat.le_of_eq c),c,g,
    (inserted hk x _).trans d⟩

theorem Spot.short (hk : 5≤k) (s : Spot k x) : Spot k (B k x) := by
  obtain ⟨z,c,g,u⟩ := s.exchange hk
  have e : Stuck k (play k (change k x)) := by
    have d := decrease hk (change k x)
    have t := z.edge (lawful k _).1 (lawful k _).2.1 (Nat.le_trans d z.2.1)
    refine ⟨t,?_⟩
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · have p : change k x%2=1 := by
        rw [← bit.eq_1,change,shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
        exact (s.bits hk).2
      have b := (balance hk (change k x) (wire k (change k x))).1 even
      have j := (lawful k (change k x)).2.2
      rw [(flag _ _).mpr g] at j
      unfold play cap at *
      omega
    · have t' := t.pos
      unfold cap at c
      exact Nat.le_antisymm (by omega) t'
  unfold B L
  refine ⟨?_,?_⟩
  · rw [show (k+1)/2-2=(k+1)/2-3+1 by omega,run]
    exact e.run hk _
  · rw [transport hk _ _ _ (by omega),show 2*((k+1)/2-2)+(2-k%2)=k-2 by omega,u]

/-- The finite test only needs these parity words. -/
def candidate (k x : Nat) : Prop :=
  x<2^k ∧ size k x=1 ∧ bit x 1=1 ∧ bit x 2=1

def Closed (k : Nat) (S : Nat → Prop) :=
  ∀ x, S x → candidate k x ∧ survives k x=true ∧ S (A k x) ∧ S (B k x)

def Single (k : Nat) := ∀ x, x<2^k → size k x=1 → Emptyable k (cap k) x

theorem closed (hk : 5≤k) : Closed k (Spot k) := by
  intro x s
  exact ⟨⟨s.1.1.1,s.1.2,s.bits hk⟩,s.test hk,s.ordinary hk,s.short hk⟩

theorem reduction (hk : 5≤k)
    (exclude : ∀ S, Closed k S → ∀ x, ¬ S x) : Single k := by
  intro x lt one
  apply Classical.byContradiction
  intro h
  have s : Stuck k x := ⟨⟨lt,by unfold cap; omega,h⟩, one⟩
  obtain ⟨_,_,q⟩ := encounter hk s
  exact exclude _ (closed hk) _ q

/-- Depth n asks whether all branches survive n tests. -/
def tree (k : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,x => survives k x && tree k n (A k x) && tree k n (B k x)

theorem necessary {S} (c : Closed k S) (s : S x) (n : Nat) :
    tree k n x = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,t,p,q⟩ := c x s
    rw [tree,t,ih p,ih q]; rfl

theorem criterion (hk : 5≤k)
    (test : ∀ x, candidate k x → ∃ n, tree k n x=false) : Single k := by
  apply reduction hk
  intro S c x s
  obtain ⟨n,h⟩ := test x (c x s).1
  rw [necessary c s n] at h
  contradiction

/-- Splice a solution to the empty-window problem onto this one. -/
theorem splice (sing : Single k)
    (zero : ∀ z, z<2^k → size k z=0 → Capped k 2 z 0)
    (lt : x<2^k) (small : size k x≤1) : Capped k 2 x 0 := by
  by_cases e : size k x=0
  · exact zero x lt e
  obtain ⟨y,p,q⟩ := sing x lt (by omega)
  exact (p.raise (by unfold cap; omega)).append (zero y p.reach.1 q)

end SmallMachineSingle
