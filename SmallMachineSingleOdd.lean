import SmallMachineSingle

/-!
# At odd width the two return choices describe every possible trap under cap one

Between encounters a legal path with window count at most one is forced
to use the ordinary choice. A closed set of surviving encounters therefore
certifies failure. At even width this argument would overlook other uses
of the spare slot.
-/
namespace SmallMachineSingleOdd
open SmallMachineSingle SmallMachineThin SmallMachineProgram SmallMachineSpacing
open SmallMachinePairCarry SmallMachineReserve

variable {k x y a n i : Nat} {S : Nat → Prop}

private theorem two (x : Nat) (hi : i<n) :
    bit x (2*i+1) ≤ count x 1 n ∧
    (0<i → bit x 1 + bit x (2*i+1) ≤ count x 1 n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : n=i
    · subst n
      refine ⟨by omega, fun p => ?_⟩
      have t (j : Nat) (pos : 0<j) : bit x 1≤count x 1 j := by
        induction j with
        | zero => omega
        | succ j hj =>
          rw [count]
          by_cases f : j=0
          · simp [f,count]
          have := hj (by omega)
          omega
      have := t i p
      omega
    obtain ⟨b,h⟩ := ih (by omega)
    exact ⟨by omega, fun p => by have := h p; omega⟩

def Waiting (k : Nat) (S : Nat → Prop) (x : Nat) : Prop :=
  (∃ i, i<k/2 ∧ bit x (2*i+1)=1 ∧ S (run k i x)) ∨
  (delta (2^k) x=true ∧ bit x k=0 ∧ S (run k (k/2) x))

def Inside (k : Nat) (S : Nat → Prop) (x : Nat) :=
  size k x=1 ∧ Waiting k S x

private theorem free (odd : k%2=1) (sz : size k x=1)
    (hi : i<k/2) (m : bit x (2*i+1)=1) :
    delta (2^k) x=false ∧ (0<i → bit x 1=0) := by
  rw [size,odd,Nat.one_mul] at sz
  have b := two x hi
  cases g : delta (2^k) x <;> simp [forced,g] at sz ⊢ <;> omega

private theorem last (hk : 5≤k) (odd : k%2=1) (a : Nat)
    (sz : size k (pair (2^k) x a)≤1) (b : delayedBit k x a=1)
    (h : S (run k (k/2-1) (pair (2^k) x a))) :
    Inside k S (pair (2^k) x a) := by
  have f : bit (pair (2^k) x a) (2*(k/2-1)+1)=1 := by
    rw [show 2*(k/2-1)+1=k-2 by omega,inserted hk,b]
  refine ⟨?_,.inl ⟨k/2-1,by omega,f,h⟩⟩
  have t := (two (pair (2^k) x a) (i:=k/2-1) (n:=k/2) (by omega)).1
  rw [size,odd,Nat.one_mul] at sz ⊢
  omega

theorem keep (hk : 5≤k) (odd : k%2=1) (c : Closed k S)
    (h : Inside k S x) (ha : a<2) (g : a≠0 ∨ delta (2^k) x=false)
    (sz : size k (pair (2^k) x a)≤1) :
    Inside k S (pair (2^k) x a) := by
  obtain ⟨eq,⟨i,hi,m,t⟩|⟨d,f,t⟩⟩ := h
  · have fr := free odd eq hi m
    have w := free_wire fr.1
    have z : forced k x=0 := by simp [forced,fr.1]
    have b := (balance hk x a).2 odd
    cases i with
    | zero =>
      change S x at t
      obtain ⟨_,u,sa,sb⟩ := c x t
      simp only [survives,Bool.and_eq_true,decide_eq_true_eq] at u
      have y : forced k (play k x)=1 := by simp [forced,u.1]
      by_cases j : a=wire k x
      · subst a
        refine ⟨?_,.inr ⟨u.1,u.2,?_⟩⟩
        · change size k (play k x)=1
          unfold play at *
          change bit x 1=1 at m
          omega
        · unfold A L at sa
          rw [show (k+1)/2=k/2+1 by omega,run] at sa
          exact sa
      · apply last hk odd a sz
        · rw [delay_formula _ _ _ ha,if_neg (by omega)]
        · have hwa := (lawful k x).1
          rw [show a=1-wire k x by omega]
          unfold B L at sb
          rw [show (k+1)/2-2=k/2-1 by omega] at sb
          exact sb
    | succ i =>
      have q := fr.2 (by omega)
      have v : delayedBit k x a=0 := by omega
      rw [delay_formula _ _ _ ha] at v
      have j : a=wire k x := by split at v <;> omega
      refine ⟨by omega,.inl ⟨i,by omega,?_,?_⟩⟩
      · rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega),
            show 2+(2*i+1)=2*(i+1)+1 by omega,m]
      · rw [j]
        exact t
  · have j : a=1 := by
      rcases g with g|g
      · omega
      · simp [g] at d
    apply last hk odd a sz
    · rw [delay_formula _ _ _ ha,if_neg (by omega)]
    · rw [show k/2=k/2-1+1 by omega,run,play,wire,d,if_pos rfl] at t
      rw [j]
      exact t

private theorem cost (p : Capped k 1 x y) : size k x≤1 := by
  cases p <;> assumption

theorem invariant (hk : 5≤k) (odd : k%2=1) (c : Closed k S)
    (p : Capped k 1 x y) (h : Inside k S x) : Inside k S y := by
  induction p with
  | stop => exact h
  | step _ _ b g t ih => exact ih (keep hk odd c h b g (cost t))

theorem obstruction (hk : 5≤k) (odd : k%2=1) (c : Closed k S) (h : S x) :
    ¬ Emptyable k 1 x := by
  rintro ⟨y,p,z⟩
  have f := (c x h).1
  have m : Inside k S x := ⟨f.2.1,.inl ⟨0,by omega,f.2.2.1,h⟩⟩
  have e := (invariant hk odd c p m).1
  omega

theorem exact_test (hk : 5≤k) (odd : k%2=1) :
    Single k ↔ ∀ S, Closed k S → ∀ x, ¬ S x := by
  refine ⟨?_,reduction hk⟩
  intro single S c x h
  have t := (c x h).1
  have a := single x t.1 t.2.1
  rw [show cap k=1 by unfold cap; omega] at a
  exact obstruction hk odd c h a

end SmallMachineSingleOdd
