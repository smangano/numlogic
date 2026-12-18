import SmallMachineHome

/-!
# From the one-bit estimate to a smaller home test

The input to this theorem, One, is the conclusion of the separate
computer-assisted argument in notes/switch-one.md. It is an explicit
hypothesis. No finite computation outside Lean is treated as an axiom.
-/
namespace SmallMachineThin
open SmallMachineHome SmallMachineReserve SmallMachineSpacing SmallMachineStream
open SmallMachineMinimize SmallMachineProgram SmallMachinePairCarry SmallMachineRepay

variable {k x y : Nat}

def size (k x : Nat) :=
  count x (k%2) (k/2) + (k%2)*forced k x

/-- Every start can reach a window with at most one one. -/
def One (k : Nat) := ∀ x, x<2^k → ∃ y, Reach k x y ∧ size k y≤1

def Thin (k x : Nat) :=
  ∀ i<k/2, 0<2*i+k%2 → bit x (2*i+k%2)=0

private theorem bound {p i n : Nat} (lt : i<n) :
    bit x (2*i+p) ≤ count x p n ∧
    (0<i → bit x p+bit x (2*i+p) ≤ count x p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : i=n
    · subst i
      refine ⟨by omega,fun h => ?_⟩
      have l (t : Nat) (p0 : 0<t) : bit x p≤count x p t := by
        induction t with
        | zero => omega
        | succ j hj =>
          rw [count]
          by_cases e : j=0
          · simp [e,count]
          have := hj (by omega)
          omega
      have := l n h
      omega
    have t := ih (by omega)
    exact ⟨by omega,fun h => by have := t.2 h; omega⟩

theorem reduce (hk : 5≤k) (one : One k) (lt : x<2^k) :
    ∃ y, Reach k x y ∧ Thin k y := by
  let bad := fun i => ∃ y, Reach k x y ∧ size k y≤1 ∧ i<k/2 ∧
                           0<2*i+k%2 ∧ bit y (2*i+k%2)≠0
  by_cases h : ∃ i, bad i
  · obtain ⟨i,⟨y,reach,small,room,pos,odd⟩,min⟩ := minimum (fun i => i) h
    have b := bound (x:=y) (p:=k%2) room
    unfold size at small
    have free : delta (2^k) y=false := by
      rcases Nat.mod_two_eq_zero_or_one k with e|e
      · have head := b.2 (by omega)
        rw [e] at small odd
        rw [e,bit] at head
        simp only [delta,decide_eq_false_iff_not]
        omega
      · rw [e,Nat.one_mul] at small
        rw [e] at b
        rw [e] at odd
        have f : forced k y=0 := by omega
        unfold forced at f
        cases g : delta (2^k) y <;> simp [g] at f ⊢
    let a := choose k y 0
    let z := pair (2^k) y a
    have rz : Reach k x z := SmallMachineHome.next reach a
      (by unfold a choose; split <;> decide) (.inr free)
    have t := shift (k:=k) (by omega) y a
    rw [show bit (y+2^k*a) k=0 from hit k y 0] at t
    have sz : size k z≤1 := by
      unfold size z
      have f := paid (k:=k) (by omega) y a
      rcases Nat.mod_two_eq_zero_or_one k with e|e <;>
        rw [e] at small t ⊢ <;> omega
    by_cases g : i≤1-k%2
    · refine ⟨z,rz,fun j hj _ => ?_⟩
      have low := (bound (x:=z) (p:=k%2) hj).1
      have all : count y (k%2) (k/2)≤1 := by omega
      by_cases e : i=0
      · subst i; simp only [Nat.mul_zero,Nat.zero_add] at odd
        unfold z at low ⊢
        omega
      have e : i=1 ∧ k%2=0 := by omega
      have r : bit z 0≠0 := by
        unfold z
        rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
        simpa [e.1,e.2] using odd
      unfold size at sz
      rw [e.2] at sz
      simp only [Nat.zero_mul,Nat.add_zero] at sz
      have l := (bound (x:=z) (p:=0) hj).2 (by omega)
      rw [e.2]; omega
    · have eq : bit z (2*(i-1)+k%2) = bit y (2*i+k%2) := by
        unfold z
        rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
        congr 1; omega
      have := min (i-1) ⟨z,rz,sz,by omega,by omega,by omega⟩
      omega
  · obtain ⟨y,r,s⟩ := one x lt
    refine ⟨y,r,fun i hi pos => ?_⟩
    exact Classical.byContradiction (fun e => h ⟨i,y,r,s,hi,pos,e⟩)

theorem selected (hk : 5≤k) (h : Thin k x) :
    bit x (2-k%2)=0 ∧ Candidate k x := by
  have e : bit x (2-k%2)=0 := by
    rcases Nat.mod_two_eq_zero_or_one k with p|p
    · simpa [p] using h 1 (by omega) (by omega)
    · simpa [p] using h 0 (by omega) (by omega)
  refine ⟨e,by omega,fun i hi lo par => ?_⟩
  have t := h (i/2) (by omega) (by omega)
  rwa [show 2*(i/2)+k%2=i by omega] at t

def index (k x : Nat) := 2*SmallMachineHome.pack x (1+k%2) (k/2)+bit x 0

theorem index_lt (k x : Nat) : index k x<2^(k/2+1) := by
  unfold index
  rw [Nat.pow_succ']
  have := pack_lt x (1+k%2) (k/2)
  have := bit_le x 0
  omega

theorem unique (hk : 5≤k) (hx : x<2^k) (hy : y<2^k)
    (p : Thin k x) (q : Thin k y) (eq : index k x=index k y) : x=y := by
  obtain ⟨a,b⟩ := selected hk p
  obtain ⟨c,d⟩ := selected hk q
  apply SmallMachineHome.injective hx hy b d
  unfold index at eq
  unfold SmallMachineHome.code
  have := bit_le x 0
  have := bit_le y 0
  omega

theorem all_iff (hk : 5≤k) (one : One k) :
    (∀ x, x<2^k → Home (2^k) x) ↔ (∀ x, x<2^k → Thin k x → Home (2^k) x) := by
  constructor
  · exact fun h x lt _ => h x lt
  · intro h x lt
    obtain ⟨y,⟨ly,u,p⟩,t⟩ := reduce hk one lt
    obtain ⟨v,q⟩ := h y ly t
    exact ⟨_,p.append q⟩

end SmallMachineThin
