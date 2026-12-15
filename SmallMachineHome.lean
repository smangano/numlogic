import SmallMachineMinimizeEven

/-!
# Reduce universal return to a set with at most 3 · 2^⌊k/2⌋ elements

At even widths the first-tick word can be packed into 00…, 10… or 110….
At odd widths only the first second-tick parity can remain odd, and then
the very first input must be odd too. This places a common bound on the
number of starts one needs to check. We do not bound the cost of the paths.
-/
namespace SmallMachineHome
open SmallMachineProgram SmallMachinePairCarry SmallMachineSpacing
open SmallMachineReserve SmallMachineReturns SmallMachineRepay
open SmallMachineMinimize

variable {k r x y : Nat}

/-- The two distinguished offsets are (0,2) or (0,1). All later
offsets of the controlled parity must be even inputs. -/
def Candidate (k x : Nat) : Prop :=
  bit x (2-k%2) ≤ bit x 0 ∧
  ∀ i<k, 4-k%2≤i → i%2=k%2 → bit x i=0

def Reach (k x y : Nat) : Prop := y<2^k ∧ ∃ w, Path (2^k) x y w

theorem next (h : Reach k x y) (a : Nat) (b : a<2)
    (g : a≠0 ∨ delta (2^k) y=false) : Reach k x (pair (2^k) y a) := by
  obtain ⟨lt,w,p⟩ := h
  exact ⟨pair_lt lt,_,p.append (.edge lt b g)⟩

theorem even (hr : 4≤r) (lt : x<2^(2*r)) :
    ∃ y, Reach (2*r) x y ∧ Candidate (2*r) y := by
  obtain ⟨y,hy,z,s⟩ := SmallMachineMinimizeEven.packed_two (S:=Reach (2*r) x)
    hr ⟨x,lt,_,.nil _⟩ (fun _ h => ⟨h.1,next h⟩)
  refine ⟨y,hy,?_⟩
  rw [Candidate,show 2*r%2=0 by omega]
  refine ⟨s 0 (by omega),fun i hi lo par => ?_⟩
  have eq : i=2*(i/2) := by omega
  exact eq.symm ▸ z (i/2) (by omega) (by omega)

private theorem sums (x r : Nat) :
    (0<r → bit x 1≤count x 1 r) ∧
    (∀ j<r, 1≤j → bit x 1 + bit x (2*j+1)≤count x 1 r) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [count]
    constructor
    · intro
      by_cases h : n=0
      · simp [h,count]
      have := ih.1 (by omega)
      omega
    · intro j hj lo
      by_cases e : j=n
      · subst j; exact Nat.add_le_add_right (ih.1 lo) _
      have := ih.2 j (by omega) lo
      omega

theorem odd (hr : 0<r) (lt : x<2^(2*r+1)) :
    ∃ y, Reach (2*r+1) x y ∧ Candidate (2*r+1) y := by
  have c : Closed r (Reach (2*r+1) x) := ⟨hr,fun _ h => h.1,fun _ h => next h⟩
  obtain ⟨y,hy,t,e,guard⟩ := at_most_one_odd_offset c ⟨x,lt,_,.nil _⟩
  have p := (sums y r).1 hr
  have eq : count y 1 r = bit y 1 := by
    by_cases h : count y 1 r=1
    · exact h.trans (guard (e.mp h)).2.1.symm
    omega
  refine ⟨y,hy.1,?_⟩
  rw [Candidate,show (2*r+1)%2=1 by omega]
  constructor
  · change bit y 1≤y%2
    by_cases h : count y 1 r=1
    · have s := forced_le (2*r+1) y
      have := (guard (e.mp h)).1
      omega
    omega
  · intro i hi lo par
    have b := (sums y r).2 (i/2) (by omega) (by omega)
    rw [show i=2*(i/2)+1 by omega]; omega

private def sixTest (x : Nat) := decide (bit x 2 ≤ bit x 0 ∧ bit x 4=0)

private def searchSix : Nat → Nat → Bool
  | 0, x => sixTest x
  | n+1, x => sixTest x || searchSix n (pair 64 x 1) ||
      (!delta 64 x && searchSix n (pair 64 x 0))

private theorem sixOK : (List.range 64).all (searchSix 2)=true := by decide +kernel

private theorem six {n : Nat} (start : Reach 6 x y) (ok : searchSix n y=true) :
    ∃ z, Reach 6 x z ∧ Candidate 6 z := by
  induction n generalizing y with
  | zero =>
    simp only [searchSix,sixTest,decide_eq_true_eq] at ok
    refine ⟨y,start,ok.1,fun i hi lo par => ?_⟩
    rw [show i=4 by omega]; exact ok.2
  | succ n ih =>
    simp only [searchSix,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
    rcases ok with (s|s)|⟨h,s⟩
    · simp only [sixTest,decide_eq_true_eq] at s
      refine ⟨y,start,s.1,fun i hi lo par => ?_⟩
      rw [show i=4 by omega]; exact s.2
    · exact ih (next start 1 (by decide) (.inl (by decide))) s
    · exact ih (next start 0 (by decide) (.inr h)) s

theorem reduce (hk : 5≤k) (lt : x<2^k) :
    ∃ y, Reach k x y ∧ Candidate k y := by
  by_cases sixWidth : k=6
  · subst k
    exact six ⟨lt,_,.nil _⟩ (List.all_eq_true.mp sixOK x (List.mem_range.mpr lt))
  rcases show k=2*(k/2) ∨ k=2*(k/2)+1 by omega with h|h
  · rw [h] at lt ⊢
    exact even (by omega) lt
  · rw [h] at lt ⊢
    exact odd (by omega) lt

def Test (k : Nat) := ∀ x, x<2^k → Candidate k x → Home (2^k) x

theorem all_iff (hk : 5≤k) :
    (∀ x, x<2^k → Home (2^k) x) ↔ Test k := by
  constructor
  · exact fun h x lt _ => h x lt
  · intro test x lt
    obtain ⟨y,⟨hy,u,p⟩,c⟩ := reduce hk lt
    obtain ⟨v,q⟩ := test y hy c
    exact ⟨_,p.append q⟩

/-- Read the remaining, unrestricted offsets into a binary numeral. -/
def pack (x start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*pack x start n + bit x (start+2*n)

theorem pack_lt (x a n : Nat) : pack x a n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ']
    have := bit_le x (a+2*n)
    omega

theorem unpack {a n : Nat} (eq : pack x a n = pack y a n) :
    ∀ i<n, bit x (a+2*i) = bit y (a+2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pack,pack] at eq
    have := bit_le x (a+2*n)
    have := bit_le y (a+2*n)
    intro i hi
    by_cases e : i=n
    · subst i; omega
    exact ih (by omega) i (by omega)

/-- An explicit injection into the claimed number of indices.
The first two distinguished bits are 00, 10 or 11, encoded by their sum. -/
def code (k x : Nat) := 3*pack x (1+k%2) (k/2) + bit x 0 + bit x (2-k%2)

theorem code_lt (k x : Nat) : code k x < 3*2^(k/2) := by
  unfold code
  have := bit_le x 0
  have := bit_le x (2-k%2)
  have := pack_lt x (1+k%2) (k/2)
  omega

private theorem factor {m : Nat} (p : 0<m) (small : m<2^k) :
    ∃ d<k, ∃ b, m=2^d*(2*b+1) := by
  induction k generalizing m with
  | zero => simp at small; omega
  | succ k ih =>
    rw [Nat.pow_succ'] at small
    rcases Nat.mod_two_eq_zero_or_one m with e|e
    · obtain ⟨d,h,b,v⟩ := ih (m:=m/2) (by omega) (by omega)
      refine ⟨d+1,by omega,b,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← v]; omega
    · exact ⟨0,by omega,m/2,by simp; omega⟩

theorem distinguish (lt : x<y) (hy : y<2^k) :
    ∃ i<k, bit x i≠bit y i := by
  obtain ⟨d,h,b,v⟩ := factor (m:=y-x) (k:=k) (by omega) (by omega)
  have := (first_difference (x:=x) (y:=y) (d:=d) (b:=b) (by omega)).2
  exact ⟨d,h,by omega⟩

theorem injective (lx : x<2^k) (ly : y<2^k)
    (cx : Candidate k x) (cy : Candidate k y) (e : code k x = code k y) :
    x=y := by
  unfold code at e
  obtain ⟨u,c⟩ := cx
  obtain ⟨v,d⟩ := cy
  have := bit_le x 0
  have := bit_le y 0
  have eq : pack x (1+k%2) (k/2) = pack y (1+k%2) (k/2) := by omega
  have all (i : Nat) (hi : i<k) : bit x i=bit y i := by
    by_cases z : i=0
    · subst i; omega
    by_cases t : i=2-k%2
    · subst i; omega
    by_cases h : i%2=k%2
    · rw [c i hi (by omega) h,d i hi (by omega) h]
    obtain ⟨j,hj,rfl⟩ : ∃ j<k/2, i=1+k%2+2*j :=
      ⟨(i-1-k%2)/2,by omega,by omega⟩
    exact unpack eq j hj
  rcases Nat.lt_trichotomy x y with h|h|h
  · obtain ⟨i,hi,f⟩ := distinguish h ly
    exact (f (all i hi)).elim
  · exact h
  · obtain ⟨i,hi,f⟩ := distinguish h lx
    exact (f (all i hi).symm).elim

/-- With the home test in hand only outward access to a positive
loop remains. One can use any loop, including a nine-pair witness. -/
theorem affordable (hk : 5≤k) (test : Test k)
    {a b w : Int} (start : Path (2^k) 0 x a) (lx : x<2^k)
    (out : Path (2^k) 0 y b) (ly : y<2^k)
    (gain : Path (2^k) y y w) (pos : 0<w) : Affordable (2^k) x a := by
  have home := (all_iff hk).mpr test
  obtain ⟨v,back⟩ := home y ly
  exact (split start).mpr ⟨home x lx,y,_,v,_,out,back,gain,pos⟩

end SmallMachineHome
