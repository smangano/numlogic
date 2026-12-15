import SmallMachineReturnFork
import SmallMachinePowerOrder

/-!
# The first different wire determines a residue of the remaining odd count

After d pairs, compare two runs which differed at their first control.
Both still have k−2d prescribed input parities. Removing this common
suffix by ordinary shortcut steps multiplies the normalized difference
by three once for each odd input in that suffix.
-/
namespace SmallMachineForkOrder
open SmallMachineSingle SmallMachineSingleTime SmallMachineDelayed
open SmallMachineProgram SmallMachineReserve SmallMachinePairCarry
open SmallMachineSpacing SmallMachineThin

variable {k x d a b y n : Nat}

private theorem skip (x i n : Nat) :
    bit (finish x n) i = bit x (n+i) := by
  induction n generalizing x with
  | zero => simp [finish]
  | succ n ih => rw [finish,ih,Nat.succ_add,bit]

private theorem reduced (x n i : Nat) (hi : i<n) :
    bit (x%2^n) i=bit x i := by
  have e := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (show i+1≤n by omega))
  exact (actual_bit (x:=x%2^n) (t:=i) (k:=n) 0 hi rfl).symm.trans (actual_bit 0 hi e)

theorem recover (same : ∀ i<n, bit x i=bit y i) : x%2^n=y%2^n := by
  have lt (v : Nat) := Nat.mod_lt v (Nat.pow_pos (by decide : 0<2) (n:=n))
  have e (i : Nat) (hi : i<n) : bit (x%2^n) i=bit (y%2^n) i := by
    rw [reduced _ _ _ hi,reduced _ _ _ hi,same i hi]
  rcases Nat.lt_trichotomy (x%2^n) (y%2^n) with h|h|h
  · obtain ⟨i,l,g⟩ := SmallMachineHome.distinguish h (lt y)
    exact False.elim (g (e i l))
  · exact h
  · obtain ⟨i,l,g⟩ := SmallMachineHome.distinguish h (lt x)
    exact False.elim (g (e i l).symm)

/-- The shortened runs at the two arms use a = wire k x and 1−a. -/
def arm (k x a d : Nat) := run k (d-1) (pair (2^k) x a)
def mark (k x a d : Nat) := finish (arm k x a d) (k-2*d)
def remaining (k x d : Nat) := ones (finish x (2*d)) (k-2*d)

private theorem read (hk : 5≤k) (lt : x<2^k) (hd : 2≤d)
    (room : 2*d≤k) (a i : Nat) (hi : i≤k-2*d) :
    bit (arm k x a d) i = if i=k-2*d then delayedBit k x a else bit x (2*d+i) := by
  obtain ⟨p,l⟩ := valid (x:=pair (2^k) x a) (pair_lt lt) (d-1)
  rw [arm,fixed hk p (by omega),l]
  split
  · rw [show 2*(d-1)+i=k-2 by omega,inserted hk]
  · rw [shift_bit (by omega) _ _ _ (by omega),if_neg (by omega)]
    congr 1; omega

private theorem sameCount (hk : 5≤k) (lt : x<2^k) (hd : 2≤d)
    (room : 2*d≤k) (a : Nat) :
    ones (arm k x a d) (k-2*d) = remaining k x d := by
  unfold remaining
  generalize h : k-2*d=n
  have e (m : Nat) (hm : m≤n) : ones (arm k x a d) m=ones (finish x (2*d)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [(last _ m).2.1,(last (finish x (2*d)) m).2.1,ih (by omega),
          ← (last _ m).2.2,← (last (finish x (2*d)) m).2.2,
          read hk lt hd room a m (by omega),if_neg (by omega),skip]
  exact e n (Nat.le_refl _)

/-- Sort the arms by their residue after d pairs. The resulting unsigned
gap, in units of 2^(k−2d), is odd and gives the exact difference of marks. -/
theorem separate (hk : 5≤k) (lt : x<2^k) (hd : 2≤d)
    (room : 2*d≤k) (ha : a<2) (hb : b<2) (dif : a≠b)
    (le : arm k x a d ≤ arm k x b d) :
    ∃ u, u%2=1 ∧ arm k x b d = arm k x a d + 2^(k-2*d)*u ∧
      mark k x b d = mark k x a d + 3^remaining k x d*u := by
  have eq : arm k x a d % 2^(k-2*d)=arm k x b d % 2^(k-2*d) := by
    apply recover
    intro i hi
    rw [read hk lt hd room _ i (by omega),read hk lt hd room _ i (by omega),if_neg (by omega),if_neg (by omega)]
  have ne : mark k x a d%2 ≠ mark k x b d%2 := by
    have v := (last x k).2.2
    rw [mark,mark,← (last _ _).2.2,← (last (arm k x b d) _).2.2,
        read hk lt hd room _ _ (Nat.le_refl _),read hk lt hd room _ _ (Nat.le_refl _),
        if_pos rfl,if_pos rfl,delay_formula _ _ _ ha,delay_formula _ _ _ hb]
    split <;> split <;> omega
  let q := 2^(k-2*d)
  let u := arm k x b d/q - arm k x a d/q
  have add : arm k x b d = arm k x a d + 2^(k-2*d)*u := by
    have t := Nat.mul_le_mul_left q (Nat.div_le_div_right (c:=q) le)
    have s := Nat.mod_add_div (arm k x a d) q
    have r := Nat.mod_add_div (arm k x b d) q
    change _ = _ + q*u
    change _ % q = _ % q at eq
    unfold u; rw [Nat.mul_sub]
    omega
  have g : mark k x b d = mark k x a d + 3^remaining k x d*u := by
    rw [mark,mark,add,(SmallMachineDelayed.transport _ _ _).2,sameCount hk lt hd room]
  refine ⟨u,?_,add,g⟩
  rw [g,Nat.add_mod,Nat.mul_mod] at ne
  by_cases h : u%2=0
  · simp [h] at ne
  · omega

private theorem compose (k x m n : Nat) : run k (m+n) x=run k n (run k m x) := by
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add,run,run,ih]

/-- The mark for A starts one bit before A at odd width, exactly on A
at even width. The theorem reads the portion from the child. -/
theorem readA (hk : 5≤k) (hd : 2≤d) (room : 2*d+2≤k)
    (i : Nat) (hi : k%2+i<2*d) :
    bit (mark k x (wire k x) d) (k%2+i)=bit (A k x) i := by
  have e : A k x=run k (L k-d) (arm k x (wire k x) d) := by
    rw [arm,← compose,show d-1+(L k-d)=L k-1 by unfold L; omega]
    conv => lhs; unfold A; rw [show L k=L k-1+1 by unfold L; omega,run]
    rfl
  rw [mark,skip,e,SmallMachineSingle.transport hk _ _ _ (by unfold L; omega)]
  congr 1; unfold L; omega

/-- The mark for B starts one or two bits past the start of B. -/
theorem readB (hk : 5≤k) (hd : 2≤d) (room : 2*d+2≤k)
    (i : Nat) (hi : i<2*d) :
    bit (mark k x (1-wire k x) d) i=bit (B k x) (2-k%2+i) := by
  have e : B k x=run k (L k-d-1) (arm k x (1-wire k x) d) := by
    rw [arm,← compose,show d-1+(L k-d-1)=L k-2 by unfold L; omega]; rfl
  rw [mark,skip,e,SmallMachineSingle.transport hk _ _ _ (by unfold L; omega)]
  congr 1; unfold L; omega

/-- Compare two forks, possibly of different widths. Equal normalized
gaps and equal delayed words force one exponent class. -/
theorem lock {u v s t p q r w : Nat} (hd : 2≤d)
    (hu : u%2=1) (same : u=v) (g : q=p+3^s*u) (h : w=r+3^t*v)
    (lo : ∀ i<2*d, bit p i=bit r i) (hi : ∀ i<2*d, bit q i=bit w i) :
    s % 4^(d-1)=t % 4^(d-1) := by
  subst v
  have a := recover lo
  have b := recover hi
  rw [Nat.pow_mul,show (2:Nat)^2=4 by decide] at a b
  obtain ⟨i,j,a⟩ := Nat.mod_eq_mod_iff.mp a
  obtain ⟨l,m,b⟩ := Nat.mod_eq_mod_iff.mp b
  apply SmallMachinePowerOrder.lock hd hu
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨l+j,m+i,by rw [Nat.add_mul,Nat.add_mul]; omega⟩

end SmallMachineForkOrder
