import SmallMachinePairCarry

/-!
# Guarded periodic inputs force alternating support

If the high part stays nonzero, align bit columns at its highest one.
Every high column at odd depth must be zero provided no odd-depth
column is born from a spill at wire zero. The proof covers the moving
boundary where columns can appear and disappear.
-/
namespace SmallMachineHighPhase
open SmallMachineSwitch SmallMachinePairCarry SmallMachineU

variable {Q x p i j d : Nat}

private theorem above (nz : x≠0) (gt : x.log2 < i) : x.testBit i=false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ((Nat.log2_lt nz).mp gt)]
  rfl

private theorem marked (nz : x≠0) (h : x.testBit i=true) : i≤x.log2 := by
  apply Nat.le_of_not_gt
  intro a
  rw [above nz a] at h
  contradiction

/-- A cycle indexed by time, lying at or above the switch throughout. -/
structure Loop (Q p : Nat) where
  x : Nat → Nat
  modulus : 0<Q
  even : Q%2=0
  period : 0<p
  advance : ∀ i, x (i+1)=step Q (x i)
  back : ∀ i, x (i+p)=x i
  nz : ∀ i, x i/Q≠0

namespace Loop
variable (a : Loop Q p)

def h (i : Nat) := a.x i/Q
def top (i : Nat) := (a.h i).log2
def odd (i : Nat) := oddLow Q (a.x i)
def Lit (i d : Nat) := ∃ j, j+d=a.top i ∧ (a.h i).testBit j=true

/-- Spill on the other phase is allowed. -/
def Guard := ∀ i, a.top i%2=0 → spill Q (a.x i)=false

/-- A condition on the single observed wire, with no carry hypothesis. -/
def Bottom := ∀ i, a.top i%2=1 → (a.h i).testBit 0=false

theorem bit0 (i : Nat) :
    (a.h (i+1)).testBit 0=((a.h i).testBit 1 ^^ spill Q (a.x i)) := by
  rw [h,a.advance,high_low a.modulus a.even]
  rfl

theorem bitNext (i j : Nat) :
    (a.h (i+1)).testBit (j+1)=
      ((a.h i).testBit (j+2) ^^ (a.odd i && (a.h i).testBit j && !(a.h i).testBit (j+1))) := by
  rw [h,a.advance,high_cell a.modulus a.even]
  rfl

theorem halve (o : a.odd i=false) :
    a.h (i+1)=a.h i/2 ∧ a.top (i+1)+1=a.top i := by
  have e : (a.x i%Q)%2=0 := by
    simp [odd,oddLow] at o
    omega
  have g : a.h (i+1)=a.h i/2 := by
    rw [h,a.advance,high a.modulus a.even,if_pos e]; rfl
  refine ⟨g,?_⟩
  have n := a.nz i
  have m := a.nz (i+1)
  change a.h i≠0 at n
  change a.h (i+1)≠0 at m
  have t := Nat.testBit_log2 n
  have s := Nat.testBit_log2 m
  change (a.h (i+1)).testBit (a.top (i+1))=true at s
  rw [g,Nat.testBit_div_two] at s
  have h1 : a.top (i+1)+1≤a.top i := marked n s
  have j : a.top i ≠ 0 := by omega
  have q : (a.h (i+1)).testBit (a.top i-1)=true := by
    rw [g,Nat.testBit_div_two, Nat.sub_add_cancel (by omega)]
    exact t
  have h2 : a.top i-1≤a.top (i+1) := marked m q
  omega

theorem grow (o : a.odd i=true) : a.top (i+1)=a.top i+1 := by
  have n : a.h i≠0 := a.nz i
  have m : a.h (i+1)≠0 := a.nz (i+1)
  have q : (a.h (i+1)).testBit (a.top i+1)=true := by
    rw [a.bitNext,o,above n (show a.top i<a.top i+2 by omega),
      above n (show a.top i<a.top i+1 by omega)]
    simp [top,Nat.testBit_log2 n]
  have h1 : a.top i+1≤a.top (i+1) := marked m q
  apply Nat.le_antisymm _ h1
  apply Nat.le_of_not_gt
  intro g
  let j := a.top (i+1)-1
  have h2 : (a.h (i+1)).testBit (j+1)=true := by
    rw [show j+1=a.top (i+1) by unfold j; omega]
    exact Nat.testBit_log2 m
  rw [a.bitNext,above n (show a.top i<j+2 by unfold j; omega),
    above n (show a.top i<j by unfold j; omega)] at h2
  simp at h2

private theorem backward (ok : a.Guard ∨ a.Bottom) (dodd : d%2=1)
    (earlier : ∀ i j, j<d → j%2=1 → ¬a.Lit i j) (b : a.Lit (i+1) d) :
    a.Lit i d ∧ (a.odd i=true → ¬a.Lit i (d-1)) := by
  obtain ⟨j,jtop,lit⟩ := b
  cases o : a.odd i with
  | false =>
    obtain ⟨eq,loss⟩ := a.halve o
    rw [eq,Nat.testBit_div_two] at lit
    exact ⟨⟨j+1,by omega,lit⟩,by simp⟩
  | true =>
    have g := a.grow o
    have f : (a.h i).testBit (j+1)=false := by
      by_cases one : d=1
      · exact above (a.nz i) (show a.top i<j+1 by omega)
      cases e : (a.h i).testBit (j+1)
      · rfl
      exact False.elim (earlier i (d-2) (by omega) (by omega) ⟨j+1,by omega,e⟩)
    cases j with
    | zero =>
      rcases ok with guard|bot
      · rw [a.bit0,guard i (by omega),f] at lit
        contradiction
      · rw [bot (i+1) (by omega)] at lit
        contradiction
    | succ j =>
      rw [a.bitNext,f,o] at lit
      simp at lit
      exact ⟨⟨j,by omega,lit.1⟩,fun _ ⟨k,he,e⟩ => by
        rw [show k=j+1 by omega,lit.2] at e
        contradiction⟩

private theorem everywhere (b : a.Lit i d) (prev : ∀ t, a.Lit (t+1) d → a.Lit t d) :
    ∀ j, a.Lit j d := by
  have periodic (n : Nat) : a.Lit (i+n*p) d := by
    induction n with
    | zero => simpa using b
    | succ n ih =>
      simp only [Lit,top,h,Nat.succ_mul,←Nat.add_assoc,a.back]
      exact ih
  intro j
  have descend (m : Nat) (h : a.Lit (j+m) d) : a.Lit j d := by
    induction m with
    | zero => exact h
    | succ m ih => exact ih (prev (j+m) h)
  have le : j≤i+j*p := by have := Nat.le_mul_of_pos_right j a.period; omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  exact descend m (hm ▸ periodic j)

/-- A visible column which is dark at all growth ticks is always dark.
The strict inequality prevents losing the bit at the bottom. -/
private theorem before (room : ∀ i, d<a.top i) (off : ∀ i, a.odd i=true → ¬a.Lit i d) :
    ∀ i, ¬a.Lit i d := by
  have aux (n i : Nat) (le : a.top i≤n) : ¬ a.Lit i d := by
    induction n generalizing i with
    | zero => have := room i; omega
    | succ n ih =>
      cases o : a.odd i with
      | true => exact off i o
      | false =>
        obtain ⟨eq,loss⟩ := a.halve o
        rintro ⟨j,jt,e⟩
        have := room i
        apply ih (i+1) (by omega)
        refine ⟨j-1,by omega,?_⟩
        rw [eq,Nat.testBit_div_two,Nat.sub_add_cancel (by omega)]
        exact e
  exact fun i => aux (a.top i) i (Nat.le_refl _)

/-- A strictly interior even depth cannot stay dark at all growth ticks. -/
private theorem noDark (n : Nat) (room : ∀ i, 2*n<a.top i)
    (dark : ∀ i, a.odd i=true → ¬a.Lit i (2*n)) : False := by
  induction n with
  | zero =>
    have all := a.before room dark
    exact all 0 ⟨a.top 0,rfl,Nat.testBit_log2 (a.nz 0)⟩
  | succ n ih =>
    have all := a.before room dark
    apply ih (fun i => by have := room i; omega)
    intro i o
    rintro ⟨j,hj,lit⟩
    have := room i
    have f : (a.h i).testBit (j-2)=false := by
      cases e : (a.h i).testBit (j-2)
      · rfl
      exact False.elim (all i ⟨j-2,by omega,e⟩)
    have g := a.grow o
    apply all (i+1)
    refine ⟨j-1,by omega,?_⟩
    rw [show j-1=(j-2)+1 by omega,a.bitNext,f,Nat.sub_add_cancel (by omega),lit]
    simp

/-- Even the columns which dip below the cutoff must vanish at odd depth. -/
private theorem dark_of_either (ok : a.Guard ∨ a.Bottom) (d : Nat) (dodd : d%2=1) (i : Nat) : ¬a.Lit i d := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    intro b
    have prev := fun t => a.backward (i:=t) ok dodd (fun j r h o => ih r h o j)
    have all := a.everywhere b (fun t h => (prev t h).1)
    apply a.noDark (d/2)
    · intro t
      obtain ⟨j,he,_⟩ := all t
      omega
    · intro t o
      rw [show 2*(d/2)=d-1 by omega]
      exact (prev t (all (t+1))).2 o

theorem dark (ok : a.Guard) (d : Nat) (dodd : d%2=1) (i : Nat) : ¬a.Lit i d :=
  a.dark_of_either (.inl ok) d dodd i

/-- The phase of the highest one flips at every tick. -/
theorem phase (i : Nat) : a.top i%2=(a.top 0+i)%2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases o : a.odd i
    · have := (a.halve o).2
      omega
    · have := a.grow o
      omega

private theorem support_of_either (ok : a.Guard ∨ a.Bottom) :
    ∀ i j, (a.h i).testBit j=true → j%2=a.top i%2 := by
  intro i j lit
  have le : j≤a.top i := marked (a.nz i) lit
  apply Classical.byContradiction
  intro ne
  exact a.dark_of_either ok (a.top i-j) (by omega) i ⟨j,by omega,lit⟩

/-- Guarding exactly one phase is equivalent to full alternating support. -/
theorem support_iff : a.Guard ↔
    ∀ i j, (a.h i).testBit j=true → j%2=a.top i%2 := by
  refine ⟨fun ok => a.support_of_either (.inl ok),?_⟩
  intro sp i ev
  have f : (a.h i).testBit 1=false := by
    cases e : (a.h i).testBit 1
    · rfl
    have := sp i 1 e
    omega
  cases e : spill Q (a.x i)
  · rfl
  have z : (a.h (i+1)).testBit 0=true := by
    rw [a.bit0,f,e]; rfl
  have := sp (i+1) 0 z
  have := a.phase i
  have := a.phase (i+1)
  omega

/-- Observing just the lowest wire against the top phase suffices.
A violation of the guard cannot remain hidden on a periodic orbit. -/
theorem bottom_iff : a.Bottom ↔ a.Guard := by
  refine ⟨fun bot => a.support_iff.mpr (a.support_of_either (.inr bot)),?_⟩
  intro guard i odd
  cases e : (a.h i).testBit 0
  · rfl
  have := a.support_iff.mp guard i 0 e
  omega

/-- In particular, at most one phase can have nonzero controls. -/
theorem wires (ok : a.Guard) (i : Nat) (one : a.x i/Q%2=1) : i%2=a.top 0%2 := by
  have lit : (a.h i).testBit 0=true := by simp [Nat.testBit_zero,h,one]
  have := a.support_iff.mp ok i 0 lit
  have := a.phase i
  omega

end Loop

/-- Regardless of whether the cycle ever dips below the switch, controls
on both phases require at least one spill. -/
theorem mixed_requires_spill {x : Nat → Nat} (pos : 0<Q) (even : Q%2=0) (per : 0<p)
    (advance : ∀ t, x (t+1)=step Q (x t)) (back : ∀ t, x (t+p)=x t)
    (ip : x i/Q%2=1) (jp : x j/Q%2=1) (diff : i%2≠j%2) :
    ∃ t, spill Q (x t)=true := by
  apply Classical.byContradiction
  intro ns
  have ok (t : Nat) : spill Q (x t)=false := by
    cases e : spill Q (x t)
    · rfl
    exact False.elim (ns ⟨t,e⟩)
  have nz (t : Nat) : x t/Q≠0 := by
    intro z
    have zeros (n : Nat) : x (t+n)/Q=0 := by
      induction n with
      | zero => exact z
      | succ n ih =>
        rw [← Nat.add_assoc,advance]
        apply Nat.eq_of_testBit_eq
        intro b
        cases b with
        | zero => rw [high_low pos even,ok,ih]; rfl
        | succ b => rw [high_cell pos even,ih]; simp
    have periodic (n : Nat) : x (i+n*p)=x i := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,back,ih]
    have le : t≤i+t*p := by have := Nat.le_mul_of_pos_right t per; omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
    have eq := zeros m
    rw [← hm, periodic] at eq
    omega
  let a : Loop Q p := ⟨x,pos,even,per,advance,back,nz⟩
  have g : a.Guard := fun t _ => ok t
  exact diff ((a.wires g i ip).trans (a.wires g j jp).symm)

/-- A balanced closed walk through 0 at k=6. The columns give the low
residue and the proposed bit on the lowest high wire. -/
def row (i : Fin 16) : Nat × Nat :=
  #[(0,0),(0,1),(32,1),(48,1),(56,0),(28,0),(14,1),(39,1),
    (27,0),(41,0),(62,0),(31,1),(15,0),(23,0),(35,1),(21,1)][i.val]'i.isLt

theorem closed :
    (row 0).1=0 ∧
    ((List.finRange 16).filter (fun i => (row i).1%2==1)).length=8 ∧
    ∀ i : Fin 16, (row i).1 < 64 ∧ (row i).2 < 2 ∧
      nextLow 64 (row i).1 (row i).2=(row (i+1)).1 ∧
      ((row i).2≠0 ∨ delta 64 (row i).1=false) := by
  decide +kernel

/-- No periodic high word can realize even repeated copies of this walk. -/
theorem no_lift {x : Nat → Nat} (per : 0<p)
    (advance : ∀ t, x (t+1)=step 64 (x t)) (back : ∀ t, x (t+p)=x t)
    (track : ∀ t, (x t%64,x t/64%2)=row (Fin.ofNat 16 t)) : False := by
  have b1 : x 1/64%2=1 := congrArg Prod.snd (track 1)
  have b2 : x 2/64%2=1 := congrArg Prod.snd (track 2)
  obtain ⟨t,b⟩ := mixed_requires_spill (by decide) (by decide) per advance back b1 b2 (by decide)
  have ok := (closed.2.2 (Fin.ofNat 16 t)).2.2.2
  rw [←track t] at ok
  rw [(allowed_iff 64 (x t)).mp ok] at b
  contradiction

def sample : List Nat := [65911,164403,279373,697588,348794,174397,263644,131822]

/-- Removing the guard really can allow nonzero controls on both phases. -/
theorem spill_cycle :
    sample.map (step 1024) = sample.tail ++ [65911] ∧
    sample.map (fun x => x/1024) = [64,160,272,681,340,170,257,128] ∧
    sample.map (fun x => x/1024%2) = [0,0,0,1,0,0,1,0] ∧
    sample.map (spill 1024) = [false,false,true,false,false,false,false,false] := by
  decide +kernel

end SmallMachineHighPhase
