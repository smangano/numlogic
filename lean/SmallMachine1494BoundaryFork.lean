import SmallMachine1494BoundaryLocal
import SmallMachine1494BoundaryWitness

/-!
# Why a universal 17-cell window cannot certify boundary B

C16 and C28 force two bottom words with a common 16-bit block beginning
at phase 22. Switch between these words every 48 ticks at that phase.
Even a test that knows the absolute position must allow every 17-cell
window of the splice. The splice fails the required 48-tick symmetry.

The splice is a witness against local invariants only. We do not claim
that it extends into a cycle. See SmallMachine1494BoundarySplice.py.
-/

namespace SmallMachine1494BoundaryFork
open ScannerDuality (steps)
open SmallMachine1494BoundaryInvariant
open SmallMachine1494BoundaryWitness (B)
open SmallMachine1494BoundaryLocal (Accept)

def C16 : Nat := 0x1628d6bcf78df998da6b6517c583f76f63da37d333a5b0d2ee8331869f10
def C28 : Nat := 0x2c51ad79ef1bf331b4d6ca2f8b07eedec7b46fa14a1567237b891ad3aaf7d3f7c38addc6124779fff54edf10

def left : Column := column C16 0
def right : Column := column C28 0

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

theorem return16 : steps M.tick C16 24 = C16 := by decide +kernel
theorem return28 : steps M.tick C28 24 = C28 := by decide +kernel

private theorem check : ∀ i : Fin 24,
    column C16 143 i.val = B i.val ∧ column C28 256 i.val = B i.val ∧
    ((i.val+2)%24 < 16 → left i.val = right i.val) ∧
    (i.val = 14 → left i.val ≠ right i.val) := by decide +kernel

private theorem reduce {x : Nat} (ret : steps M.tick x 24 = x) (h t : Nat) :
    column x h t = column x h (t%24) := by
  unfold column
  rw [ScannerDuality.Scanner.cycle_steps ret t]

theorem match16 : column C16 143 = B := by
  funext t
  rw [reduce return16]
  exact (check ⟨t%24,by omega⟩).1.trans (by simp [B])

theorem match28 : column C28 256 = B := by
  funext t
  rw [reduce return28]
  exact (check ⟨t%24,by omega⟩).2.1.trans (by simp [B])

theorem overlap (t : Nat) (h : (t+2)%24 < 16) : left t = right t := by
  rw [left,right,reduce return16,reduce return28]
  exact (check ⟨t%24,by omega⟩).2.2.1 (by change (t%24+2)%24 < 16; omega)

private theorem same {t u : Nat} (e : t%24 = u%24) :
    left t = left u ∧ right t = right u := by
  unfold left right
  rw [reduce return16 0 t,reduce return16 0 u,reduce return28 0 t,reduce return28 0 u,e]
  exact ⟨rfl,rfl⟩

/-- Use C16 at phases 22 through 69 modulo 96, and C28 elsewhere. -/
def splice : Column := fun t => if (t+74)%96 < 48 then left t else right t

theorem cyclic : Cyclic splice := by
  refine ⟨96,by decide,fun t => ?_⟩
  obtain ⟨l,r⟩ := same (t := t+96) (u := t) (by omega)
  rw [splice,splice,l,r,show (t+96+74)%96 = (t+74)%96 by omega]

theorem bottom : Legal splice := by
  intro t
  rw [splice]
  split
  · exact legal C16 t
  · exact legal C28 t

theorem bad : ¬ Repeats splice 48 := by
  intro r
  have e : left (14+48) = right 14 := by
    have := r 14
    rw [splice,splice,if_pos (by decide),if_neg (by decide)] at this
    exact this
  exact (check ⟨14,by decide⟩).2.2.2 rfl
    ((same (t := 14+48) (u := 14) (by decide)).1.symm.trans e)

private theorem seam (t i : Nat) (h : i < 17)
    (cross : ¬ ((t+74)%96 < 48 ↔ (t+i+74)%96 < 48)) :
    (t+i+2)%24 < 16 := by omega

/-- A window that crosses a seam crosses it by at most 16 cells. -/
theorem windows (t : Nat) :
    (∀ i < 17, splice (t+i) = left (t+i)) ∨
    (∀ i < 17, splice (t+i) = right (t+i)) := by
  by_cases l : (t+74)%96 < 48
  · left
    intro i hi
    rw [splice]
    split
    · rfl
    · exact (overlap _ (seam t i hi (by omega))).symm
  · right
    intro i hi
    rw [splice]
    split
    · exact overlap _ (seam t i hi (by omega))
    · rfl

/-- The two completions are forced by backward closure. -/
theorem forced {L : Column → Prop} (I : Invariant B L 48) : L left ∧ L right := by
  constructor
  · apply I.pull (c := column C16 0) (h := 143) ⟨24,by decide,repeats return16 0⟩
    rw [← column_steps,match16]
    exact I.seed
  · apply I.pull (c := column C28 0) (h := 256) ⟨24,by decide,repeats return28 0⟩
    rw [← column_steps,match28]
    exact I.seed

/-- Only the observation on cyclic legal bottoms must be window-local.
It may use the absolute time t, so any clock phase is also allowed. -/
def BottomLocal {α : Type} (k : Nat) (obs : Column → Nat → α) : Prop :=
  ∀ u v, Cyclic u → Legal u → Cyclic v → Legal v → ∀ t,
    (∀ i < k, u (t+i) = v (t+i)) → obs u t = obs v t

theorem no_window {α : Type} {obs : Column → Nat → α} {k : Nat}
    (loc : BottomLocal k obs) (hk : k ≤ 17) :
    ¬ ∃ S, Invariant B (Accept obs S) 48 := by
  rintro ⟨S,I⟩
  obtain ⟨l,r⟩ := forced I
  apply bad (I.safe splice cyclic bottom ?_)
  intro t
  rcases windows t with w|w
  · rw [loc splice left cyclic bottom ⟨24,by decide,repeats return16 0⟩ (legal C16) t
      (fun i hi => w i (by omega))]
    exact l t
  · rw [loc splice right cyclic bottom ⟨24,by decide,repeats return28 0⟩ (legal C28) t
      (fun i hi => w i (by omega))]
    exact r t

def tagged (k : Nat) (c : Column) (t : Nat) : Nat × (Fin k → Cell) :=
  (t%24,fun i => c (t+i.val))

theorem no_tagged {k : Nat} (hk : k ≤ 17) :
    ¬ ∃ S, Invariant B (Accept (tagged k) S) 48 := by
  apply no_window _ hk
  intro u v _ _ _ _ t e
  exact Prod.ext rfl (funext fun i => e i.val i.isLt)

end SmallMachine1494BoundaryFork
