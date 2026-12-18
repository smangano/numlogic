import SmallMachineClosed
import SmallMachineSpacing

/-!
# Width six separates strict and nonnegative running credit

The fifteen residues below contain all permissible endpoints of the
given stem. At credit 1 any step retaining strictly positive credit
stays inside this set with the same credit.
-/

namespace SmallMachineSix
open SmallMachinePairCarry SmallMachineReturns SmallMachineSpacing
open SmallMachineRepay SmallMachineClosed SmallMachineZero

def trap : List Nat := [1,4,5,6,8,10,13,17,20,22,24,26,29,53,56]

def legal (x a : Nat) : Prop := a≠0 ∨ delta 64 x=false

instance (x a : Nat) : Decidable (legal x a) := by unfold legal; infer_instance

def score (x a : Nat) := weight x (nextLow 64 x a)

private theorem invariant : ∀ z : Fin 64, ∀ a : Fin 2, z.val ∈ trap →
    legal z.val a.val → score z.val a.val < 0 ∨
      (score z.val a.val=0 ∧ pair 64 z.val a.val ∈ trap) := by decide +kernel

theorem no_strict {x : Nat} (mem : x ∈ trap) : ¬Protected 64 1 x 1 := by
  suffices ∀ y b, Protected 64 1 y b → y∈trap → b=1 → False from
    fun p => this _ _ p mem rfl
  intro y b p
  induction p with
  | stop => exact fun t => False.elim ((by decide : 0 ∉ trap) t)
  | @step y a b ok lt bit g rest ih =>
    intro t e
    have r : score y a < 0 ∨ (score y a=0 ∧ pair 64 y a ∈ trap) :=
      invariant ⟨y,lt⟩ ⟨a,bit⟩ t g
    have h := rest.initial
    unfold score at r
    rcases r with neg|⟨hz,hm⟩
    · omega
    · exact ih hm (by omega)

theorem stem : check 64 (sample 6).stem 0 62 (-1)=true := by decide +kernel

theorem all_endpoints (a b c : Fin 2) :
    let y := pair 64 62 a.val
    let z := pair 64 y b.val
    let t := pair 64 z c.val
    legal 62 a.val → legal y b.val → legal z c.val →
      score 62 a.val + score y b.val + score z c.val=2 ∧ ¬Protected 64 1 t 1 := by
  have finite : ∀ i j l : Fin 2,
      let y := pair 64 62 i.val
      let z := pair 64 y j.val
      legal 62 i.val → legal y j.val → legal z l.val →
        score 62 i.val + score y j.val + score z l.val=2 ∧
        pair 64 z l.val ∈ trap := by decide +kernel
  intro y z t i j l
  have h := finite a b c i j l
  exact ⟨h.1,no_strict h.2⟩

end SmallMachineSix
