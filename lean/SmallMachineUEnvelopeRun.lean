import SmallMachineUEnvelope

/-!
# Finite control and one counter on two synchronized tracks

Each transition consumes one column. A paired column can raise the
counter by one. A name-only column lowers it by one, saturating at zero.
A word-only column leaves the counter unchanged. Once any padding
appears, every remaining column has the same padded track. Therefore
a run can change counter direction at most once. The only zero test
is at the end. This restricted model suffices for the envelope.
-/

namespace SmallMachineU.Envelope

structure OneTurn (α Q : Type) where
  controls : List Q
  complete : ∀ s, s ∈ controls
  start : Q
  both : Q → α → Bool → List (Q × Bool)
  nameOnly : Q → α → List Q
  bitOnly : Q → Bool → List Q
  final : Q → Bool

variable {α Q : Type}

def OneTurn.run (D : OneTurn α Q) (s : Q) (c : Nat) : List α → List Bool → Prop
  | [], [] => D.final s = true ∧ c = 0
  | a::as, [] => ∃ t ∈ D.nameOnly s a, D.run t (c-1) as []
  | [], b::bs => ∃ t ∈ D.bitOnly s b, D.run t c [] bs
  | a::as, b::bs =>
    ∃ r ∈ D.both s a b, D.run r.1 (c+r.2.toNat) as bs
termination_by name word => name.length + word.length

def OneTurn.Accepts (D : OneTurn α Q) (name : List α) (x : Nat) : Prop :=
  D.run D.start 0 name (bits x)

deriving instance DecidableEq for Prefix

inductive Control where
  | start
  | search (p : Prefix)
  | alt (check : Bool)
  deriving DecidableEq

private def allControls : List Control :=
  [.start,.alt false,.alt true,
   .search ⟨false,false,false⟩,.search ⟨false,false,true⟩,
   .search ⟨false,true,false⟩,.search ⟨false,true,true⟩,
   .search ⟨true,false,false⟩,.search ⟨true,false,true⟩,
   .search ⟨true,true,false⟩,.search ⟨true,true,true⟩]

private theorem complete : ∀ s, s ∈ allControls := by
  rintro (_ | ⟨a,b,c⟩ | d)
  · decide
  · cases a <;> cases b <;> cases c <;> decide
  · cases d <;> decide

private def searchStep (p : Prefix) (b : Bool) : List (Control × Bool) :=
  let t := advance p b
  if t.here then [(.alt true,true),(.search t,true)] else [(.search t,true)]

private def altStep (check b : Bool) : List (Control × Bool) :=
  if check && b then [] else [(.alt (!check),false)]

def machine : OneTurn Unit Control where
  controls := allControls
  complete := complete
  start := .start
  both s _ b := match s with
    | .start => altStep true b ++ searchStep init b
    | .alt check => altStep check b
    | .search p => searchStep p b
  nameOnly s _ := [s]
  bitOnly _ _ := []
  final s := match s with
    | .alt _ => true
    | _ => false

theorem eleven_controls : machine.controls.length = 11 := rfl

private theorem no_bits (s : Control) (j c : Nat) :
    machine.run s c (List.replicate j ()) [] ↔ machine.final s = true ∧ pay j c := by
  induction j generalizing c with
  | zero => rw [List.replicate_zero,OneTurn.run,pay]
  | succ j ih =>
    rw [List.replicate_succ,OneTurn.run,pay]
    change (∃ t ∈ [s], machine.run t (c-1) (List.replicate j ()) []) ↔ _
    simp [ih]

private theorem run_alt (check : Bool) (w : List Bool) (j c : Nat) :
    machine.run (.alt check) c (List.replicate j ()) w ↔ alternating w j check c := by
  induction w generalizing j check with
  | nil => rw [no_bits,alternating]; exact and_iff_right rfl
  | cons b bs ih =>
    cases j with
    | zero => rw [List.replicate_zero,OneTurn.run,alternating]; simp [machine]
    | succ j =>
      rw [List.replicate_succ,OneTurn.run,alternating]
      change (∃ r ∈ altStep check b, machine.run r.1 (c+r.2.toNat) (List.replicate j ()) bs) ↔ _
      cases check <;> cases b <;> simp [altStep,ih]

private theorem run_search (p : Prefix) (w : List Bool) (j c : Nat) :
    machine.run (.search p) c (List.replicate j ()) w ↔ seek w j p c := by
  induction w generalizing j p c with
  | nil => rw [no_bits,seek]; simp [machine]
  | cons b bs ih =>
    cases j with
    | zero => rw [List.replicate_zero,OneTurn.run,seek]; simp [machine]
    | succ j =>
      rw [List.replicate_succ,OneTurn.run,seek]
      change (∃ r ∈ searchStep p b, machine.run r.1 (c+r.2.toNat) (List.replicate j ()) bs) ↔ _
      cases h : (advance p b).here <;> simp [searchStep,h,run_alt,ih,or_and_right,exists_or]

private theorem run_start (j : Nat) (w : List Bool) :
    machine.run .start 0 (List.replicate j ()) w ↔ accepts j w := by
  cases w with
  | nil => rw [no_bits]; simp [accepts,machine]
  | cons b bs =>
    rw [accepts,and_iff_right (List.cons_ne_nil _ _),← run_alt,← run_search]
    cases j with
    | zero =>
      rw [List.replicate_zero,OneTurn.run,OneTurn.run,OneTurn.run]
      simp [machine]
    | succ j =>
      rw [List.replicate_succ,OneTurn.run,OneTurn.run,OneTurn.run]
      simp [machine,or_and_right,exists_or]

theorem machine_iff (j x : Nat) :
    machine.Accepts (List.replicate j ()) x ↔ Cover j x :=
  (run_start j (bits x)).trans (accepts_iff j x)

end SmallMachineU.Envelope
