import SmallMachineUTrace
import SmallMachineUFromEnvelope

/-!
# Detecting a strict width drop from a parity record

One counter records the current excess over the original width. Its first
underflow sets a permanent alarm. A finite implementation can instead
declare permanent failure on overflow. The global width bound ensures
that no overflow occurs on seeds within its design range.
-/

namespace SmallMachineU
open SmallMachineRegular

/-- Progress at or before tick t, including drops followed by a rebound. -/
def Fell (x t : Nat) : Prop := ∃ i ≤ t, width (orbit x i) < width x

theorem fell_succ (x t : Nat) :
    Fell x (t+1) ↔ Fell x t ∨ width (orbit x (t+1)) < width x := by
  constructor
  · rintro ⟨i,le,drop⟩
    by_cases h : i ≤ t
    · exact Or.inl ⟨i,h,drop⟩
    · rw [show i = t+1 by omega] at drop
      exact Or.inr drop
  · rintro (⟨i,le,drop⟩|drop)
    · exact ⟨i,by omega,drop⟩
    · exact ⟨t+1,Nat.le_refl _,drop⟩

/-- Some k is a live counter. None is the absorbing alarm.
One unit update and a zero test suffice at every tick. -/
def counterStep : Option Nat → Bool → Option Nat
  | none, _ => none
  | some k, true => some (k+1)
  | some 0, false => none
  | some (k+1), false => some k

private def countRun (x t : Nat) := (trace x t).foldl counterStep (some 0)

private theorem count_succ (x t : Nat) :
    countRun x (t+1) = counterStep (countRun x t) (decide (orbit x t % 2 = 1)) := by
  simp [countRun, trace_succ, List.foldl_append]

private theorem invariant {x : Nat} (hx : 0 < x) (t : Nat) :
    (countRun x t = none ∧ Fell x t) ∨
    (∃ k, countRun x t = some k ∧ ¬Fell x t ∧ width (orbit x t) = width x + k) := by
  induction t with
  | zero =>
    exact Or.inr ⟨0,rfl,by simp [Fell,orbit],rfl⟩
  | succ t ih =>
    rw [count_succ, fell_succ]
    rcases ih with ⟨ring,drop⟩ | ⟨k,live,safe,ht⟩
    · rw [ring]
      exact Or.inl ⟨rfl,Or.inl drop⟩
    have after := clock hx (t+1)
    have before := clock hx t
    rw [ones] at after
    rw [live]
    rcases Nat.mod_two_eq_zero_or_one (orbit x t) with even|odd
    · rw [even,decide_eq_false (by decide : ¬(0:Nat) = 1)]
      cases k with
      | zero => exact Or.inl ⟨rfl,Or.inr (by omega)⟩
      | succ k => exact Or.inr ⟨k,rfl,by simp [safe]; omega,by omega⟩
    · rw [odd,decide_eq_true rfl]
      exact Or.inr ⟨k+1,rfl,by simp [safe]; omega,by omega⟩

theorem counter_iff {x : Nat} (hx : 0 < x) (t : Nat) :
    (trace x t).foldl counterStep (some 0) = none ↔ Fell x t := by
  change countRun x t = none ↔ _
  rcases invariant hx t with ⟨ring,drop⟩ | ⟨_,live,safe,_⟩
  · exact iff_of_true ring drop
  · simp [live,safe]

theorem counter_complete {x : Nat} (hx : 1 < x) :
    ∃ t, (trace x t).foldl counterStep (some 0) = none := by
  have pos : 0 < x := by omega
  obtain ⟨t,hit⟩ := from_envelope pos
  have := width_pos.mpr pos
  have := width_one pos
  refine ⟨t,(counter_iff pos t).mpr ⟨t,Nat.le_refl _,?_⟩⟩
  rw [hit, (width_one (show 0 < 1 by decide)).mpr rfl]
  omega

/-- The finite monitor has n+1 live states, a success state and a dead state. -/
def capStart (n : Nat) : Fin (n+3) := ⟨0,by omega⟩
def capRing (n : Nat) : Fin (n+3) := ⟨n+1,by omega⟩
def capDead (n : Nat) : Fin (n+3) := ⟨n+2,by omega⟩

private def encode (n : Nat) : Option Nat → Fin (n+3)
  | none => capRing n
  | some k => if h : k ≤ n then ⟨k,by omega⟩ else capDead n

private def decode (n : Nat) (q : Fin (n+3)) : Option Nat :=
  if q.val ≤ n then some q.val else none

/-- Overflow is permanent. Forgetting it could lead to a false success. -/
def capStep (n : Nat) (q : Fin (n+3)) (b : Bool) : Fin (n+3) :=
  if q = capDead n then capDead n else encode n (counterStep (decode n q) b)

/-- Only growth before the first drop can cause overflow. -/
private def room (n x t : Nat) : Prop :=
  ∀ i ≤ t, ¬Fell x i → width (orbit x i) ≤ width x + n

private theorem room_succ {n x t : Nat} (h : room n x t)
    (last : ¬Fell x (t+1) → width (orbit x (t+1)) ≤ width x + n) :
    room n x (t+1) := by
  intro i le
  by_cases prev : i ≤ t
  · exact h i prev
  rw [show i = t+1 by omega]
  exact last

private theorem cap_agrees (n : Nat) {x : Nat} (hx : 0 < x) (t : Nat) :
    let q := (trace x t).foldl (capStep n) (capStart n)
    (q = capDead n ∧ ¬room n x t) ∨
    (q ≠ capDead n ∧ decode n q = countRun x t ∧ room n x t) := by
  induction t with
  | zero =>
    right
    refine ⟨?_,by simp [decode,capStart,countRun,trace],?_⟩
    · intro h
      have bad : 0 = n+2 := congrArg Fin.val h
      omega
    · intro i le _
      rw [show i = 0 by omega,orbit]
      omega
  | succ t ih =>
    simp only [trace_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rcases ih with ⟨dead,large⟩ | ⟨ok,eq,h⟩
    · exact Or.inl ⟨by rw [capStep,if_pos dead],
        fun a => large (fun i le => a i (by omega))⟩
    rw [capStep,if_neg ok,eq,←count_succ]
    rcases invariant hx (t+1) with ⟨alarm,drop⟩ | ⟨k,live,safe,size⟩
    · rw [alarm]
      exact Or.inr ⟨by simp [encode,capRing,capDead], by simp [encode,decode,capRing],
        room_succ h (fun no => False.elim (no drop))⟩
    rw [live,encode]
    by_cases small : k ≤ n
    · rw [dif_pos small]
      refine Or.inr ⟨?_,by simp [decode,small],room_succ h (by omega)⟩
      intro h
      have bad : k = n+2 := congrArg Fin.val h
      omega
    · rw [dif_neg small]
      refine Or.inl ⟨rfl,?_⟩
      intro bound
      have := bound (t+1) (Nat.le_refl _) safe
      omega

/-- The capped implementation remains sound on all positive inputs. -/
theorem cap_sound (n : Nat) {x : Nat} (hx : 0 < x) (t : Nat) :
    (trace x t).foldl (capStep n) (capStart n) = capRing n → Fell x t := by
  intro ring
  have agree := cap_agrees n hx t
  rw [ring] at agree
  rcases agree with ⟨bad,_⟩ | ⟨_,good,_⟩
  · simp [capRing,capDead] at bad
  · apply (counter_iff hx t).mp
    change countRun x t = none
    rw [← good]
    simp [decode,capRing]

/-- The cap may be much smaller than the input width. It need only cover
the largest excess seen before the first strict drop. -/
theorem cap_complete_excess (n : Nat) {x : Nat} (hx : 1 < x)
    (hw : ∀ i, ¬Fell x i → width (orbit x i) ≤ width x + n) :
    ∃ t, (trace x t).foldl (capStep n) (capStart n) = capRing n := by
  obtain ⟨t,hit⟩ := counter_complete hx
  change countRun x t = none at hit
  refine ⟨t,?_⟩
  rcases cap_agrees n (by omega : 0 < x) t with ⟨_,bad⟩ | ⟨alive,good,_⟩
  · exact False.elim (bad (fun i _ => hw i))
  · rw [hit, decode] at good
    have notDead : ((trace x t).foldl (capStep n) (capStart n)).val ≠ n+2 :=
      fun e => alive (Fin.ext e)
    apply Fin.ext
    simp only [capRing, Fin.val_mk]
    split at good <;> first | contradiction | omega

/-- Exact success criterion even if all future parity readings are available. -/
theorem cap_iff_excess (n : Nat) {x : Nat} (hx : 1 < x) :
    (∃ t, (trace x t).foldl (capStep n) (capStart n) = capRing n) ↔
    ∀ i, ¬Fell x i → width (orbit x i) ≤ width x + n := by
  refine ⟨?_, cap_complete_excess n hx⟩
  rintro ⟨t,hit⟩ i safe
  have pos : 0 < x := by omega
  obtain ⟨j,le,drop⟩ := cap_sound n pos t hit
  have bound : i ≤ t := Nat.le_of_not_gt (fun h => safe ⟨j,by omega,drop⟩)
  have agree := cap_agrees n pos t
  rw [hit] at agree
  rcases agree with ⟨bad,_⟩ | ⟨_,_,good⟩
  · simp [capRing,capDead] at bad
  · exact good i bound safe

/-- In particular every input within the advertised width range succeeds. -/
theorem cap_complete (n : Nat) {x : Nat} (hx : 1 < x) (hw : width x ≤ n) :
    ∃ t, (trace x t).foldl (capStep n) (capStart n) = capRing n := by
  refine cap_complete_excess n hx ?_
  intro i _
  have := Envelope.envelope_width (by omega : 0 < x) i
  omega

end SmallMachineU
