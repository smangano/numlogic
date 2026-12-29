import OELGrouping
import SmallMachine1494Top

/-!
# A finite cover by high binary prefixes for all starts of the 1494 scanner

This implements the free scan in §1 of notes/1494-speed.md. A prefix p
denotes any input x whose highest digits are p, with at least as many
unread low bits as ticks remaining. The incoming scanner state is arbitrary.
After each tick the cover may forget additional low bits. It must cover
every successor that made the requested move, for all three arrival states.
-/

namespace Guarded1494
open SmallMachineSlow
open SmallMachine1494Top
open OELGrouping

theorem digits (x : Nat) : SmallMachineRegular.width x = width x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; rw [SmallMachineRegular.width, if_pos rfl, width_zero]
    rw [width_step h, SmallMachineRegular.width, if_neg h, ih (x/2) (by omega)]

/-- The code uses this scanner with a fixed, possibly different, start. -/
def UsesScanner (c : Nat) : Prop :=
  ∃ q : State, ∀ x, tick c x = scan 1494 q x / 2

theorem baseScanner : UsesScanner 1494 := ⟨0, fun _ => rfl⟩

variable {c : Nat}

theorem signed (x : Nat) :
    gain c x = (width (tick c x) : Int) - width x := by
  rw [gain, digits, digits]

private theorem drop_width (x n : Nat) : width (x / 2^n) = width x - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have half (y : Nat) : width (y/2) = width y - 1 := by
      by_cases z : y = 0
      · subst y; rfl
      have := width_step z
      omega
    rw [half, ih]
    omega

private theorem cut (x n : Nat) (q : State) :
    ∃ r, scan 1494 q x / 2^n = scan 1494 r (x / 2^n) := by
  induction n generalizing x q with
  | zero => exact ⟨q, by simp⟩
  | succ n ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have e : scan 1494 q x / 2 = scan 1494 (next 1494 q (low x)) (x/2) := by
      rw [scan_step (by decide +kernel)]
      have : out 1494 q (low x) < 2 := Nat.mod_lt _ (by decide)
      omega
    rw [e]
    exact ih _ _

/-- At least two retained input bits suffice to make the high output nonempty.
The full tick drops a low bit whereas the raw high scan keeps its low bit. -/
private theorem project (hs : UsesScanner c) {x n p : Nat}
    (hp : x / 2^(n+1) = p) (big : 2 ≤ width p) :
    ∃ q, tick c x / 2^n = scan 1494 q p ∧
      gain c x = (width (scan 1494 q p) : Int) - width p - 1 := by
  obtain ⟨start, step⟩ := hs
  obtain ⟨q,eq⟩ := cut x (n+1) start
  rw [hp, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at eq
  rw [← step] at eq
  refine ⟨q, eq, ?_⟩
  have before := congrArg width hp
  rw [drop_width] at before
  have pos : p ≠ 0 := by intro e; rw [e, width_zero] at big; omega
  have move := (scan_move pos q).1
  have after := congrArg width eq
  rw [drop_width] at after
  rw [signed]
  omega

namespace Prefix

def covered (xs : List Nat) (y : Nat) : Bool :=
  xs.any fun p => y / 2^(width y - width p) == p

def layer (i : Int) (xs ys : List Nat) : Bool :=
  xs.all fun p => decide (2 ≤ width p) && (List.finRange 3).all fun q =>
    let y := scan 1494 q p
    ((width y : Int) - width p - 1 != i) || covered ys y

def front (rows : List (List Nat)) := rows.headD []

def valid : List Int → List (List Nat) → Bool
  | [], rows => rows.isEmpty
  | _ :: _, [] => false
  | i :: w, xs :: rows => layer i xs (front rows) && valid w rows

/-- Initial cover test for every possible leading 1 followed by k bits. -/
def initial (k : Nat) (rows : List (List Nat)) : Bool :=
  (List.range' (2^k) (2^k)).all (covered (front rows))

private theorem extend {xs : List Nat} {x n : Nat} (h : covered xs (x / 2^n)) :
    ∃ d, n ≤ d ∧ x / 2^d ∈ xs := by
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp h
  simp only [beq_iff_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add] at eq
  exact ⟨_,Nat.le_add_right _ _, eq.symm ▸ hp⟩

private theorem blocks (hs : UsesScanner c) {w : List Int} {rows : List (List Nat)} (ok : valid w rows)
    {x d : Nat} (h : x / 2^d ∈ front rows) (budget : w.length ≤ d) (t : Nat) :
    trace c x t ≠ w := by
  induction w generalizing rows x d t with
  | nil =>
    cases rows <;> simp [valid,front] at ok h
  | cons i w ih =>
    cases rows with
    | nil => contradiction
    | cons xs rows =>
      cases t with
      | zero => simp [trace]
      | succ t =>
        cases d with
        | zero => simp at budget
        | succ n =>
          simp only [valid, Bool.and_eq_true] at ok
          intro e
          obtain ⟨move, tail⟩ := List.cons.inj e
          obtain ⟨big,check⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 _ h)
          obtain ⟨q,eq,weight⟩ := project hs (x := x) (n := n) rfl (of_decide_eq_true big)
          have hit := List.all_eq_true.mp check q (List.mem_finRange _)
          simp only [← weight, move, bne_self_eq_false, Bool.false_or] at hit
          rw [← eq] at hit
          obtain ⟨d,hd,mem⟩ := extend hit
          exact ih ok.2 mem (by simp at budget; omega) t tail

/-- The threshold is inclusive. All lengths t are allowed by the interface. -/
theorem excludesFor (hs : UsesScanner c) {k : Nat} {w : List Int} {rows : List (List Nat)}
    (start : initial k rows) (ok : valid w rows)
    (x t : Nat) (hx : k + 1 + w.length ≤ SmallMachineRegular.width x) :
    trace c x t ≠ w := by
  rw [digits] at hx
  let n := width x - (k+1)
  have len : width (x / 2^n) = k+1 := by rw [drop_width]; unfold n; omega
  have lo : 2^k ≤ x / 2^n := Nat.le_of_not_gt fun lt => by
    have := width_le_iff.mpr lt
    omega
  have hi : x / 2^n < 2^k + 2^k := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact width_le_iff.mp (Nat.le_of_eq len)
  have hit := List.all_eq_true.mp start _ (List.mem_range'_1.mpr ⟨lo,hi⟩)
  obtain ⟨d,hd,mem⟩ := extend hit
  exact blocks hs ok mem (by unfold n at hd; omega) t

/-- Original interface used by the archived and generated 1494 proofs. -/
theorem excludes {k : Nat} {w : List Int} {rows : List (List Nat)}
    (start : initial k rows) (ok : valid w rows)
    (x t : Nat) (hx : k + 1 + w.length ≤ SmallMachineRegular.width x) :
    trace 1494 x t ≠ w :=
  excludesFor baseScanner start ok x t hx

end Prefix
end Guarded1494
