import SmallMachineUFront
import SmallMachineUSparse

/-!
# A one-turn counter certificate for the alternative five-state machine

The name j is a unary track, read alongside the canonical low-first word.
The initial state can choose the odd-position phase, or charge one
counter unit per wire up to and including a guessed marker. Its position
is checked by three Boolean flags and the alternating test above it.
The only decrements occur after the binary track runs out.

Every positive input belongs to a finite forward-closed section, with
no waiting time. These bounds prove confinement. They do not by
themselves identify the eventual cycle.
-/

namespace SmallMachineU.Envelope
open SmallMachineRegular

def OddOnly (x : Nat) : Prop := ∀ i, x.testBit (2*i) = false

def Cover (j x : Nat) : Prop := 0 < x ∧
  ((OddOnly x ∧ width x ≤ j) ∨
    ∃ n, n < width x ∧ Guard x n ∧ Clear x n ∧ width x + n + 1 ≤ j)

variable {x j : Nat}

theorem cover_width (h : Cover j x) : width x ≤ j := by
  rcases h.2 with h | ⟨_,_,_,_,le⟩
  · exact h.2
  · omega

theorem lt_of_width_le (w : width x ≤ j) : x < 2^j := by
  induction j generalizing x with
  | zero =>
    have := width_pos (x := x)
    simp only [Nat.pow_zero]
    omega
  | succ j ih =>
    by_cases e : x = 0
    · subst x; exact Nat.two_pow_pos _
    rw [width,if_neg e] at w
    have := ih (x:=x/2) (by omega)
    rw [Nat.pow_succ]
    omega

/-- Every section j lies in a finite interval. -/
theorem cover_lt (h : Cover j x) : x < 2^j := lt_of_width_le (cover_width h)

theorem cover_all (hx : 0 < x) : Cover (2*width x) x := by
  have w := width_pos.mpr hx
  obtain ⟨lit,off⟩ := top x (width x-1) (by omega)
  exact ⟨hx,Or.inr ⟨width x-1,by omega,lit_guard lit,fun i => off _ (by omega),by omega⟩⟩

theorem sparse_step (h : Sparse x) : OddOnly (U x) := by
  intro i
  cases i with
  | zero => rw [Nat.mul_zero,Nat.testBit_zero,h.even_next]; rfl
  | succ i =>
    have z := h.pair i
    change (U (U x)).testBit _ = false at z
    rw [even_U h.even_next,Nat.testBit_div_two] at z
    rwa [show 2*(i+1) = 2*i+1+1 by omega]

theorem odd_only_step (h : OddOnly x) : x%2 = 0 ∧ Sparse (U x) := by
  have e : x%2 = 0 := by
    have z := h 0
    rw [Nat.mul_zero,Nat.testBit_zero,decide_eq_false_iff_not] at z
    omega
  exact ⟨e,fun i => by rw [even_U e,Nat.testBit_div_two]; exact h (i+1)⟩

theorem cover_step (h : Cover j x) : Cover j (U x) := by
  have hx := h.1
  have pos := positive hx
  have w := width_pos.mpr pos
  have eq := width_step hx
  refine ⟨pos,?_⟩
  rcases h.2 with ⟨o,le⟩ | ⟨n,lt,g,c,le⟩
  · obtain ⟨e,s⟩ := odd_only_step o
    exact Or.inr ⟨0,w,by rw [Guard]; trivial,fun i => by rw [Nat.zero_add,Nat.add_comm]; exact s i,by omega⟩
  · cases n with
    | zero =>
      have s : Sparse x := fun i => by rw [Nat.add_comm]; exact c i
      exact Or.inl ⟨sparse_step s,by omega⟩
    | succ n => exact Or.inr ⟨n,by omega,guard_step n g,clear_step g c,by omega⟩

/-- The single-step check gives confinement at all times. -/
theorem cover_orbit (h : Cover j x) (t : Nat) : Cover j (orbit x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact cover_step ih

/- The scan consumes one column per recursive step. The input j is
represented by j successors followed by padding. Only its head (successor
or zero) is inspected. The debt c is the sole auxiliary counter. -/
structure Prefix where
  bit : Bool
  here : Bool
  earlier : Bool

def init : Prefix := ⟨false,true,true⟩

def advance (p : Prefix) (b : Bool) : Prefix :=
  ⟨b,b || (!p.bit && p.earlier),p.here⟩

def pay : Nat → Nat → Prop
  | 0, c => c = 0
  | j+1, c => pay j (c-1)

def alternating : List Bool → Nat → Bool → Nat → Prop
  | [], j, _, c => pay j c
  | _::_, 0, _, _ => False
  | b::bs, j+1, check, c =>
    (check = true → b = false) ∧ alternating bs j (!check) c

def seek : List Bool → Nat → Prefix → Nat → Prop
  | [], _, _, _ => False
  | _::_, 0, _, _ => False
  | b::bs, j+1, p, c =>
    let next := advance p b
    (next.here = true ∧ alternating bs j true (c+1)) ∨ seek bs j next (c+1)

def accepts (j : Nat) (word : List Bool) : Prop :=
  word ≠ [] ∧ (alternating word j true 0 ∨ seek word j init 0)

def bits (x : Nat) := List.ofFn (fun i : Fin (width x) => x.testBit i)

private def segment (x i len : Nat) :=
  List.ofFn (fun k : Fin len => x.testBit (i+k.val))

private theorem segment_succ (x i len : Nat) :
    segment x i (len+1) = x.testBit i :: segment x (i+1) len := by
  simp only [segment,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 2
  funext k
  rw [show i+(k.val+1) = i+1+k.val by omega]

private def pre (x : Nat) : Nat → Prefix
  | 0 => init
  | i+1 => advance (pre x i) (x.testBit i)

private theorem pre_guard (x n : Nat) : (pre x (n+1)).here = true ↔ Guard x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [pre,advance,init,Guard]
    | succ n =>
      have prior : (pre x n).here = true ↔ Guard x (n-1) := by
        cases n with
        | zero => simp [pre,init,Guard]
        | succ n => exact ih n (by omega)
      rw [pre,pre,Guard]
      simp [advance,prior]

private theorem pay_iff (j c : Nat) : pay j c ↔ c ≤ j := by
  induction j generalizing c with
  | zero => simp [pay]
  | succ j ih => rw [pay,ih]; omega

private def Dark (x i : Nat) (check : Bool) : Prop :=
  ∀ r, x.testBit (i+(if check then 0 else 1)+2*r) = false

private theorem dark_step (x i : Nat) (check : Bool) :
    Dark x i check ↔ (check = true → x.testBit i = false) ∧ Dark x (i+1) (!check) := by
  cases check with
  | false => simp [Dark]
  | true =>
    simp only [Dark,if_true,Nat.add_zero,Bool.not_true,Bool.false_eq_true,if_false,
      true_implies]
    constructor
    · intro h
      exact ⟨by simpa using h 0,fun r => by rw [show i+1+1+2*r = i+2*(r+1) by omega]; exact h _⟩
    · rintro ⟨off,h⟩ r
      cases r with
      | zero => simpa using off
      | succ r => rw [show i+2*(r+1) = i+1+1+2*r by omega]; exact h _

private theorem alternating_iff (x i m j c : Nat) (check : Bool)
    (hx : 0 < x) (hw : width x ≤ i+m) :
    alternating (segment x i m) j check c ↔ Dark x i check ∧ m+c ≤ j := by
  induction m generalizing i j check with
  | zero =>
    have pos := width_pos.mpr hx
    have dark : Dark x i check := fun r => (top x (width x-1) (by omega)).2 _ (by omega)
    simp [segment,alternating,pay_iff,dark]
  | succ m ih =>
    rw [segment_succ]
    cases j with
    | zero => simp [alternating]
    | succ j =>
      rw [alternating,ih _ _ _ (by omega),dark_step x i check,and_assoc,
        Nat.succ_add,Nat.succ_le_succ_iff]

private theorem seek_iff (x i m j : Nat) (hx : 0 < x) (hw : width x = i+m) :
    seek (segment x i m) j (pre x i) i ↔
      ∃ n, i ≤ n ∧ n < width x ∧ Guard x n ∧ Clear x n ∧ m+n+1 ≤ j := by
  induction m generalizing i j with
  | zero =>
    simp only [segment,List.ofFn_zero,seek,false_iff]
    rintro ⟨_,_,_,_⟩
    omega
  | succ m ih =>
    rw [segment_succ]
    cases j with
    | zero => simp [seek]
    | succ j =>
      have g : (advance (pre x i) (x.testBit i)).here = true ↔ Guard x i := pre_guard x i
      have d : Dark x (i+1) true ↔ Clear x i := by simp [Dark,Clear]
      rw [seek]
      rw [g,alternating_iff _ _ _ _ _ _ hx (by omega),d,← pre,ih _ _ (by omega)]
      constructor
      · rintro (⟨guard,clear,le⟩ | ⟨n,lo,hi,guard,clear,le⟩)
        · exact ⟨i,by omega,by omega,guard,clear,by omega⟩
        · exact ⟨n,by omega,hi,guard,clear,by omega⟩
      · rintro ⟨n,lo,hi,guard,clear,le⟩
        by_cases here : n = i
        · subst n; exact Or.inl ⟨guard,clear,by omega⟩
        · exact Or.inr ⟨n,by omega,hi,guard,clear,by omega⟩

theorem accepts_iff (j x : Nat) : accepts j (bits x) ↔ Cover j x := by
  by_cases hx : 0 < x
  · have eq : bits x = segment x 0 (width x) := by simp [segment,bits]
    have ne : bits x ≠ [] := by
      intro bad
      have h := congrArg List.length bad
      simp [bits] at h
      have := width_pos.mpr hx
      omega
    have d : Dark x 0 true ↔ OddOnly x := by simp [Dark,OddOnly]
    rw [accepts,and_iff_right ne,eq,alternating_iff _ _ _ _ _ _ hx (by omega),d]
    have s := seek_iff x 0 (width x) j hx (by omega)
    rw [pre] at s
    rw [s]
    simp [Cover,hx]
  · have : x = 0 := by omega
    subst x
    simp [accepts,bits,width,Cover]

end SmallMachineU.Envelope
