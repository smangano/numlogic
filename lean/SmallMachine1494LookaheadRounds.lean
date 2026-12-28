import SmallMachine1494LookaheadPre

/-!
# Exact bit-set interpretation of rounds for the 000 / 21 control

The oldest block choice is the least significant bit of the window.
At each round both possible new choices must have a legal response.
-/

namespace SmallMachine1494Symbolic.Delay.Packed
open SmallMachineSlow SmallMachine1494Lift

def window : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * window bs + b.toNat

def move (d : Nat) (get : Nat → Nat) (x : Nat) : Nat :=
  pre d (if x % 2 = 0 then [0,0,0] else [2,1]) (get (x / 2))

def win (d k : Nat) : Nat → Nat → Nat
  | 0, _ => 2^(2^d)-1
  | n+1, i => move d (win d k n) i &&& move d (win d k n) (i + 2^k)

variable {d k n : Nat} {w : List Bool}

theorem window_lt (w : List Bool) : window w < 2^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    rw [window,List.length_cons,Nat.pow_succ]
    have := Bool.toNat_le a
    omega

theorem window_push (w : List Bool) (b : Bool) :
    window (w ++ [b]) = window w + 2^w.length * b.toNat := by
  induction w with
  | nil => simp [window]
  | cons a w ih =>
    rw [List.cons_append,window,ih,window,List.length_cons,
        Nat.pow_succ',Nat.mul_assoc]
    omega

private theorem expand (w : List Bool) (k : Nat) (len : w.length = k)
    (P : Bool → List Bool → Prop) :
    (∀ b : Bool, ∀ a t, w ++ [b] = a :: t → P a t) ↔
    (∀ a t, t.length = k → (a :: t).take k = w → P a t) := by
  constructor
  · intro h a t len' eq
    obtain ⟨b,r⟩ := List.length_eq_one_iff.mp
      (show ((a :: t).drop k).length = 1 by simp [len'])
    have h' := List.take_append_drop k (a :: t)
    rw [r,eq] at h'
    exact h b a t h'
  · intro h b a t eq
    have l := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at l
    apply h a t (by omega)
    rw [← eq,List.take_append_of_le_length (Nat.le_of_eq len.symm),len.symm]
    exact List.take_length

private theorem move_spec (d : Nat) (get : Nat → Nat) (s : Boundary)
    (a : Bool) (t : List Bool) :
    Mem d (move d get (window (a :: t))) s ↔
    ∃ z, Cross d s (block [0,0,0] [2,1] a) z ∧ Mem d (get (window t)) z := by
  rw [move,window,show (2 * window t + a.toNat) / 2 = window t by
    have := Bool.toNat_le a
    omega]
  cases a <;> simp [pre_spec,block]

private theorem split (d k : Nat) (w : List Bool) (len : w.length = k)
    (get : Nat → Nat) (s : Boundary) :
    Mem d (move d get (window w) &&& move d get (window w + 2^k)) s ↔
      ∀ (a : Bool) (t : List Bool), t.length = k → (a :: t).take k = w →
        ∃ z, Cross d s (block [0,0,0] [2,1] a) z ∧ Mem d (get (window t)) z := by
  rw [← expand w k len]
  have q (b : Bool) :
      Mem d (move d get (window (w ++ [b]))) s ↔
        ∀ a t, w ++ [b] = a :: t →
          ∃ z, Cross d s (block [0,0,0] [2,1] a) z ∧ Mem d (get (window t)) z := by
    constructor
    · intro h a t eq
      rw [eq] at h
      exact (move_spec _ _ _ _ _).mp h
    intro h
    cases eq : w ++ [b] with
    | nil => simp at eq
    | cons a t => exact (move_spec _ _ _ _ _).mpr (h a t eq)
  simp only [← q]
  simp only [window_push, len, Bool.forall_bool, Bool.toNat_false, Bool.toNat_true,
    Nat.mul_zero, Nat.add_zero, Nat.mul_one, Mem, Nat.testBit_and, Bool.and_eq_true]

theorem win_spec (d k n : Nat) (w : List Bool) (len : w.length = k) (s : Boundary) :
    Mem d (win d k n (window w)) s ↔ Rounds d k [0,0,0] [2,1] n w s := by
  induction n generalizing w s with
  | zero => simp [win, Rounds, Mem, Nat.testBit_two_pow_sub_one, pack_lt]
  | succ n ih =>
    rw [win,split d k w len (win d k n),Rounds]
    constructor
    · intro h a t ht eq
      obtain ⟨z,step,ok⟩ := h a t ht eq
      exact ⟨z,step,(ih t ht z).mp ok⟩
    · intro h a t ht eq
      obtain ⟨z,step,ok⟩ := h a t ht eq
      exact ⟨z,step,(ih t ht z).mpr ok⟩

theorem no_ahead_of_win_zero (len : w.length = k) (zero : win d k n (window w) = 0) :
    ¬ Ahead d k [0,0,0] [2,1] := by
  apply no_ahead_of_empty (n := n) len
  intro s g
  have h := (win_spec d k n w len s).mpr g
  simp [zero,Mem] at h

theorem ahead_of_win (d k n : Nat) (h : ∀ i : Fin (2^k),
    win d k n i.val = win d k (n+1) i.val ∧ win d k n i.val % 2^(2^d) ≠ 0) :
    Ahead d k [0,0,0] [2,1] := by
  apply ahead_iff_stable.mpr
  refine ⟨Rounds d k [0,0,0] [2,1] n, ?_, ?_⟩
  · intro w len
    have pos := Nat.testBit_log2 (h ⟨window w, by rw [← len]; exact window_lt w⟩).2
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true,decide_eq_true_eq] at pos
    obtain ⟨s,hs⟩ := pack_surj pos.1
    refine ⟨s,(win_spec d k n w len s).mp ?_⟩
    rw [Mem,hs]
    exact pos.2
  intro a t len s hs
  have wlen : ((a :: t).take k).length = k := by simp [len]
  have ok := (win_spec _ _ _ _ wlen s).mpr hs
  rw [(h ⟨window ((a :: t).take k), by simpa [wlen] using window_lt ((a :: t).take k)⟩).1] at ok
  exact ((win_spec d k (n+1) _ wlen s).mp ok) a t len rfl

end SmallMachine1494Symbolic.Delay.Packed
