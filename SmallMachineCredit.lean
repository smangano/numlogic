import SmallMachineBound
import SmallMachineRegular

/-!
# Bounded width with a correction from a finite scan

The same integer may have many encodings, with different high zero padding.
A checked step sends each nonempty encoding to *one* encoding of the next
integer with no greater corrected length. The empty word is handled separately.
-/

namespace SmallMachineCredit
open SmallMachineSlow SmallMachineBound SmallMachineRegular

def read (A : Automaton) (u x : Nat) : Nat → Nat
  | 0 => u
  | n+1 => read A (advance A u (x%2)) (x/2) n

def cost (A : Automaton) (u x n : Nat) := n + rank A (read A u x n)

/-- A product state tracks the machine and the two runs of the same
automaton on the input and output so far. -/
abbrev Node := State × Nat × Nat

def initial (c : Nat) (A : Automaton) (b : Bit) : Node :=
  (next c 0 b, advance A 0 b.val, 0)

def edge (c : Nat) (A : Automaton) (s : Node) (b : Bit) : Node :=
  (next c s.1 b, advance A s.2.1 b.val, advance A s.2.2 (out c s.1 b))

def extra (x : Nat) : Nat := if x = 0 then 0 else if x = 1 then 1 else 2

def stop (c : Nat) (A : Automaton) (s : Node) : Prop :=
  let f := flush c s.1
  f < 2^(extra f) ∧ cost A s.2.2 f (extra f) ≤ rank A s.2.1 + 1

instance (c : Nat) (A : Automaton) (s : Node) : Decidable (stop c A s) := by
  unfold stop; infer_instance

def Good (c : Nat) (A : Automaton) (V : List Node) : Prop :=
  Flushes c ∧ (∀ b, initial c A b ∈ V) ∧
    ∀ s ∈ V, stop c A s ∧ ∀ b, edge c A s b ∈ V

instance (c : Nat) (A : Automaton) (V : List Node) : Decidable (Good c A V) := by
  unfold Good; infer_instance

variable {c : Nat} {A : Automaton} {V : List Node}

theorem Good.suffix (h : Good c A V) {s : Node} (hs : s ∈ V) (x n : Nat) (hx : x < 2^n) :
    ∃ m, scan c s.1 x < 2^m ∧ cost A s.2.2 (scan c s.1 x) m ≤ cost A s.2.1 x n + 1 := by
  induction n generalizing s x with
  | zero =>
    have : x = 0 := by simp at hx; omega
    subst x
    rw [scan_zero]
    exact ⟨extra (flush c s.1), by simpa [cost,read] using (h.2.2 s hs).1⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    obtain ⟨m,hm,le⟩ := ih ((h.2.2 s hs).2 (low x)) (x/2) (by omega)
    simp only [edge, cost, low] at le hm
    refine ⟨m+1, ?_, ?_⟩
    · rw [scan_step h.1,Nat.pow_succ]
      have : out c s.1 (low x) < 2 := Nat.mod_lt _ (by decide)
      unfold low at *
      omega
    · have ho : out c s.1 (low x) < 2 := Nat.mod_lt _ (by decide)
      have a : scan c s.1 x % 2 = out c s.1 (low x) := by rw [scan_step h.1]; omega
      have b : scan c s.1 x / 2 = scan c (next c s.1 (low x)) (x/2) := by
        rw [scan_step h.1]; omega
      simp only [cost,read,a,b,low]
      omega

theorem Good.tick (h : Good c A V) (x n : Nat) (hx : x < 2^(n+1)) :
    ∃ m, SmallMachineSlow.tick c x < 2^m ∧
      cost A 0 (SmallMachineSlow.tick c x) m ≤ cost A 0 x (n+1) := by
  rw [Nat.pow_succ] at hx
  rw [tick_step h.1]
  obtain ⟨m,hm,le⟩ := h.suffix (h.2.1 (low x)) (x/2) n (by omega)
  refine ⟨m,hm,?_⟩
  simp only [initial, cost, read, low] at le ⊢
  omega

theorem Good.cycles (h : Good c A V) : Cycles c := by
  refine ⟨h.1,fun x => repeat_of_bounded ?_⟩
  let y := SmallMachineSlow.tick c 0
  let M := max (cost A 0 x x) (cost A 0 y y)
  have inv (i : Nat) : ∃ n, run c x i < 2^n ∧ cost A 0 (run c x i) n ≤ M := by
    induction i with
    | zero => exact ⟨x,Nat.lt_two_pow_self,Nat.le_max_left _ _⟩
    | succ i ih =>
      obtain ⟨n,hn,hi⟩ := ih
      rw [run]
      cases n with
      | zero =>
        have hz : run c x i = 0 := by simp at hn; omega
        rw [hz]
        exact ⟨y,Nat.lt_two_pow_self,Nat.le_max_right _ _⟩
      | succ n =>
        obtain ⟨m,hm,le⟩ := h.tick _ n hn
        exact ⟨m,hm,Nat.le_trans le hi⟩
  refine ⟨2^M,fun i => ?_⟩
  obtain ⟨n,hn,hi⟩ := inv i
  unfold cost at hi
  exact Nat.le_trans (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) (by omega))

end SmallMachineCredit
