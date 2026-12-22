import SmallMachineBound
import SmallMachinePump
import SmallMachineRegular

/-!
# Alternating tails on 14252 and 9450

The two tables have the same rows up to renaming, with different initial
states. All words here are read low bit first. A tick discards one bit
of the original region and leaves a tail of 01 pairs. Once all original
positions have gone, one further tick suffices to enter a cycle.
-/

namespace SmallMachineAlternatingTail
open SmallMachineSlow SmallMachineBound
open SmallMachinePump (run_add)
open SmallMachineRegular (width width_pos)

variable {c : Nat}

theorem flushes (hc : c ∈ [14252,9450]) : Flushes c := by
  revert c
  decide +kernel

/-- The two states reached after a one are the initial state and its
partner. A one is copied even when the incoming state is the third one. -/
private theorem one (hc : c ∈ [14252,9450]) (q : State) :
    out c q 1 = 1 ∧ (next c q 1 = 0 ∨ next c q 1 = next c 0 1) := by
  revert q
  revert c
  decide +kernel

/-- n copies of 01. The empty word encodes zero. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => 2 + 4 * pairs n

private theorem scan_pair (hc : c ∈ [14252,9450]) {q r : State}
    (h : (q = 0 ∧ r = next c 0 1) ∨ (q = next c 0 1 ∧ r = 0)) (n : Nat) :
    scan c q (pairs (n+1)) = 2 + 4 * scan c r (pairs n) := by
  have rows : out c q 0 = 0 ∧ next c (next c q 0) 1 = r := by
    revert q r
    revert c
    decide +kernel
  have a : low (pairs (n+1)) = 0 := Fin.ext (by change pairs (n+1) % 2 = 0; rw [pairs]; omega)
  have b : low (pairs (n+1)/2) = 1 :=
    Fin.ext (by change pairs (n+1)/2 % 2 = 1; rw [pairs]; omega)
  rw [scan_step (flushes hc), a, rows.1, scan_step (flushes hc), b, (one hc _).1,
    rows.2, show pairs (n+1)/2/2 = pairs n by rw [pairs]; omega]
  omega

/-- 14252 extends the tail for an even number of pairs, 9450 for an odd
number. Starting at the partner reverses the choice. -/
def phase (c : Nat) : Nat := if c = 14252 then 0 else 1

private theorem phase_bound (c : Nat) : phase c ≤ 1 := by
  unfold phase
  split <;> decide

theorem scan_pairs (hc : c ∈ [14252,9450]) (n : Nat) :
    scan c 0 (pairs n) = pairs (if n % 2 = phase c then n+1 else n) ∧
    scan c (next c 0 1) (pairs n) = pairs (if n % 2 = phase c then n else n+1) := by
  induction n with
  | zero =>
    rw [pairs, scan_zero, scan_zero]
    revert c
    decide +kernel
  | succ n ih =>
    rw [scan_pair hc (.inl ⟨rfl,rfl⟩), scan_pair hc (.inr ⟨rfl,rfl⟩), ih.1, ih.2]
    have := phase_bound c
    by_cases h : n % 2 = phase c
    · have h' : (n+1) % 2 ≠ phase c := by omega
      simp only [if_pos h, if_neg h']
      exact ⟨rfl,rfl⟩
    · have h' : (n+1) % 2 = phase c := by omega
      simp only [if_neg h, if_pos h']
      exact ⟨rfl,rfl⟩

/-- The low m positions remain from the original word. Their top bit
is still one when m is positive. Above them are only 01 pairs. -/
def Tail : Nat → Nat → Prop
  | 0, x => ∃ n, x = pairs n
  | m+1, x => (m = 0 → low x = 1) ∧ Tail m (x/2)

theorem initial (x : Nat) : Tail (width x) x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x = 0
    · subst x
      rw [width, if_pos rfl]
      exact ⟨0,rfl⟩
    rw [width, if_neg z, Tail]
    refine ⟨fun h => Fin.ext ?_, ih (x/2) (by omega)⟩
    have := width_pos (x := x/2)
    change x % 2 = 1
    omega

/-- The incoming state is constrained only at the start of the tail. -/
private theorem scan_tail (hc : c ∈ [14252,9450]) {m x : Nat} (hx : Tail m x)
    (q : State) (hq : m = 0 → q = 0 ∨ q = next c 0 1) :
    Tail m (scan c q x) := by
  induction m generalizing q x with
  | zero =>
    obtain ⟨n,rfl⟩ := hx
    rcases hq rfl with rfl | rfl
    · exact ⟨_,(scan_pairs hc n).1⟩
    · exact ⟨_,(scan_pairs hc n).2⟩
  | succ m ih =>
    rw [Tail] at hx ⊢
    have split := scan_step (flushes hc) q x
    constructor
    · intro h
      rw [hx.1 h, (one hc _).1] at split
      apply Fin.ext
      change scan c q x % 2 = 1
      omega
    · have small : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
      rw [show scan c q x / 2 = scan c (next c q (low x)) (x/2) by omega]
      refine ih hx.2 _ (fun h => ?_)
      rw [hx.1 h]
      exact (one hc _).2

theorem advance (hc : c ∈ [14252,9450]) {m x : Nat} (hx : Tail (m+1) x) :
    Tail m (tick c x) := by
  rw [tick_step (flushes hc)]
  rw [Tail] at hx
  refine scan_tail hc hx.2 _ (fun h => ?_)
  rw [hx.1 h]
  exact (one hc _).2

theorem alternating (hc : c ∈ [14252,9450]) (x : Nat) :
    ∃ n, run c x (width x) = pairs n := by
  suffices ∀ m y, Tail m y → Tail 0 (run c y m) from this _ _ (initial x)
  intro m
  induction m with
  | zero => exact fun _ h => h
  | succ m ih =>
    intro y h
    rw [Nat.add_comm, run_add]
    exact ih _ (advance hc h)

/-- When a pair is appended, the next tick returns to the original word. -/
theorem return_pair (hc : c ∈ [14252,9450]) (n : Nat) (h : n % 2 = phase c) :
    tick c (pairs n) = pairs (n+1)/2 ∧ tick c (pairs (n+1)/2) = pairs n := by
  constructor
  · rw [tick, (scan_pairs hc n).1, if_pos h]
  · have b : low (pairs (n+1)/2) = 1 :=
      Fin.ext (by change pairs (n+1)/2 % 2 = 1; rw [pairs]; omega)
    rw [tick_step (flushes hc), b, show pairs (n+1)/2/2 = pairs n by rw [pairs]; omega,
      (scan_pairs hc n).2, if_pos h]

theorem settles (hc : c ∈ [14252,9450]) (n : Nat) :
    run c (pairs n) 3 = run c (pairs n) 1 := by
  change tick c (tick c (tick c (pairs n))) = tick c (pairs n)
  by_cases h : n % 2 = phase c
  · obtain ⟨a,b⟩ := return_pair hc n h
    rw [a,b,a]
  have drop : tick c (pairs n) = pairs n / 2 := by
    rw [tick, (scan_pairs hc n).1, if_neg h]
  cases n with
  | zero =>
    have fix : tick c (pairs 0) = pairs 0 := drop
    rw [fix,fix,fix]
  | succ n =>
    have := phase_bound c
    obtain ⟨a,b⟩ := return_pair hc n (by omega)
    rw [drop,b,a]

/-- Every input of bit length n is periodic with period dividing two
from tick n+1 onwards. This also covers zero, whose bit length is zero. -/
theorem deadline (hc : c ∈ [14252,9450]) (x : Nat) :
    run c x (width x + 3) = run c x (width x + 1) := by
  obtain ⟨n,h⟩ := alternating hc x
  rw [run_add, run_add c x (width x) 1, h]
  exact settles hc n

theorem family : ∀ c ∈ [14252,9450], Cycles c := by
  intro c hc
  exact ⟨flushes hc, fun x => ⟨width x + 1, width x + 3, by omega, (deadline hc x).symm⟩⟩

end SmallMachineAlternatingTail
