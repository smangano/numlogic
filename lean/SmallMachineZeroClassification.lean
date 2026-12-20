import SmallMachineZeroContraction
import SmallMachineOnes
import SmallMachine25902Factors

/-!
# Fixed points and entry times of 25902, 10257, 13377 and 28350

Z ticks remove all zeros from the finite binary word. One more tick
rounds the length of a nonempty word up to the appropriate parity.
For 13377 apply the bound above the low bit, which is set after one tick.
-/

namespace SmallMachineZeroRuns
open SmallMachineSlow SmallMachinePump SmallMachine321

def deadline (x : Nat) := longest x + 1

def highDeadline (x : Nat) := deadline (x/2)

/-- P describes the fixed points, and also the entire periodic set. -/
structure Classification (c : Nat) (P : Nat → Prop) (bound : Nat → Nat) : Prop where
  fixed_iff : ∀ x, tick c x = x ↔ P x
  periodic_iff : ∀ x, (∃ p, 0 < p ∧ run c x p = x) ↔ P x
  reaches : ∀ x t, bound x ≤ t → P (run c x t)
  settles : ∀ x t, bound x ≤ t → run c x (t+1) = run c x t

/-- A periodic point returns to itself at a multiple of its period
past the deadline. Thus every periodic point already belongs to P. -/
private theorem classify {c : Nat} {P : Nat → Prop} {bound : Nat → Nat}
    (fixed : ∀ x, P x → tick c x = x)
    (enters : ∀ x t, bound x ≤ t → P (run c x t)) :
    Classification c P bound := by
  have mem (x p : Nat) (hp : 0 < p) (ret : run c x p = x) : P x := by
    have repeat_at (n : Nat) : run c x (n*p) = x := by
      induction n with
      | zero => rw [Nat.zero_mul, run]
      | succ n ih => rw [Nat.succ_mul, run_add, ih, ret]
    have late := enters x _ (Nat.le_mul_of_pos_right (bound x) hp)
    rwa [repeat_at] at late
  refine ⟨fun x => ⟨mem x 1 (by decide), fixed x⟩, ?_, enters, ?_⟩
  · intro x
    constructor
    · rintro ⟨p,hp,ret⟩
      exact mem x p hp ret
    · exact fun hx => ⟨1, by decide, fixed x hx⟩
  · exact fun x t ht => fixed _ (enters x t ht)

theorem zero_free {c : Nat} (hc : c = 25902 ∨ c = 28350) (x t : Nat)
    (ht : longest x ≤ t) : ∃ n, run c x t = ones n := by
  apply (zero_run_iff _).mp
  have := runs_bound hc x t
  omega

private theorem enter {c : Nat} {P : Nat → Prop} (hc : c = 25902 ∨ c = 28350)
    (image : ∀ n, P (tick c (ones n))) (x t : Nat) (ht : deadline x ≤ t) :
    P (run c x t) := by
  unfold deadline at ht
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨n,hn⟩ := zero_free hc x t (by omega)
    rw [run, hn]
    exact image n

theorem class25902 : Classification 25902 EvenOnes deadline :=
  classify even_fixed (enter (.inl rfl) even_image)

theorem class10257 : Classification 10257 EvenOnes deadline := by
  apply classify
  · intro x hx
    rw [tick10257, even_fixed x hx]
  · intro x t ht
    rw [run10257]
    exact class25902.reaches x t ht

/-- Zero maps to one here. The empty word above the low bit
corresponds to the one-bit fixed point. -/
theorem class13377 : Classification 13377 OddOnes highDeadline := by
  apply classify
  · rintro x ⟨k,rfl⟩
    rw [tick13377, ones, show (2*ones (2*k)+1)/2 = ones (2*k) by omega,
        even_fixed _ ⟨k,rfl⟩]
  · intro x t ht
    obtain ⟨k,hk⟩ := class25902.reaches (x/2) t ht
    have ht' : 0 < t := by unfold highDeadline deadline at ht; omega
    exact ⟨k, by rw [run13377 x t ht', hk, ones]⟩

theorem class28350 : Classification 28350 (fun x => x = 0 ∨ OddOnes x) deadline :=
  classify odd_fixed (enter (P := fun x => x = 0 ∨ OddOnes x) (.inr rfl) odd_image)

/-- The same seed exhibits both final parities. In each case the last
two distinct values explain why the extra tick is included. -/
theorem example16 :
    deadline 16 = 5 ∧ highDeadline 16 = 4 ∧
    (List.range 7).map (run 25902 16) = [16,56,124,254,511,1023,1023] ∧
    (List.range 7).map (run 28350 16) = [16,24,60,126,255,511,511] ∧
    (List.range 6).map (run 13377 16) = [16,57,125,255,511,511] := by
  decide +kernel

end SmallMachineZeroRuns
