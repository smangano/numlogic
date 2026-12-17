import SmallMachineRankGuard
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Regularity of the low offset language

Read a positive integer c from the units end. To compute its negative
modulo the width read so far, copy through the first 1 and complement
all later bits. The other state component records the comparator relation
induced by those output bits. Acceptance allows further zero input digits
because the low word may be longer than the canonical encoding of c.
-/
namespace SmallMachineRank.Basin
open SmallMachineRank.Low SmallMachineU.EnvelopeLower

private abbrev OffsetState (q : ℕ) := Bool × (Fin q → Fin q → Prop)

variable {q : ℕ} (D : DFA Bool q)

private def start : OffsetState q := (false, Link D [])

private def read (state : OffsetState q) (b : Bool) : OffsetState q :=
  (state.1 || b, fun i j =>
    ∃ k, state.2 i k ∧ Link D [if state.1 then !b else b] k j)

/-- For the all-zero input the sum stays zero. Otherwise it equals
the next power of two, including when the input has high zero bits. -/
private theorem scanned (w : List Bool) :
    let state := w.foldl (read D) (start D)
    ∃ d : List Bool, d.length = w.length ∧
      value w + value d = (if state.1 then 2^w.length else 0) ∧
      state.2 = Link D d := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | append_singleton w b ih =>
    obtain ⟨d,len,add,link⟩ := ih
    let seen := (w.foldl (read D) (start D)).1
    refine ⟨d ++ [if seen then !b else b], by simp [len], ?_, ?_⟩
    · rw [value_append,value_append,len,List.length_append,List.length_singleton,
        Nat.pow_succ,List.foldl_append]
      change value w + 2^w.length * value [b] +
        (value d + 2^w.length * value [if seen then !b else b]) =
        if seen || b then 2^w.length * 2 else 0
      change value w + value d = (if seen then 2^w.length else 0) at add
      revert add
      cases b <;> cases seen <;> simp [value] <;> omega
    · funext i j
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change (∃ k, (w.foldl (read D) (start D)).2 i k ∧
        Link D [if seen then !b else b] k j) = _
      rw [link]
      exact propext (link_append D _ _ i j).symm

private theorem value_zeroes (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

private theorem unique_word {v w : List Bool} (len : v.length = w.length)
    (eq : value v = value w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      rw [value,value] at eq
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases a <;> cases b <;> simp at eq <;> try omega
      all_goals rw [ih len (by omega)]

private def finalState (L : List Bool) (state : OffsetState q) : Prop :=
  ∃ n : ℕ, ((List.replicate n false).foldl (read D) state).2 = Link D L

theorem offset_regular (L : List Bool) :
    ∃ (σ : Type) (_ : Fintype σ) (step : σ → Bool → σ) (init : σ) (accept : σ → Prop),
      ∀ c : ℕ, 0 < c → (accept ((bits c).foldl step init) ↔
        ∃ d : List Bool, 0 < value d ∧ Link D d = Link D L ∧ c + value d = 2^d.length) := by
  refine ⟨OffsetState q, inferInstance, read D, start D, finalState D L, ?_⟩
  intro c hc
  have padded (n : ℕ) : ∃ d : List Bool, d.length = (bits c).length + n ∧
      c + value d = 2^d.length ∧
      ((List.replicate n false).foldl (read D) ((bits c).foldl (read D) (start D))).2 =
        Link D d := by
    obtain ⟨d,len,add,eq⟩ := scanned D (bits c ++ List.replicate n false)
    rw [List.foldl_append] at eq
    rw [value_append,value_zeroes,Nat.mul_zero,Nat.add_zero,value_bits,← len] at add
    rw [List.length_append,List.length_replicate] at len
    exact ⟨d,len,by split at add <;> omega,eq⟩
  constructor
  · rintro ⟨n,yes⟩
    obtain ⟨d,len,add,eq⟩ := padded n
    have bound := value_bound (bits c)
    rw [value_bits] at bound
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (bits c).length ≤ d.length by omega)
    exact ⟨d,by omega,eq.symm.trans yes,add⟩
  · rintro ⟨d,pos,link,add⟩
    have le : (bits c).length ≤ d.length := by
      rw [bits_length,← SmallMachineU.mersenne_width_input d.length]
      exact width_mono (by omega)
    obtain ⟨v,len,sum,eq⟩ := padded (d.length - (bits c).length)
    rw [Nat.add_sub_of_le le] at len
    rw [len] at sum
    rw [unique_word len (by omega)] at eq
    exact ⟨_,eq.trans link⟩

end SmallMachineRank.Basin
