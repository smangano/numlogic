import SmallMachine13814Digits

/-!
# The permanent prefix of an actual integer orbit

A word lists V/W blocks from low to high, after the single base P.
A cut can stop anywhere in the aligned prefix, even when another
removal is possible immediately. Reconstructing from the high end
makes the phase adjustments run backwards.
-/

namespace SmallMachine13814.Sync
open SmallMachineSlow

inductive Letter where
  | v | w
  deriving DecidableEq

def digit : Letter → Phase → Nat
  | .v => V
  | .w => W

def shift : Letter → Phase
  | .v => 2
  | .w => 3

/-- Restore one block. Removing it advances the phase by its shift. -/
def lower (a : Letter) (p : Pair) : Pair :=
  let i := p.1 - shift a
  (i, digit a i + 32*p.2)

def stack : List Letter → Pair → Pair
  | [], p => p
  | a::w, p => lower a (stack w p)

def pack (p : Pair) : Nat := P p.1 + 32*p.2

/-- The full value, including its base, chosen word and exact high part. -/
def assemble (w : List Letter) (p : Pair) : Nat := pack (stack w p)

private theorem digit_info : ∀ a : Letter, ∀ i : Phase,
    0 < digit a i ∧ digit a i < 32 := by
  intro a
  cases a <;> decide

private theorem base_info : ∀ i : Phase, 0 < P i ∧ P i < 32 := by decide

theorem base_iff (x : Nat) : Locked x ↔ ∃ p, x = assemble [] p := by
  constructor
  · intro h
    have table : ∀ r ∈ base, ∃ i : Phase, r = P i := by decide
    obtain ⟨i,e⟩ := table _ h
    exact ⟨(i,x/32),by change x = P i + 32*(x/32); omega⟩
  · rintro ⟨⟨i,u⟩,rfl⟩
    change (P i + 32*u)%32 ∈ base
    have := base_info i
    rw [show (P i + 32*u)%32 = P i by omega]
    exact (show ∀ j : Phase, P j ∈ base by decide) i

/-- This inverse is exact, including the phase and the entire quotient. -/
theorem restore_digit (a : Letter) (i : Phase) (u : Nat) :
    lower a (i + shift a, u) = (i, digit a i + 32*u) := by
  have sub : ∀ i j : Phase, i + j - j = i := by decide
  simp only [lower, sub]

theorem extension_iff (p : Pair) : Extension p ↔ ∃ a r, p = lower a r := by
  obtain ⟨i,u⟩ := p
  constructor
  · intro h
    have e : ∃ a, u%32 = digit a i := by
      rcases h with v|w
      · exact ⟨.v,v⟩
      · exact ⟨.w,w⟩
    obtain ⟨a,ha⟩ := e
    refine ⟨a,(i + shift a, u/32),?_⟩
    rw [restore_digit, ← ha, Nat.mod_add_div]
  · rintro ⟨a,⟨j,v⟩,e⟩
    rw [e]
    have hd := digit_info a (j - shift a)
    have red : (digit a (j - shift a) + 32*v)%32 = digit a (j - shift a) := by omega
    cases a
    · exact .inl red
    · exact .inr red

private theorem lower_step (a : Letter) (p : Pair) :
    step (lower a p) = lower a (step p) := by
  have plus : ∀ i j : Phase, i-j+1 = i+1-j := by decide
  have cancel : ∀ i j : Phase, i-j+j = i := by decide
  obtain ⟨i,u⟩ := p
  cases a <;> simp only [step, lower, shift, digit, tick_V, tick_W, cancel, plus]

private theorem stack_step (w : List Letter) (p : Pair) :
    step (stack w p) = stack w (step p) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [stack, lower_step, ih, stack]

/-- The entire ordered word persists for any number of ticks.
Only the phase and the remainder need to be updated. -/
theorem run_assemble (w : List Letter) (p : Pair) (t : Nat) :
    run 13814 (assemble w p) t = assemble w (steps p t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, steps, assemble, assemble, ← stack_step]
    exact tick_P _ _

/-- Removing another block is a change of description at the same tick. -/
theorem append_block (w : List Letter) (a : Letter) (p : Pair) :
    assemble w (lower a p) = assemble (w ++ [a]) p := by
  have eq : stack w (lower a p) = stack (w ++ [a]) p := by
    induction w with
    | nil => rfl
    | cons b w ih => rw [stack, ih, List.cons_append, stack]
  exact congrArg pack eq

private theorem pack_inj (p r : Pair) (h : pack p = pack r) : p = r := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,v⟩ := r
  change P i + 32*u = P j + 32*v at h
  have := base_info i
  have := base_info j
  have inj : ∀ i j : Phase, P i = P j → i = j := by decide
  exact Prod.ext (inj i j (by omega)) (show u = v by omega)

private theorem lower_inj (a b : Letter) (p r : Pair)
    (h : lower a p = lower b r) : a = b ∧ p = r := by
  have first : p.1 - shift a = r.1 - shift b := congrArg Prod.fst h
  have last : digit a (p.1 - shift a) + 32*p.2 =
      digit b (r.1 - shift b) + 32*r.2 := congrArg Prod.snd h
  rw [← first] at last
  have := digit_info a (p.1 - shift a)
  have := digit_info b (p.1 - shift a)
  have inj (i : Phase) : digit a i = digit b i → a = b := by
    have e : ∀ j, V j ≠ W j := by decide
    cases a <;> cases b <;> simp [digit, e i, Ne.symm (e i)]
  have same := inj (p.1 - shift a) (by omega)
  subst b
  have cancel : ∀ i j k : Phase, i-k = j-k → i = j := by decide
  exact ⟨rfl, Prod.ext (cancel _ _ _ first) (by omega)⟩

/-- A fixed depth has a unique word and a unique cut. -/
theorem assemble_unique {w v : List Letter} {p r : Pair} (len : w.length = v.length)
    (eq : assemble w p = assemble v r) : w = v ∧ p = r := by
  have h := pack_inj _ _ eq
  clear eq
  induction w generalizing v with
  | nil =>
    have := List.eq_nil_of_length_eq_zero len.symm
    subst v
    exact ⟨rfl,h⟩
  | cons a w ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      obtain ⟨rfl,h'⟩ := lower_inj a b (stack w p) (stack v r) h
      obtain ⟨rfl,rfl⟩ := ih (by simpa using len) h'
      exact ⟨rfl,rfl⟩

/-- A word of k extensions has a nonzero block at position k. -/
theorem block_size (w : List Letter) (p : Pair) : 32^w.length ≤ assemble w p := by
  have size : 32^w.length ≤ 1 + 32*(stack w p).2 := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have := digit_info a ((stack w p).1 - shift a)
      rw [List.length_cons, Nat.pow_succ, stack, lower]
      dsimp only
      omega
  have := base_info (stack w p).1
  unfold assemble pack
  omega

theorem depth_le (w : List Letter) (p : Pair) : w.length + 1 ≤ assemble w p := by
  have h : w.length < 2^w.length := Nat.lt_two_pow_self
  exact Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 32) _) (block_size w p))

end SmallMachine13814.Sync
