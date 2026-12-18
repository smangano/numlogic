import SmallMachineRankScan

/-!
# Checking a synchronous comparison against the five-state rule

An input wire is held until the next one has been read. Each update
then presents the pending wire and its matching output to the comparator.
The last flag excludes 0 and 1. By the time both words have ended, the
remaining odd-branch carry is necessarily zero.
-/
namespace SmallMachineRank
open SmallMachineSlow SmallMachineFiveArithmetic SmallMachineRegular SmallMachineU

/-- None denotes halving, otherwise store the odd-branch carry. -/
abbrev Carry := Option (Fin 3)

def outBit (c : Carry) (b : Bool) : Bool :=
  match c with
  | none => b
  | some q => if q = 1 then !b else b

def nextCarry (c : Carry) (b : Bool) : Carry :=
  match c with
  | none => none
  | some q => some (if b then 2 else if q = 2 then 1 else 0)

private def tailValue (c : Carry) (x : Nat) : Nat :=
  match c with
  | none => x
  | some q => value true q x

private theorem split_tail (c : Carry) (x : Nat) :
    (tailValue c x).testBit 0 = outBit c (x.testBit 0) ∧
    tailValue c x / 2 = tailValue (nextCarry c (x.testBit 0)) (x/2) := by
  cases c with
  | none => exact ⟨rfl,rfl⟩
  | some q =>
    have rule : ∀ (k : Fin 3) (b : Bit),
        decide (emit k b = 1) = outBit (some k) (decide (b.val = 1)) ∧
        nextCarry (some k) (decide (b.val = 1)) = some (dest true k b) := by decide
    have step := arithmetic true q (low x) (x/2)
    rw [show 2*(x/2) + (low x).val = x by simp [low]; omega] at step
    have e : x.testBit 0 = decide ((low x).val = 1) := by rw [Nat.testBit_zero]; rfl
    have lt : emit q (low x) < 2 := Nat.mod_lt _ (by decide)
    rw [e,← (rule q (low x)).1,(rule q (low x)).2,tailValue,tailValue,Nat.testBit_zero]
    rw [show value true q x % 2 = emit q (low x) by omega]
    exact ⟨rfl,by omega⟩

private theorem width_bound {x n : Nat} (h : width x ≤ n) : x < 2^n := by
  by_cases z : x = 0
  · subst x; exact Nat.two_pow_pos _
  have := width_pos.mpr (Nat.pos_of_ne_zero z)
  exact Nat.lt_pow_two_of_testBit x fun i hi =>
    (top x (width x-1) (by omega)).2 i (by omega)

/-- A forward-closed graph check suffices to compare every input
larger than 1 with its successor, at any common completed precision. -/
theorem step_check_all {S : Type} (step : S → Bool → Bool → S)
    (start : S) (accept : S → Prop) (P : S → Bool → Carry → Bool → Prop)
    (initial0 : P start false none false) (initial1 : P start true (some 2) false)
    (closed : ∀ s p c a b, P s p c a →
      P (step s p (outBit c b)) b (nextCarry c b) (a || b))
    (finish0 : ∀ s, P s false none true → accept s)
    (finish1 : ∀ s, P s false (some 0) true → accept s) :
    ∀ x, 1 < x → ∀ n, max (width x) (width (U x)) ≤ n →
      accept (run step start x (U x) n) := by
  intro x hx n big
  -- After i paired columns, wire i is pending and the carry describes
  -- the unread output. A dark flag rules out every lit wire from 1 to i.
  have inv (i : Nat) : ∃ c a, P (run step start x (U x) i) (x.testBit i) c a ∧
      U x / 2^i = tailValue c (x / 2^(i+1)) ∧
      (a = false → x % 2^(i+1) ≤ 1) := by
    induction i with
    | zero =>
      rw [run,Nat.testBit_zero,Nat.pow_zero,Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · rw [h]
        exact ⟨none,false,initial0,by rw [U,rule,if_pos h]; rfl,by simp⟩
      rw [h]
      exact ⟨some 2,false,initial1,by rw [U,rule,if_neg (by omega)]; rfl,by simp⟩
    | succ i ih =>
      obtain ⟨c,a,ok,tail,flag⟩ := ih
      let b := x.testBit (i+1)
      obtain ⟨out,more⟩ := split_tail c (x / 2^(i+1))
      have bit (y j : Nat) : (y / 2^j).testBit 0 = y.testBit j := by
        rw [Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq]
      rw [← tail,bit,bit] at out
      rw [← tail,bit,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← Nat.pow_succ,
        ← Nat.pow_succ] at more
      refine ⟨nextCarry c b,a || b,?_,more,?_⟩
      · rw [run,out]
        exact closed _ _ _ _ _ ok
      intro off
      obtain ⟨fa,fb⟩ := Bool.or_eq_false_iff.mp off
      specialize flag fa
      unfold b at fb
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at fb
      rw [Nat.pow_succ,Nat.mod_mul,show x / 2^(i+1) % 2 = 0 by omega]
      simpa
  obtain ⟨c,a,ok,tail,flag⟩ := inv n
  have left : x < 2^n := width_bound (by omega)
  have right : U x < 2^n := width_bound (by omega)
  have more : x < 2^(n+1) := by rw [Nat.pow_succ]; omega
  rw [Nat.div_eq_of_lt right,Nat.div_eq_of_lt more] at tail
  rw [Nat.mod_eq_of_lt more] at flag
  have on : a = true := by
    cases a with
    | false => have := flag rfl; omega
    | true => rfl
  rw [on,Nat.testBit_lt_two_pow left] at ok
  cases c with
  | none => exact finish0 _ ok
  | some q =>
    have eq : q = 0 := by
      have : ∀ q : Fin 3, 0 = tailValue (some q) 0 → q = 0 := by decide +kernel
      exact this q tail
    subst q
    exact finish1 _ ok

theorem step_check {S : Type} (step : S → Bool → Bool → S)
    (start : S) (accept : S → Prop) (P : S → Bool → Carry → Bool → Prop)
    (initial0 : P start false none false) (initial1 : P start true (some 2) false)
    (closed : ∀ s p c a b, P s p c a →
      P (step s p (outBit c b)) b (nextCarry c b) (a || b))
    (finish0 : ∀ s, P s false none true → accept s)
    (finish1 : ∀ s, P s false (some 0) true → accept s) :
    ∀ x, 1 < x → ∃ n, max (width x) (width (U x)) ≤ n ∧
      accept (run step start x (U x) n) := by
  intro x hx
  exact ⟨_,Nat.le_refl _,step_check_all step start accept P initial0 initial1
    closed finish0 finish1 x hx _ (Nat.le_refl _)⟩

end SmallMachineRank
