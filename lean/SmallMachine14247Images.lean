import SmallMachine14247Deadline
/-!
# Symbolic forward images for 14247

A tree branches on the low bit. Its children store the remaining high
parts of the even and odd elements. The singleton zero is a leaf. The
nodes need not be reduced, so extra high zero branches are legal.

The soundness proof transports membership through each operation. This
lets the kernel check a fixed input width by evaluating a Boolean test.
There is no assumption that results at one width extend to larger ones.
-/

namespace SmallMachine14247
open SmallMachineSlow
open SmallMachineRegular (width)

inductive Tree where
  | empty
  | tip
  | split (l r : Tree)

namespace Tree

def addZero : Tree → Tree
  | empty | tip => tip
  | split l r => split (addZero l) r

def union : Tree → Tree → Tree
  | empty, t => t
  | tip, t => addZero t
  | split l r, empty => split l r
  | split l r, tip => split (addZero l) r
  | split l r, split u v => split (union l u) (union r v)

/-- A writes the complemented bit, B writes one on either input, and C
copies the bit. At a zero leaf append the actual flush in that state. -/
def raw (q : State) : Tree → Tree
  | empty => empty
  | tip => if q = 0 then split empty (split empty tip)
           else if q = 1 then split empty tip else tip
  | split l r =>
    if q = 0 then split (raw 2 r) (raw 1 l)
    else if q = 1 then split empty (union (raw 2 l) (raw 2 r))
    else split (raw 2 l) (raw 0 r)

def drop : Tree → Tree
  | split l r => union l r
  | t => t

def full : Nat → Tree
  | 0 => tip
  | n+1 => split (full n) (full n)

def after (s : Tree) : Nat → Tree
  | 0 => s
  | t+1 => drop (raw 0 (after s t))

/-- At a leaf the complete word has value a. Otherwise b is the
place value of the next bit to be read. -/
def test (a b : Nat) : Tree → Bool
  | empty => true
  | tip => decide (OnCycle a)
  | split l r => test a (2*b) l && test (a+b) (2*b) r

def check (n : Nat) : Bool := test 0 1 (after (full n) (2*n+3))

inductive Has : Tree → Nat → Prop where
  | zero : Has tip 0
  | even {l r x} : Has l x → Has (split l r) (2*x)
  | odd {l r x} : Has r x → Has (split l r) (1+2*x)

private theorem inserted (s : Tree) : Has (addZero s) 0 := by
  induction s with
  | empty | tip => exact .zero
  | split l r ih _ => exact .even (x := 0) ih

private theorem kept {s x} (h : Has s x) : Has (addZero s) x := by
  induction h with
  | zero => exact .zero
  | even _ ih => exact .even ih
  | odd hx _ => exact .odd hx

theorem left {s x} (h : Has s x) (t : Tree) : Has (union s t) x := by
  induction h generalizing t with
  | zero => exact inserted t
  | even hx ih =>
    cases t with
    | empty => exact .even hx
    | tip => exact .even (kept hx)
    | split u v => exact .even (ih u)
  | odd hx ih =>
    cases t with
    | empty | tip => exact .odd hx
    | split u v => exact .odd (ih v)

theorem right (s : Tree) {t x} (h : Has t x) : Has (union s t) x := by
  induction h generalizing s with
  | zero =>
    cases s with
    | empty | tip => exact .zero
    | split l r => exact .even (x := 0) (inserted l)
  | even hx ih =>
    cases s with
    | empty => exact .even hx
    | tip => exact .even (kept hx)
    | split l r => exact .even (ih l)
  | odd hx ih =>
    cases s with
    | empty | tip => exact .odd hx
    | split l r => exact .odd (ih r)

private theorem states (q : State) : q = 0 ∨ q = 1 ∨ q = 2 := by
  revert q
  decide +kernel

theorem scan_mem {s x} (h : Has s x) (q : State) :
    Has (raw q s) (scan 14247 q x) := by
  induction h generalizing q with
  | zero =>
    rw [scan_zero]
    rcases states q with rfl | rfl | rfl
    · exact .odd (x := 1) (.odd (x := 0) .zero)
    · exact .odd (x := 0) .zero
    · exact .zero
  | @even l r x _ ih =>
    rw [scan_step flushes, show low (2*x) = 0 from Fin.ext (by change 2*x%2 = 0; omega),
        show 2*x/2 = x by omega]
    rcases states q with rfl | rfl | rfl
    · exact .odd (ih 1)
    · exact .odd (left (ih 2) (raw 2 r))
    · rw [show out 14247 2 0 = 0 by decide, Nat.zero_add]
      exact .even (ih 2)
  | @odd l r x _ ih =>
    rw [scan_step flushes, show low (1+2*x) = 1 from
        Fin.ext (by change (1+2*x)%2 = 1; omega), show (1+2*x)/2 = x by omega]
    rcases states q with rfl | rfl | rfl
    · rw [show out 14247 0 1 = 0 by decide, Nat.zero_add]
      exact .even (ih 2)
    · exact .odd (right (raw 2 l) (ih 2))
    · exact .odd (ih 0)

theorem drop_mem {s x} (h : Has s x) : Has (drop s) (x/2) := by
  cases h with
  | zero => exact .zero
  | @even l r x hx =>
    rw [show 2*x/2 = x by omega]
    exact left hx r
  | @odd l r x hx =>
    rw [show (1+2*x)/2 = x by omega]
    exact right l hx

theorem after_mem {s x} (h : Has s x) (t : Nat) :
    Has (after s t) (run 14247 x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact drop_mem (scan_mem ih 0)

theorem full_mem {n x} (hw : width x ≤ n) : Has (full n) x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x = 0
    · subst x; exact .zero
    rw [width, if_neg hx] at hw
    omega
  | succ n ih =>
    have h : width (x/2) ≤ n := by
      by_cases hx : x = 0
      · subst x; rw [Nat.zero_div, width, if_pos rfl]; omega
      rw [width, if_neg hx] at hw
      omega
    have sub := ih h
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · conv => rhs; rw [show x = 2*(x/2) by omega]
      exact .even sub
    · conv => rhs; rw [show x = 1+2*(x/2) by omega]
      exact .odd sub

theorem test_sound {s x} (h : Has s x) (a b : Nat) (ok : test a b s = true) :
    OnCycle (a + b*x) := by
  induction h generalizing a b with
  | zero => simpa [test] using ok
  | even _ ih =>
    rw [test, Bool.and_eq_true] at ok
    simpa only [Nat.mul_assoc, Nat.mul_comm 2 b] using ih a (2*b) ok.1
  | odd _ ih =>
    rw [test, Bool.and_eq_true] at ok
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm b 2]
    exact ih (a+b) (2*b) ok.2

theorem check_sound {n x : Nat} (ok : check n = true) (hw : width x ≤ n) :
    OnCycle (run 14247 x (2*n+3)) := by
  simpa using test_sound (after_mem (full_mem hw) (2*n+3)) 0 1 ok

end Tree
end SmallMachine14247
