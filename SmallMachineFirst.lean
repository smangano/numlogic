import SmallMachineRepay

/-!
# Arbitrarily high credit at the first return after a specified endpoint

Only the last pair may end at zero. The running balance may be negative
before arrival. The initial program stays fixed as the desired credit grows.
-/
namespace SmallMachineFirst
open SmallMachineReturns SmallMachineZero SmallMachineRepay SmallMachinePairCarry

variable {Q x y z : Nat} {u v g : Int}

/-- Every edge has nonzero source. Consequently a visit to zero at
a pair boundary can only be the end of this walk. -/
inductive Away (Q : Nat) : Nat → Nat → Int → Prop
  | nil (x : Nat) : Away Q x x 0
  | edge {x a : Nat} (pos : 0<x) (lt : x<Q) (bit : a<2)
      (guard : a≠0 ∨ delta Q x=false) :
      Away Q x (nextLow Q (nextLow Q x a) 0) (weight x (nextLow Q x a))
  | append {x y z : Nat} {u v : Int} :
      Away Q x y u → Away Q y z v → Away Q x z (u+v)

theorem Away.path (h : Away Q x y u) : Path Q x y u := by
  induction h with
  | nil => exact .nil _
  | edge _ lt b ok => exact .edge lt b ok
  | append _ _ a b => exact a.append b

theorem Away.copies (h : Away Q x x u) (n : Nat) : Away Q x x (n*u) := by
  induction n with
  | zero => simpa using Away.nil (Q:=Q) x
  | succ n ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact ih.append h

theorem amplify (into : Away Q x z u) (back : Away Q z 0 v)
    (loop : Away Q z z g) (pos : 0<g) (credit target : Int) :
    ∃ w, Away Q x 0 w ∧ target<credit+w := by
  let n := (target-credit-u-v).toNat+1
  have enough : target-credit-u-v < (n : Int) := by unfold n; omega
  have grow := Int.mul_le_mul_of_nonneg_left (show 1≤g by omega)
    (show (0 : Int)≤n by omega)
  rw [Int.mul_one] at grow
  exact ⟨_,(into.append (loop.copies n)).append back,by omega⟩

def test (Q : Nat) : List Nat → Nat → Nat → Int → Bool
  | [], x, y, u => decide (x=y ∧ u=0)
  | a::rest, x, y, u =>
    let m := nextLow Q x a
    decide (0<x ∧ x<Q ∧ a<2 ∧ (a≠0 ∨ delta Q x=false)) &&
      test Q rest (nextLow Q m 0) y (u-weight x m)

theorem sound {w : List Nat} (h : test Q w x y u=true) : Away Q x y u := by
  induction w generalizing x u with
  | nil =>
    simp only [test,decide_eq_true_eq] at h
    rw [h.1,h.2]; exact .nil _
  | cons a w ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨pos,lt,b,ok⟩,rest⟩ := h
    have t := (Away.edge pos lt b ok).append (ih rest)
    rw [show weight x (nextLow Q x a) + (u-weight x (nextLow Q x a)) = u by omega] at t
    exact t

structure Example where
  program : List Nat
  endpoint : Nat
  credit : Int
  into : List Nat
  base : Nat
  outWeight : Int
  lap : List Nat
  gain : Int
  back : List Nat
  backWeight : Int

def valid (k : Nat) (s : Example) :=
  let Q := 2^k
  decide (0<s.endpoint ∧ 0<s.credit ∧ 0<s.gain ∧ s.lap.length≤9) &&
  check Q s.program 0 s.endpoint s.credit &&
  test Q s.into s.endpoint s.base s.outWeight &&
  test Q s.lap s.base s.base s.gain &&
  test Q s.back s.base 0 s.backWeight

theorem high {k : Nat} {s : Example} (ok : valid k s=true) :
    0<s.endpoint ∧ 0<s.credit ∧ Path (2^k) 0 s.endpoint s.credit ∧
    ∀ target : Int, ∃ w, Away (2^k) s.endpoint 0 w ∧ target<s.credit+w := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨p,c,g,_⟩,stem⟩,out⟩,lap⟩,back⟩ := ok
  exact ⟨p,c,certified stem,amplify (sound out) (sound back) (sound lap) g s.credit⟩

end SmallMachineFirst
