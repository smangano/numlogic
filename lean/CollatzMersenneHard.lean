import CollatzMersenneMerges
import CollatzMersenneGapTwo

/-!
# Repeated post-crest mergers for Mersenne starts

Two pairs of accelerated Collatz trajectories return to the same affine form
at a smaller scale. A prescribed finite number of returns can be followed by
an exact merger. The Mersenne applications keep track of both clocks and both
odd counts.
-/

namespace CollatzMersenneHard

open CollatzDescent CollatzRunDescent
open CollatzMersenneMerges (mersenne)

private theorem lifted_block (a q t b e : Nat)
    (endpoint : iterate a t = b) (count : oddCount a t = e) :
    iterate (a + 2^t*q) t = b + 3^e*q ∧ oddCount (a + 2^t*q) t = e := by
  rw [iterate_add_pow_mul, oddCount_add_pow_mul, endpoint, count]
  exact ⟨rfl, rfl⟩

/-- A pair at distance one returns to distance one after two steps. -/
theorem adjacent_return (q : Nat) :
    iterate (1+4*q) 2 = 1+3*q ∧ iterate (2+4*q) 2 = 2+3*q ∧
    oddCount (1+4*q) 2 = 1 ∧ oddCount (2+4*q) 2 = 1 := by
  obtain ⟨a, c⟩ := lifted_block 1 q 2 1 1 (by decide) (by decide)
  obtain ⟨b, d⟩ := lifted_block 2 q 2 2 1 (by decide) (by decide)
  exact ⟨a, b, c, d⟩

/-- Every adjacent return above the fixed point 1 strictly decreases. -/
theorem adjacent_return_lt (q : Nat) (positive : 0 < q) :
    iterate (1+4*q) 2 < 1+4*q := by
  rw [(adjacent_return q).1]
  omega

/-- On the other odd residue modulo four, the adjacent pair becomes a
factor-nine pair with reversed orientation. -/
theorem adjacent_to_nine (q : Nat) :
    iterate (4+4*q) 2 = 1+q ∧ iterate (3+4*q) 2 = 9*(1+q)-1 ∧
    oddCount (4+4*q) 2 = 0 ∧ oddCount (3+4*q) 2 = 2 := by
  obtain ⟨a, c⟩ := lifted_block 4 q 2 1 0 (by decide) (by decide)
  obtain ⟨b, d⟩ := lifted_block 3 q 2 8 2 (by decide) (by decide)
  refine ⟨?_, ?_, c, d⟩
  · simpa only [Nat.pow_zero, Nat.one_mul] using a
  · rw [b]
    omega

/-- In the residue 4 modulo 8 the adjacent pair coalesces in three steps. -/
theorem adjacent_merge (q : Nat) :
    iterate (4+8*q) 3 = iterate (5+8*q) 3 ∧
    oddCount (4+8*q) 3 = oddCount (5+8*q) 3 := by
  obtain ⟨a, c⟩ := lifted_block 4 q 3 2 1 (by decide) (by decide)
  obtain ⟨b, d⟩ := lifted_block 5 q 3 2 1 (by decide) (by decide)
  exact ⟨a.trans b.symm, c.trans d.symm⟩

/-- The exact number of adjacent returns is specified by the power of four
in the distance from the fixed point 1. -/
theorem adjacent_returns_then_merge (x j p : Nat)
    (form : x = 1+4^j*p) (exit : (3^j*p) % 8 = 3) :
    iterate x (2*j+3) = iterate (x+1) (2*j+3) ∧
    oddCount x (2*j+3) = oddCount (x+1) (2*j+3) := by
  induction j generalizing x p with
  | zero =>
      simp at form exit ⊢
      have xform : x = 4+8*(p/8) := by
        have div := Nat.mod_add_div p 8
        omega
      simpa only [xform, show ∀ q : Nat, 4+8*q+1 = 5+8*q by intro q; omega]
        using adjacent_merge (p/8)
  | succ j ih =>
      let q := 4^j*p
      have source : x = 1+4*q := by
        simpa only [q, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (4^j) 4]
          using form
      have sourceNext : x+1 = 2+4*q := by omega
      have back : 1+3*q = 1+4^j*(3*p) := by
        dsimp [q]
        congr 1
        ac_rfl
      have reducedExit : (3^j*(3*p)) % 8 = 3 := by
        simpa only [Nat.pow_succ, Nat.mul_assoc] using exit
      obtain ⟨a, b, c, d⟩ := adjacent_return q
      obtain ⟨ends, counts⟩ := ih (1+3*q) (3*p) back reducedExit
      have next : 1+3*q+1 = 2+3*q := by omega
      rw [next] at ends counts
      rw [show 2*(j+1)+3 = 2+(2*j+3) by omega,
        iterate_add_steps x, iterate_add_steps (x+1),
        oddCount_add_steps x, oddCount_add_steps (x+1)]
      rw [sourceNext, source, a, b, c, d, ends, counts]
      exact ⟨rfl, rfl⟩

/-- For x = 5 mod 8, both members of (x, 9x-1) keep their affine
relation after three steps, and the smaller member strictly decreases. -/
theorem nine_return (q : Nat) :
    let x := 5+8*q
    let y := 2+3*q
    iterate x 3 = y ∧ iterate (9*x-1) 3 = 9*y-1 ∧
    oddCount x 3 = 1 ∧ oddCount (9*x-1) 3 = 1 ∧ y < x := by
  obtain ⟨a, c⟩ := lifted_block 5 q 3 2 1 (by decide) (by decide)
  obtain ⟨b, d⟩ := lifted_block 44 (9*q) 3 17 1 (by decide) (by decide)
  dsimp only
  rw [show 9*(5+8*q)-1 = 44+8*(9*q) by omega, a, b, c, d]
  omega

/-- In the residue 25 modulo 64 the pair coalesces, with two more odd
steps on the smaller member's side. -/
theorem nine_merge (q : Nat) :
    let x := 25+64*q
    iterate x 6 = iterate (9*x-1) 6 ∧
    oddCount x 6 = oddCount (9*x-1) 6+2 := by
  obtain ⟨a, c⟩ := lifted_block 25 q 6 11 3 (by decide) (by decide)
  obtain ⟨b, d⟩ := lifted_block 224 (9*q) 6 11 1 (by decide) (by decide)
  dsimp only
  rw [show 9*(25+64*q)-1 = 224+64*(9*q) by omega, a, b, c, d]
  omega

/-- The number of returns of (x, 9x-1) is specified by the power of eight
in 5x-1. The odd-count surplus at the merger is independent of that number. -/
theorem nine_returns_then_merge (x j p : Nat)
    (form : 5*x = 1+8^j*p) (exit : (3^j*p) % 64 = 60) :
    iterate x (3*j+6) = iterate (9*x-1) (3*j+6) ∧
    oddCount x (3*j+6) = oddCount (9*x-1) (3*j+6)+2 := by
  induction j generalizing x p with
  | zero =>
      simp at form exit ⊢
      have residue : x % 64 = 25 := by
        have div₁ := Nat.mod_add_div p 64
        have div₂ := Nat.mod_add_div x 64
        omega
      have xform : x = 25+64*(x/64) := by
        have div := Nat.mod_add_div x 64
        omega
      exact (congrArg (fun n =>
        iterate n 6 = iterate (9*n-1) 6 ∧
        oddCount n 6 = oddCount (9*n-1) 6+2) xform).mpr (nine_merge (x/64))
  | succ j ih =>
      let q := x/8
      let y := 2+3*q
      have scaled : 5*x = 1+8*(8^j*p) := by
        simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (8^j) 8] using form
      have source : x = 5+8*q := by
        dsimp [q]
        have div := Nat.mod_add_div x 8
        omega
      have back : 5*y = 1+8^j*(3*p) := by
        have product : 8^j*(3*p) = 3*(8^j*p) := by ac_rfl
        rw [product]
        dsimp [y]
        omega
      have reducedExit : (3^j*(3*p)) % 64 = 60 := by
        simpa only [Nat.pow_succ, Nat.mul_assoc] using exit
      obtain ⟨a, b, c, d, _⟩ := nine_return q
      obtain ⟨ends, counts⟩ := ih y (3*p) back reducedExit
      have sourceHi : 9*x-1 = 9*(5+8*q)-1 := congrArg (fun n => 9*n-1) source
      rw [show 3*(j+1)+6 = 3+(3*j+6) by omega,
        iterate_add_steps x, iterate_add_steps (9*x-1),
        oddCount_add_steps x, oddCount_add_steps (9*x-1)]
      rw [sourceHi, source, a, b, c, d]
      change iterate y (3*j+6) = iterate (9*y-1) (3*j+6) ∧
        1+oddCount y (3*j+6) = (1+oddCount (9*y-1) (3*j+6))+2
      exact ⟨ends, by omega⟩

/-- The all-odd prefix has a separate clock for each starting exponent. -/
theorem mersenne_crest_prefix (r t : Nat) :
    iterate (mersenne r) (r+t) = iterate (3^r-1) t ∧
    oddCount (mersenne r) (r+t) = r+oddCount (3^r-1) t := by
  have a : iterate (mersenne r) r = 3^r-1 := by
    simpa [mersenne] using iterate_two_pow_mul_sub_one 1 r (by decide)
  have b : oddCount (mersenne r) r = r := by
    simpa [mersenne] using oddCount_two_pow_mul_sub_one 1 r (by decide)
  rw [iterate_add_steps, oddCount_add_steps, a, b]
  exact ⟨rfl, rfl⟩

/-- In the even-M branch the two crests normalize to (x, 9x-1). -/
theorem normalize_nine (s q : Nat) (low : 3^s = 9+64*q) :
    let x := 1+6*q
    iterate (3^s-1) 5 = x ∧ iterate (3^(s+1)-1) 5 = 9*x-1 ∧
    oddCount (3^s-1) 5 = 1 ∧ oddCount (3^(s+1)-1) 5 = 2 := by
  have a : 3^s-1 = 8+32*(2*q) := by omega
  have b : 3^(s+1)-1 = 26+32*(6*q) := by rw [Nat.pow_succ, low]; omega
  obtain ⟨c, e⟩ := lifted_block 8 (2*q) 5 1 1 (by decide) (by decide)
  obtain ⟨d, f⟩ := lifted_block 26 (6*q) 5 8 2 (by decide) (by decide)
  dsimp only
  rw [a, b, c, d, e, f]
  omega

/-- In the odd-M branch the larger start reaches the smaller member of
the adjacent pair. -/
theorem normalize_adjacent (s q : Nat) (low : 3^s = 25+64*q) :
    let x := 7+18*q
    iterate (3^s-1) 5 = x+1 ∧ iterate (3^(s+1)-1) 5 = x ∧
    oddCount (3^s-1) 5 = 2 ∧ oddCount (3^(s+1)-1) 5 = 1 := by
  have a : 3^s-1 = 24+32*(2*q) := by omega
  have b : 3^(s+1)-1 = 74+32*(6*q) := by rw [Nat.pow_succ, low]; omega
  obtain ⟨c, e⟩ := lifted_block 24 (2*q) 5 8 2 (by decide) (by decide)
  obtain ⟨d, f⟩ := lifted_block 74 (6*q) 5 7 1 (by decide) (by decide)
  dsimp only
  rw [a, b, c, d, e, f]
  omega

/-- A gap-one merger with equal odd counts has exactly half the inverse
cost on the smaller exponent's path, expressed by cross multiplication. -/
theorem half_cost_of_equal_counts (s t : Nat)
    (same : oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t)) :
    2^(s+1+t) * 3^oddCount (mersenne s) (s+t) =
      2 * (2^(s+t) * 3^oddCount (mersenne (s+1)) (s+1+t)) := by
  rw [same, show s+1+t = (s+t)+1 by omega, Nat.pow_succ 2]
  ac_rfl

/-- The even-M normalization followed by any prescribed number of returns
and a terminal merger. Here s is the smaller of the two exponents. -/
theorem mersenne_nine_merger (s q j p : Nat) (low : 3^s = 9+64*q)
    (form : 5*(1+6*q) = 1+8^j*p) (exit : (3^j*p) % 64 = 60) :
    let t := 11+3*j
    iterate (mersenne s) (s+t) = iterate (mersenne (s+1)) (s+1+t) ∧
    oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t) := by
  obtain ⟨a, b, c, d⟩ := normalize_nine s q low
  obtain ⟨ends, counts⟩ := nine_returns_then_merge (1+6*q) j p form exit
  dsimp only
  obtain ⟨e, g⟩ := mersenne_crest_prefix s (11+3*j)
  obtain ⟨f, h⟩ := mersenne_crest_prefix (s+1) (11+3*j)
  rw [e, f, g, h, show 11+3*j = 5+(3*j+6) by omega,
    iterate_add_steps (3^s-1), iterate_add_steps (3^(s+1)-1),
    oddCount_add_steps (3^s-1), oddCount_add_steps (3^(s+1)-1), a, b, c, d]
  exact ⟨ends, by omega⟩

/-- The odd-M normalization followed by any prescribed number of returns
and a terminal merger. -/
theorem mersenne_adjacent_merger (s q j p : Nat) (low : 3^s = 25+64*q)
    (form : 7+18*q = 1+4^j*p) (exit : (3^j*p) % 8 = 3) :
    let t := 8+2*j
    iterate (mersenne s) (s+t) = iterate (mersenne (s+1)) (s+1+t) ∧
    oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t) := by
  obtain ⟨a, b, c, d⟩ := normalize_adjacent s q low
  obtain ⟨ends, counts⟩ := adjacent_returns_then_merge (7+18*q) j p form exit
  dsimp only
  obtain ⟨e, g⟩ := mersenne_crest_prefix s (8+2*j)
  obtain ⟨f, h⟩ := mersenne_crest_prefix (s+1) (8+2*j)
  rw [e, f, g, h, show 8+2*j = 5+(2*j+3) by omega,
    iterate_add_steps (3^s-1), iterate_add_steps (3^(s+1)-1),
    oddCount_add_steps (3^s-1), oddCount_add_steps (3^(s+1)-1), a, b, c, d]
  exact ⟨ends.symm, by omega⟩

/-- An odd-M normalization with base 3 modulo 4 can take the
factor-nine route after two additional steps. -/
theorem mersenne_adjacent_to_nine_merger (s q k j p : Nat)
    (low : 3^s = 25+64*q) (entry : 7+18*q = 3+4*k)
    (form : 5*(1+k) = 1+8^j*p) (exit : (3^j*p) % 64 = 60) :
    let t := 13+3*j
    iterate (mersenne s) (s+t) = iterate (mersenne (s+1)) (s+1+t) ∧
    oddCount (mersenne s) (s+t) = oddCount (mersenne (s+1)) (s+1+t) := by
  obtain ⟨a, b, c, d⟩ := normalize_adjacent s q low
  obtain ⟨e, f, g, h⟩ := adjacent_to_nine k
  obtain ⟨ends, counts⟩ := nine_returns_then_merge (1+k) j p form exit
  have entered : (7+18*q)+1 = 4+4*k := by omega
  have tt : 13+3*j = 5+(2+(3*j+6)) := by omega
  dsimp only
  obtain ⟨u, w⟩ := mersenne_crest_prefix s (13+3*j)
  obtain ⟨v, z⟩ := mersenne_crest_prefix (s+1) (13+3*j)
  rw [u, v, w, z, tt,
    iterate_add_steps (3^s-1) 5, iterate_add_steps (3^(s+1)-1) 5,
    oddCount_add_steps (3^s-1) 5, oddCount_add_steps (3^(s+1)-1) 5,
    a, b, c, d, entered, entry,
    iterate_add_steps (4+4*k) 2, iterate_add_steps (3+4*k) 2,
    oddCount_add_steps (4+4*k) 2, oddCount_add_steps (3+4*k) 2,
    e, f, g, h]
  exact ⟨ends, by omega⟩

/-- The gap-one merger also joins the Mersenne start two exponents below
the original, with exactly one quarter of the original inverse cost. -/
theorem quarter_cost_of_gap_one_merger (p t : Nat) (odd : p % 2 = 1) (time : 2 ≤ t)
    (merge : iterate (mersenne (p+1)) (p+1+t) =
      iterate (mersenne (p+2)) (p+2+t))
    (same : oddCount (mersenne (p+1)) (p+1+t) =
      oddCount (mersenne (p+2)) (p+2+t)) :
    iterate (mersenne p) (p+t) = iterate (mersenne (p+2)) (p+2+t) ∧
    2^(p+2+t) * 3^oddCount (mersenne p) (p+t) =
      4 * (2^(p+t) * 3^oddCount (mersenne (p+2)) (p+2+t)) := by
  obtain ⟨ends, counts⟩ :=
    CollatzMersenneGapTwo.odd_exponent_mersenne_gap_two_join_with_slope p odd
  change iterate (mersenne p) (p+2) = iterate (mersenne (p+1)) (p+3) at ends
  change oddCount (mersenne p) (p+2) = oddCount (mersenne (p+1)) (p+3) at counts
  have a : p+t = (p+2)+(t-2) := by omega
  have b : p+1+t = (p+3)+(t-2) := by omega
  have joined : iterate (mersenne p) (p+t) = iterate (mersenne (p+1)) (p+1+t) := by
    rw [a, b, iterate_add_steps (mersenne p) (p+2) (t-2),
      iterate_add_steps (mersenne (p+1)) (p+3) (t-2), ends]
  have slope : oddCount (mersenne p) (p+t) = oddCount (mersenne (p+1)) (p+1+t) := by
    rw [a, b, oddCount_add_steps (mersenne p) (p+2) (t-2),
      oddCount_add_steps (mersenne (p+1)) (p+3) (t-2), ends, counts]
  refine ⟨joined.trans merge, ?_⟩
  rw [slope, same]
  have scale : (2:Nat)^(p+2+t) = 4*2^(p+t) := by
    rw [show p+2+t = 2+(p+t) by omega, Nat.pow_add]
  rw [scale, Nat.mul_assoc]

end CollatzMersenneHard
