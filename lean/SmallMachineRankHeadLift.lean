import CollatzRunDescent

/-!
# Steering a binary suffix, an orbit segment and a terminal buffer

Read the numeral from the low end for the arithmetic. Fix the low a
bits c first. The next S input bits can be chosen so that the following
S shortcuts have the same parity word as a specified residue u. A final
g-bit input block then sets the g low bits of the endpoint to any p.
All remaining higher digits are free. Their effect at each of the
next g shortcuts is affine, with a known slope and bounded offset.

These are finite identities for the shortcut map. They do not assume
anything about a ranking or a distribution of binary digits.
-/

namespace SmallMachineRankHeadLift

open CollatzDescent CollatzRunDescent

private theorem join_lt {x n y m : Nat} (hx : x < 2^n) (hy : y < 2^m) :
    x + 2^n*y < 2^(n+m) := by
  have h := Nat.mul_le_mul_left (2^n) (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  rw [Nat.pow_add]
  omega

/-- Concatenate the first a parities of c and the first S parities of u.
Injectivity of the parity coding fixes both required residues. -/
theorem steer {c a u S : Nat} (hc : c < 2^a) (hu : u < 2^S) :
    ∃ h < 2^S, iterate (c + 2^a*h) a % 2^S = u := by
  let word (i : Nat) := if i < a then iterate c i % 2 else iterate u (i-a) % 2
  have bits (i : Nat) : word i < 2 := by
    unfold word
    split <;> exact Nat.mod_lt _ (by decide)
  obtain ⟨x,hx,realizes⟩ := parity_prefix_realized word bits (a+S)
  have low : x % 2^a = c := by
    rw [← Nat.mod_eq_of_lt hc]
    apply parity_prefix_injective
    intro i hi
    simpa [word,hi] using realizes i (by omega)
  have high : iterate x a % 2^S = u := by
    rw [← Nat.mod_eq_of_lt hu]
    apply parity_prefix_injective
    intro i hi
    rw [← iterate_add_steps]
    simpa [word,show ¬ a+i < a by omega] using realizes (a+i) (by omega)
  have decomp := Nat.mod_add_div x (2^a)
  rw [low] at decomp
  refine ⟨x / 2^a, ?_, by rwa [decomp]⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr
  rwa [Nat.mul_comm,← Nat.pow_add]

/-- Higher extensions leave all the steered parities unchanged, including
the two endpoint odd counts. -/
theorem steered_lifts {x a u S : Nat} (hit : iterate x a % 2^S = u) (q : Nat) :
    let y := x + 2^(a+S)*q
    iterate y a % 2^S = u ∧
    (∀ i < S, iterate y (a+i) % 2 = iterate u i % 2) ∧
    oddCount y (a+S) = oddCount x a + oddCount u S ∧
    iterate y (a+S) = iterate x (a+S) + 3^(oddCount x a + oddCount u S)*q := by
  have first : iterate x a = u + 2^S*(iterate x a / 2^S) := by
    rw [← hit,Nat.mod_add_div]
  have count : oddCount x (a+S) = oddCount x a + oddCount u S := by
    rw [oddCount_add_steps,first,oddCount_add_pow_mul]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc,iterate_add_pow_mul,
      Nat.mul_left_comm (3^oddCount x a),Nat.add_mul_mod_self_left,hit]
  · intro i hi
    rw [prefix_parity_preserved x q (a+S) (a+i) (by omega),iterate_add_steps,first]
    exact prefix_parity_preserved _ _ _ _ hi
  · rw [oddCount_add_pow_mul,count]
  · rw [iterate_add_pow_mul,count]

/-- On a complete binary period the intercept is smaller than the slope.
The induction consumes one bit and allows the odd branch a quotient
of 0, 1 or 2 at the next smaller width. -/
theorem intercept_lt {x t : Nat} (hx : x < 2^t) :
    iterate x t < 3^oddCount x t := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [Nat.pow_succ] at hx
    rw [iterate_succ,oddCount_succ]
    split
    · next he =>
        rw [Nat.zero_add]
        exact ih (by simp [step,he]; omega)
    · next ho =>
        let y := step x
        have small : y < 3 * 2^t := by simp [y,step,ho]; omega
        have div : y / 2^t < 3 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr small
        have recBound := ih (Nat.mod_lt y (Nat.two_pow_pos t))
        change iterate y t < 3^(1+oddCount y t)
        rw [← Nat.mod_add_div y (2^t),iterate_add_pow_mul,oddCount_add_pow_mul,
          Nat.pow_add,Nat.pow_one]
        have mul := Nat.mul_le_mul_left (3^oddCount (y % 2^t) t)
          (show y / 2^t ≤ 2 by omega)
        omega

private theorem scaled_intercept {x t m : Nat} (hx : x < 2^(t+m)) :
    iterate x t / 2^m < 3^oddCount x t := by
  have div : x / 2^t < 2^m := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr
    rwa [Nat.mul_comm,← Nat.pow_add]
  have bound := intercept_lt (Nat.mod_lt x (Nat.two_pow_pos t))
  have mul := Nat.mul_le_mul_left (3^oddCount (x % 2^t) t) (Nat.succ_le_of_lt div)
  rw [Nat.mul_succ] at mul
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr
  rw [← Nat.mod_add_div x (2^t),iterate_add_pow_mul,oddCount_add_pow_mul]
  omega

private theorem lift_at {x t m k p : Nat} (hx : x < 2^(t+m))
    (count : oddCount x t = k) (tail : iterate x t % 2^m = p) :
    ∃ e < 3^k, ∀ q,
      iterate (x + 2^(t+m)*q) t = p + 2^m*(e + 3^k*q) ∧
      oddCount (x + 2^(t+m)*q) t = k := by
  refine ⟨iterate x t / 2^m, by rw [← count]; exact scaled_intercept hx, ?_⟩
  intro q
  rw [Nat.pow_add,Nat.mul_assoc,iterate_add_pow_mul,oddCount_add_pow_mul,count]
  rw [Nat.mul_add,← Nat.add_assoc,← tail,Nat.mod_add_div]
  rw [Nat.mul_left_comm (3^k)]
  exact ⟨rfl,rfl⟩

/-- If the g bits at tick t equal p, one fixed input word determines
all g+1 endpoint formulas before the arbitrary high part q is chosen. -/
theorem buffered_endpoints {x t p g : Nat} (hx : x < 2^(t+g))
    (hit : iterate x t % 2^g = p) (j : Nat) (hj : j ≤ g) :
    let k := oddCount x t + oddCount p j
    ∃ e < 3^k, ∀ q,
      iterate (x + 2^(t+g)*q) (t+j) =
        iterate p j % 2^(g-j) + 2^(g-j)*(e + 3^k*q) ∧
      oddCount (x + 2^(t+g)*q) (t+j) = k := by
  have start : iterate x t = p + 2^j*(2^(g-j)*(iterate x t / 2^g)) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hj,← hit,Nat.mod_add_div]
  have count : oddCount x (t+j) = oddCount x t + oddCount p j := by
    rw [oddCount_add_steps,start,oddCount_add_pow_mul]
  have tail : iterate x (t+j) % 2^(g-j) = iterate p j % 2^(g-j) := by
    rw [iterate_add_steps,start,iterate_add_pow_mul,
      Nat.mul_left_comm (3^oddCount p j),Nat.add_mul_mod_self_left]
  have length : t+j+(g-j) = t+g := by omega
  have small : x < 2^(t+j+(g-j)) := by rwa [length]
  simpa only [length] using lift_at small count tail

/-- Choose the middle input block h and then a buffer d. This realizes
the prescribed low bits c, the following S-tick parity word of u, and
the prescribed terminal residue p, simultaneously for every high part.
Apply buffered_endpoints with t = a+S to read off any later endpoint. -/
theorem steer_with_buffer {c a u S p g : Nat}
    (hc : c < 2^a) (hu : u < 2^S) (hp : p < 2^g) :
    ∃ h < 2^S, ∃ d < 2^g,
      let x := c + 2^a*h + 2^(a+S)*d
      x < 2^(a+S+g) ∧ iterate x (a+S) % 2^g = p ∧
      oddCount x (a+S) = oddCount c a + oddCount u S ∧
      ∀ q, let y := x + 2^(a+S+g)*q
           y % 2^a = c ∧ iterate y a % 2^S = u ∧
           (∀ i < S, iterate y (a+i) % 2 = iterate u i % 2) ∧
           iterate y (a+S) % 2^g = p := by
  obtain ⟨h,hh,mid⟩ := steer hc hu
  have short := join_lt hc hh
  obtain ⟨d,hd,hit⟩ := steer short hp
  have count := (steered_lifts mid d).2.2.1
  rw [oddCount_add_pow_mul c h a] at count
  refine ⟨h,hh,d,hd,join_lt short hd,hit,count,?_⟩
  intro q
  have low := (steered_lifts hit q).1
  have higher := steered_lifts mid (d + 2^g*q)
  dsimp only at higher ⊢
  rw [Nat.mul_add (2^(a+S)),← Nat.add_assoc,← Nat.mul_assoc,← Nat.pow_add] at higher
  refine ⟨?_,higher.1,higher.2.1,low⟩
  rw [Nat.add_assoc a S g, Nat.pow_add 2 a, Nat.pow_add 2 a,
    Nat.mul_assoc (2^a), Nat.mul_assoc (2^a),
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

end SmallMachineRankHeadLift
