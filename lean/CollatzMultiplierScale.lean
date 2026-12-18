import CollatzMultiplierMachine

/-!
# Signed rational scaling by a bounded carry

For odd c and d, compute the unique low bits of y satisfying c*y = d*x
modulo the word size. The carry is the signed difference between the
scaled prefixes divided by the current power of two.
-/
namespace CollatzMultiplier

private abbrev Carry (c d : Int) := {r : Int // r.natAbs ≤ c.natAbs + d.natAbs}

private def carryFlip {c d : Int} (r : Carry c d) : Bool := decide (r.val % 2 = 1)

private def advance {c d : Int} (r : Carry c d) (i : Nat) : Carry c d :=
  ⟨(r.val + d * ↑(i%2) - c * ↑(bit (carryFlip r) (i%2))) / 2, by
    have bound := r.property
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e <;>
      cases f : carryFlip r <;> simp [bit, e] <;> omega⟩

private theorem carry_eq {c d : Int} (hc : c%2=1) (hd : d%2=1)
    (r : Carry c d) (x : Nat) :
    r.val + d * ↑(x%2) - c * ↑(bit (carryFlip r) (x%2)) =
      2 * (advance r (x%2)).val := by
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e|e <;>
    by_cases odd : r.val % 2 = 1 <;> simp [advance, bit, carryFlip, e, odd] <;> omega

private def scaler (c d : Int) : Machine where
  State := Carry c d
  start := ⟨0, by simp⟩
  q := 2 * (c.natAbs + d.natAbs) + 1
  encode r := ⟨(r.val + ↑(c.natAbs+d.natAbs)).toNat, by have := r.property; omega⟩
  inj := by
    intro r s e
    have eq := congrArg Fin.val e
    dsimp only at eq
    have hr := r.property
    have hs := s.property
    apply Subtype.ext
    omega
  flip := carryFlip
  next := advance

private theorem carry_invariant {c d : Int} (hc : c%2=1) (hd : d%2=1)
    (n x : Nat) (r : Carry c d) :
    (2:Int)^n ∣ r.val + d * (x:Int) - c * ↑((scaler c d).read r n x) := by
  induction n generalizing r x with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (x/2) (advance r (x%2))
    refine ⟨t, ?_⟩
    rw [Machine.read, Int.natCast_add, Int.natCast_mul, Int.pow_succ]
    have eq := carry_eq hc hd r x
    have dec : (x:Int) = ↑(x%2) + 2 * ↑(x/2) := by omega
    have prod := congrArg (d * ·) dec
    dsimp only at prod
    change r.val + d * ↑x - c * (↑(bit (carryFlip r) (x%2)) +
      2 * ↑((scaler c d).read (advance r (x%2)) n (x/2))) = 2^n * 2 * t
    rw [prod, Int.mul_add, Int.mul_left_comm d, Int.mul_add c, Int.mul_left_comm c,
      Int.mul_comm ((2:Int)^n) 2, Int.mul_assoc, ← ht]
    omega

/-- A single reversible finite-state machine scales by d/c at every
precision, including negative odd numerators and denominators. -/
theorem scale (c d : Int) (hc : c%2=1) (hd : d%2=1) :
    ∃ M : Machine, M.q = 2 * (c.natAbs + d.natAbs) + 1 ∧ ∀ n x : Nat,
      (c * (M.run n x : Int)) % (2:Int)^n = (d * (x:Int)) % (2:Int)^n := by
  refine ⟨scaler c d, rfl, fun n x => ?_⟩
  symm
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have eq := carry_invariant hc hd n x ⟨0, by simp⟩
  rw [Int.zero_add] at eq
  exact eq

end CollatzMultiplier
