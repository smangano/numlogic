import SmallMachineRankHeadLift

/-!
# Placing prescribed binary words on consecutive ticks

A window of m bits on tick j starts at offset j*m from the low end.
Place its input bits at offset j*m+j. Later placements do not change
earlier windows. All prescribed words may differ.
-/

namespace SmallMachineRankHeadLift
open CollatzDescent

/-- An explicit low-bit induction inverts the odd affine multiplier. -/
theorem affine_solve (k z m u : Nat) (small : u < 2^m) :
    ∃ d < 2^m, (z + 3^k*d) % 2^m = u := by
  induction m generalizing z u with
  | zero =>
    simp only [Nat.pow_zero] at small
    exact ⟨0,by decide,by rw [Nat.pow_zero]; omega⟩
  | succ m ih =>
    have odd : 3^k % 2 = 1 := by rw [Nat.pow_mod]; simp
    have bit : ∃ d < 2, (z + 3^k*d) % 2 = u%2 := by
      by_cases same : z%2 = u%2
      · exact ⟨0,by decide,by simpa using same⟩
      exact ⟨1,by decide,by rw [Nat.mul_one]; omega⟩
    obtain ⟨d,hd,bit⟩ := bit
    rw [Nat.pow_succ] at small
    obtain ⟨v,hv,hi⟩ := ih ((z + 3^k*d)/2) (u/2) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (2^m)]
    refine ⟨d+2*v,by omega,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm (3^k) 2,Nat.mod_mul,
      Nat.add_mul_mod_self_left,bit,Nat.add_mul_div_left _ _ (by decide),hi,Nat.mod_add_div]

/-- Changing input bits only at position j+i and above adds an odd
multiple of the change to the quotient at position i on tick j. -/
theorem quotient_lift (p j i d : Nat) :
    iterate (p + 2^(j+i)*d) j / 2^i =
      iterate p j / 2^i + 3^(oddCount p j)*d := by
  rw [Nat.pow_add, Nat.mul_assoc, iterate_add_pow_mul, Nat.mul_left_comm (3^oddCount p j),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

private theorem stable_window (p j i m a d : Nat) (room : j+i+m ≤ a) :
    iterate (p + 2^a*d) j / 2^i % 2^m = iterate p j / 2^i % 2^m := by
  obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le room
  rw [eq,Nat.pow_add,Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc,quotient_lift,
    Nat.mul_left_comm (3^oddCount p j),Nat.add_mul_mod_self_left]

/-- A single residue places the entire list of windows simultaneously. -/
theorem place_windows (r m : Nat) (b : Nat → Nat) (small : ∀ j < r, b j < 2^m) :
    ∃ p < 2^(r+r*m), ∀ j < r, iterate p j / 2^(j*m) % 2^m = b j := by
  induction r with
  | zero => exact ⟨0,Nat.two_pow_pos _,by simp⟩
  | succ r ih =>
    obtain ⟨p,hp,h⟩ := ih (fun j hj => small j (by omega))
    obtain ⟨d,hd,hit⟩ := affine_solve (oddCount p r) (iterate p r / 2^(r*m)) m (b r)
      (small r (by omega))
    refine ⟨p + 2^(r+r*m)*d,?_,?_⟩
    · have le := Nat.mul_le_mul_left (2^(r+r*m)) (Nat.succ_le_of_lt hd)
      rw [Nat.mul_succ] at le
      rw [Nat.succ_mul,show r+1+(r*m+m) = (r+r*m+m)+1 by omega,
        Nat.pow_succ,Nat.pow_add _ (r+r*m) m]
      omega
    intro j hj
    by_cases last : j = r
    · rw [last,quotient_lift,hit]
    have earlier : j+1 ≤ r := by omega
    have le := Nat.mul_le_mul_right m earlier
    rw [Nat.succ_mul] at le
    rw [stable_window p j (j*m) m (r+r*m) d (by omega),h j earlier]

/-- The markers lie within the fixed low pieces used by buffered_endpoints. -/
theorem marked_residues (r m : Nat) (b : Nat → Nat) (small : ∀ j < r, b j < 2^m) :
    let g := r+r*m
    ∃ p < 2^g, ∀ j < r, (iterate p j % 2^(g-j)) / 2^(j*m) % 2^m = b j := by
  obtain ⟨p,hp,h⟩ := place_windows r m b small
  refine ⟨p,hp,?_⟩
  intro j hj
  have le := Nat.mul_le_mul_right m hj
  rw [Nat.succ_mul] at le
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.pow_add,
    Nat.mod_mul_right_div_self,h j hj]


/-- Every high extension of 7325 mod 65536 displays 101 at offsets
0, 3, 6 and 9 on four consecutive ticks. -/
theorem example_7325 (q : Nat) (j : Nat) (lt : j < 4) :
    iterate (7325 + 2^16*q) j / 2^(j*3) % 2^3 = 5 := by
  rw [stable_window _ _ _ _ _ _ (by omega)]
  have all : ∀ i : Fin 4, iterate 7325 i.val / 2^(i.val*3) % 2^3 = 5 := by decide
  exact all ⟨j,lt⟩

end SmallMachineRankHeadLift
