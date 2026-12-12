import CollatzPairNo11
import CollatzPairWindows

/-!
# A limitation on ranks for isolated pair labels

The physical finite word 1 0^k 1 0^k 1 returns twice to the same
dyadic shell immediately after a 1. For arbitrarily large k, this
prevents a decreasing rank whose value is constant across the odd
multiples of 8^k. The rank may distinguish the previous pair label.
-/

namespace CollatzPairNo11Rank

open CollatzBalancedPairs CollatzPairWindows CollatzPairNo11

namespace Polynomial

/-- Horner evaluation, with coefficients in increasing order of degree. -/
def eval : List Int → Int → Int
  | [], _ => 0
  | c :: p, x => c + x * eval p x

private theorem odd_part (c : Int) (hc : c ≠ 0) :
    ∃ v : Nat, ∃ u : Int, u%2 = 1 ∧ c = 2^v*u := by
  by_cases odd : c%2 = 1
  · exact ⟨0,c,odd,by simp⟩
  let b := c/2
  have eq : c = 2*b := by dsimp [b]; omega
  have bn : b ≠ 0 := by omega
  have absh : c.natAbs = 2*b.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs eq
  have bp := Int.natAbs_pos.mpr bn
  have _ : b.natAbs < c.natAbs := by omega
  obtain ⟨v,u,hu,rep⟩ := odd_part b bn
  exact ⟨v+1,u,hu,by rw [eq, rep, Int.pow_succ]; ac_rfl⟩
termination_by c.natAbs

private theorem eight_power (k : Nat) : (8 : Int)^k = 2^(3*k) := by
  rw [Int.pow_mul]; rfl

/-- On each sufficiently high shell a polynomial either vanishes throughout
or has the same exact power of 2 at all odd multiples. -/
theorem common_order (p : List Int) : ∃ K : Nat, ∀ k ≥ K,
    (∀ a : Nat, a%2 = 1 → eval p (8^k*a) = 0) ∨
    (∃ v : Nat, ∀ a : Nat, a%2 = 1 →
      ∃ u : Int, u%2 = 1 ∧ eval p (8^k*a) = 2^v*u) := by
  induction p with
  | nil => exact ⟨0,fun _ _ => Or.inl (fun _ _ => rfl)⟩
  | cons c p ih =>
    by_cases hc : c = 0
    · subst c
      obtain ⟨K,hK⟩ := ih
      refine ⟨K,?_⟩
      intro k hk
      rcases hK k hk with zero | ⟨v,hv⟩
      · left
        intro a ha
        simp [eval,zero a ha]
      · right
        refine ⟨3*k+v,?_⟩
        intro a ha
        obtain ⟨u,hu,rep⟩ := hv a ha
        refine ⟨a*u,?_,?_⟩
        · rw [Int.mul_emod,hu,show (a : Int)%2 = 1 by omega]; decide
        · simp only [eval,Int.zero_add,rep]
          rw [Int.pow_add, eight_power]; ac_rfl
    · obtain ⟨v,u,hu,rep⟩ := odd_part c hc
      refine ⟨v+1,?_⟩
      intro k hk
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show v+1 ≤ 3*k by omega)
      let b : Int := 2^j
      have factor : (8 : Int)^k = 2^v * (2*b) := by
        rw [eight_power, hj, Int.pow_add, Int.pow_succ]
        dsimp [b]; ac_rfl
      right
      refine ⟨v,?_⟩
      intro a ha
      let h := b * a * eval p (8^k*a)
      refine ⟨u+2*h,by simpa only [Int.add_mul_emod_self_left] using hu,?_⟩
      calc eval (c::p) (8^k*a) = c + ((8:Int)^k*a)*eval p (8^k*a) := rfl
           _ = 2^v * (u + 2*h) := by
             rw [rep,Int.mul_add]
             apply congrArg ((2:Int)^v*u + ·)
             dsimp [h]
             rw [factor]
             ac_rfl

private theorem pow_dvd {r s : Nat} (h : r ≤ s) :
    ((2 : Int)^r) ∣ 2^s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨2^j,Int.pow_add 2 r j⟩

private theorem exact_order {s : Nat} {u : Int} (uodd : u%2 = 1) (r : Nat) :
    ((2:Int)^r ∣ 2^s*u) ↔ r ≤ s := by
  constructor
  · intro hd
    by_cases h : r ≤ s
    · exact h
    have larger := pow_dvd (show s+1 ≤ r by omega)
    have d := Int.dvd_trans larger hd
    rw [Int.pow_succ] at d
    have notOdd := (Int.mul_dvd_mul_iff_left (Int.ne_of_gt (Int.pow_pos (by decide : 0 < (2:Int))))).1 d
    omega
  · intro h
    exact Int.dvd_trans (pow_dvd h) ⟨u,rfl⟩

theorem profile (p : List Int) : ∃ K : Nat, ∀ k ≥ K, ∀ a b : Nat,
    a%2 = 1 → b%2 = 1 → ∀ r : Nat,
    ((2:Int)^r ∣ eval p (8^k*a)) ↔ ((2:Int)^r ∣ eval p (8^k*b)) := by
  obtain ⟨K,hK⟩ := common_order p
  refine ⟨K,?_⟩
  intro k hk a b ha hb r
  rcases hK k hk with zero | ⟨v,hv⟩
  · rw [zero a ha,zero b hb]
  · obtain ⟨u,hu,aa⟩ := hv a ha
    obtain ⟨z,hz,bb⟩ := hv b hb
    rw [aa,bb,exact_order hu,exact_order hz]

theorem bank_profile (ps : List (List Int)) : ∃ K : Nat, ∀ k ≥ K,
    ∀ p ∈ ps, ∀ a b : Nat, a%2 = 1 → b%2 = 1 → ∀ r : Nat,
    ((2:Int)^r ∣ eval p (8^k*a)) ↔ ((2:Int)^r ∣ eval p (8^k*b)) := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    obtain ⟨K,hK⟩ := profile p
    obtain ⟨J,hJ⟩ := ih
    refine ⟨max K J,?_⟩
    intro k hk q member
    rcases List.mem_cons.mp member with rfl | tail
    · exact hK k (by omega)
    · exact hJ k (by omega) q tail

end Polynomial

/-- The three 1s bound two runs of exactly k zeros. -/
def marker (k i : Nat) : Nat :=
  if i = 0 ∨ i = k+1 ∨ i = 2*k+2 then 1 else 0

theorem marker_guard {k : Nat} (hk : 0 < k) : NoAdjacent (marker k) (2*k+3) := by
  intro i hi
  unfold marker
  split <;> split <;> omega

private theorem physical_marker (k : Nat) :
    ∃ w, Path w (marker k) (2*k+3) := by
  let e := marker k
  let n := 2*k+3
  obtain ⟨r, c, _⟩ := normal_form e n (fun i _ => by
    dsimp [e, marker]; split <;> decide)
  have h := c.toWindow.lift 1
  exact ⟨_, h.physical (by dsimp [n]; omega) (Nat.zero_le n) (by
    have := positive n 0
    simp only [Nat.mul_one]
    omega)⟩

/-- Real integer endpoints of the intervening block 0^k 1 have the
same exact power of two: 8^k divides each with odd quotient. -/
theorem shell_return (k : Nat) :
    ∃ w a b, Path w (marker k) (2*k+3) ∧
      w 1 = 8^k*a ∧ w (k+2) = 8^k*b ∧ a%2 = 1 ∧ b%2 = 1 := by
  obtain ⟨w, p⟩ := physical_marker k
  have first := oneWindow_of_path (i := 0) (k := k) p (by omega)
    (by simp [marker]) (by intro j hj; simp [marker]; omega)
    (by simp [marker, Nat.add_comm])
  have second := oneWindow_of_path (i := k+1) (k := k) p (by omega)
    (by simp [marker]) (by intro j hj; simp [marker]; omega)
    (by simp [marker]; omega)
  obtain ⟨a, ha, _, ra⟩ := (oneWindow_iff ..).1 first
  obtain ⟨b, hb, _, rb⟩ := (oneWindow_iff ..).1 second
  have f := p.link 0 (by omega)
  have g := p.link (k+1) (by omega)
  simp [marker] at f g
  rw [Nat.pow_succ', Nat.mul_assoc] at ha hb
  exact ⟨w, a, b, p, Nat.mul_left_cancel (by decide : 0 < 8) (f.trans ha),
    Nat.mul_left_cancel (by decide : 0 < 8) (g.trans hb), by omega, by omega⟩

/-- The proof only needs the score to drop once between the two post-1
boundaries. A score decreasing at every allowed step has this property. -/
theorem no_shell_rank (rank : Nat → Nat → Nat)
    (flat : ∃ K, ∀ k ≥ K, ∀ a b, a%2 = 1 → b%2 = 1 →
      rank 1 (8^k*a) = rank 1 (8^k*b)) :
    ¬ (∀ k ≥ 2, ∀ w, Path w (marker k) (2*k+3) →
        NoAdjacent (marker k) (2*k+3) → rank 1 (w (k+2)) < rank 1 (w 1)) := by
  rintro dec
  obtain ⟨K, collapse⟩ := flat
  let k := K+2
  obtain ⟨w, a, b, p, h₁, h₂, ha, hb⟩ := shell_return k
  have lt := dec k (by dsimp [k]; omega) w p (marker_guard (by dsimp [k]; omega))
  rw [h₁, h₂, collapse k (by dsimp [k]; omega) a b ha hb] at lt
  exact (Nat.lt_irrefl _) lt

/-- A finite list of integer-polynomial 2-adic valuations and any fixed
number of low octal digits cannot supply strict progress across every
block containing the three allowed phase transitions. Zero polynomial
values are distinguished by divisibility by every power of two. -/
theorem no_polynomial_rank (ps : List (List Int)) (digits : Nat)
    (rank : Nat → Nat → Nat)
    (depends : ∀ a b : Nat, a % 8^digits = b % 8^digits →
      (∀ p ∈ ps, ∀ j : Nat, ((2:Int)^j ∣ Polynomial.eval p a) ↔
        ((2:Int)^j ∣ Polynomial.eval p b)) → rank 1 a = rank 1 b) :
    ¬ (∀ k ≥ 2, ∀ w, Path w (marker k) (2*k+3) →
        NoAdjacent (marker k) (2*k+3) → rank 1 (w (k+2)) < rank 1 (w 1)) := by
  apply no_shell_rank
  obtain ⟨K, same⟩ := Polynomial.bank_profile ps
  refine ⟨max K digits, ?_⟩
  intro k hk a b ha hb
  apply depends
  · have div := Nat.pow_dvd_pow 8 (show digits ≤ k by omega)
    rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_mul_right _ a)),
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_mul_right _ b))]
  · intro p hp j
    simpa using same k (by omega) p hp a b ha hb j

end CollatzPairNo11Rank
