import LatticeReplayRows

/-! Witness masks use arbitrary-precision naturals. In particular the
65th active position at period 103 cannot wrap to the first bit. -/
namespace Lattice2465.Replay

variable {n : Nat} {z : Fin n → Int} {j : Fin n} {c : Config}
variable {t : Nat} {rs : List Label}

private theorem witness (z : Fin n → Int) (t k : Nat) (hk : k < activeCount z t) :
    ∃ i, z i ≠ 0 ∧ (history z i t).testBit k = true := by
  induction t generalizing k with
  | zero => simp [activeCount] at hk
  | succ t ih =>
    rw [activeCount, activeAt] at hk
    cases e : allEven (orbit z t) with
    | true =>
      simp [e] at hk
      obtain ⟨i, nz, hit⟩ := ih k hk
      exact ⟨i, nz, by rw [history, if_pos e]; exact hit⟩
    | false =>
      simp only [e, Bool.not_false, ↓reduceIte] at hk
      cases k with
      | zero =>
        have odd : ∃ i, orbit z t i % 2 = 1 := by
          apply Classical.byContradiction
          intro no
          have yes : allEven (orbit z t) = true := decide_eq_true fun i => by
            have := not_exists.mp no i
            omega
          simp [e] at yes
        obtain ⟨i, hi⟩ := odd
        have nz : z i ≠ 0 := by
          intro eq
          have zero (s : Nat) : orbit z s i = 0 := by
            induction s with
            | zero => exact eq
            | succ s step => rw [orbit, C]; split <;> simp [step]
          simp [zero] at hi
        refine ⟨i, nz, ?_⟩
        rw [history, if_neg (by simp [e]), ← Nat.mod_two_eq_one_iff_testBit_zero]
        omega
      | succ k =>
        obtain ⟨i, nz, hit⟩ := ih k (by omega)
        refine ⟨i, nz, ?_⟩
        rw [history, if_neg (by simp [e]), Nat.testBit_succ,
          show (history z i t * 2 + (orbit z t i % 2).toNat) / 2 = history z i t by omega]
        exact hit

private theorem bitOfMem {r : Label} {k : Nat} (mem : r ∈ rs)
    (hit : r.bits.testBit k = true) : (bits rs).testBit k = true := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with e | rest
    · exact .inl (e ▸ hit)
    · exact .inr (ih rest)

theorem Tracks.covered (rep : Tracks z j t rs) : covers (activeCount z t) rs = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < activeCount z t
  · obtain ⟨i, nz, hit⟩ := witness z t k hk
    obtain ⟨r, mem, _, _, eq, _⟩ := rep i nz
    rw [bitOfMem mem (eq.symm ▸ hit), Bool.true_and]
  · simp [hk]

theorem Tracks.possible (rep : Tracks z j t rs) (h : Ready c z j) :
    rs.any (·.eligible) = true := by
  obtain ⟨r, mem, _, _, _, possible⟩ := rep j h.nz
  exact List.any_eq_true.mpr ⟨r, mem, possible rfl⟩

private theorem bounds (z : Fin n → Int) (t f : Nat) :
    activeCount z t ≤ activeCount z (t+f) ∧
    activeCount z (t+f) ≤ activeCount z t + f := by
  induction f with
  | zero => simp
  | succ f ih => rw [← Nat.add_assoc, activeCount]; split <;> omega

theorem Tracks.live (rep : Tracks z j t rs) (h : Ready c z j) {fuel : Nat}
    (total : t + fuel = c.p) : live c fuel t (activeCount z t) rs = true := by
  have cnt := bounds z t fuel
  rw [total, h.count] at cnt
  have first : t = 1 → 0 < activeCount z t := by
    rintro rfl
    simp [activeCount, activeAt, orbit, h.first]
  simp only [Replay.live, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨cnt.1, cnt.2, first⟩, rep.possible h⟩, rep.covered⟩

end Lattice2465.Replay
