import SyncWitness
import TailReject
import SmallMachineRankLower

/-!
# No fixed finite cover of all forward pairs by rational strict rankings

The number of states is the only budget. The very same forward pair
defeats all rankings with readers within budget. The depths can be
chosen with bounded gaps even at a fixed sampling stride, and the seed
can be chosen arbitrarily large after the depth has been fixed.
-/

namespace SmallMachineRank.Heads
open SmallMachineU.EnvelopeLower SmallMachineRank.Tail CollatzDescent

/-- Strongest uniform form. Even if the ranking can be selected after
seeing the pair, its reader must sometimes exceed any given budget.
For each fixed stride the depths with misses have bounded gaps. -/
theorem misses_budget (Q k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ t : ℕ, N < t ∧ t ≤ N+W ∧ k ∣ t ∧ ∀ B : ℕ, ∃ x : ℕ,
      x * 2^(t/5) < iterate x t ∧ (∀ i ≤ t, B < iterate x i) ∧
      ∀ q ≤ Q, ∀ (D : Reader q) (R : Rel), Presents D R →
        WellFounded (Edge R) → Trans R → ¬R x (iterate x t) := by
  let a := Q^2 + Q^3 + 1
  let d := Q.factorial
  have ha : 0 < a := Nat.succ_pos _
  have hd : 0 < d := Nat.factorial_pos _
  obtain ⟨W,freq⟩ := SyncCover.frequent_witness a _ ha (Nat.mul_pos hd hk)
  refine ⟨W,?_⟩
  intro N
  obtain ⟨t,e,lt,cap,he,de,dt,_,high,witnesses⟩ := freq N
  refine ⟨t,lt,cap,dvd_trans (dvd_mul_left _ _) dt,?_⟩
  intro B
  obtain ⟨x,p,above,bx,by'⟩ := witnesses B
  have hx : 0 < x := Nat.zero_le B |>.trans_lt (above 0 (Nat.zero_le _))
  have hy : 0 < iterate x t := Nat.zero_le B |>.trans_lt (above _ le_rfl)
  refine ⟨x,?_,above,?_⟩
  · apply Nat.lt_of_not_ge
    intro short
    have h := width_mono (show iterate x t ≤ x * 2^(t/5) + 0 from short)
    rw [width_plus hx (Nat.two_pow_pos _), ← bits_length, ← bits_length x, bx, by'] at h
    simp only [List.length_append,List.length_replicate] at h
    omega
  intro q hq D R ok wf tr
  have long : q^2 + q^3 ≤ a := Nat.le_succ_of_le
    (Nat.add_le_add (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_left hq 3))
  apply Tail.rejects D ok wf tr long he _ hx hy bx by'
  intro m hm mq
  exact dvd_trans (Nat.dvd_factorial hm (mq.trans hq)) (dvd_trans (dvd_mul_right _ _) de)

private theorem budget (rs : List Rel) (rat : ∀ R ∈ rs, Rational R) :
    ∃ Q : ℕ, ∀ R ∈ rs, ∃ q ≤ Q, ∃ D : Reader q, Presents D R := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons R rs ih =>
    obtain ⟨Q,h⟩ := ih (fun S mem => rat S (List.mem_cons_of_mem _ mem))
    obtain ⟨q,D,ok⟩ := rat R (List.mem_cons_self ..)
    refine ⟨Q+q,?_⟩
    intro S mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨q,by omega,D,ok⟩
    obtain ⟨r,le,reader⟩ := h S tail
    exact ⟨r,by omega,reader⟩

/-- No finite union of transitive well-founded rational comparisons
contains every forward pair, even if we stop below a chosen cutoff. -/
theorem finite_misses (rs : List Rel)
    (h : ∀ R ∈ rs, Rational R ∧ WellFounded (Edge R) ∧ Trans R)
    (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ t : ℕ, N < t ∧ t ≤ N+W ∧ k ∣ t ∧ ∀ B : ℕ, ∃ x : ℕ,
      x * 2^(t/5) < iterate x t ∧ (∀ i ≤ t, B < iterate x i) ∧
      ∀ R ∈ rs, ¬R x (iterate x t) := by
  obtain ⟨Q,lookup⟩ := budget rs (fun R mem => (h R mem).1)
  obtain ⟨W,freq⟩ := misses_budget Q k hk
  refine ⟨W,?_⟩
  intro N
  obtain ⟨t,lt,cap,div,supply⟩ := freq N
  refine ⟨t,lt,cap,div,?_⟩
  intro B
  obtain ⟨x,gain,above,miss⟩ := supply B
  refine ⟨x,gain,above,?_⟩
  intro R mem
  obtain ⟨q,le,D,ok⟩ := lookup R mem
  exact miss q le D R ok (h R mem).2.1 (h R mem).2.2

/-- Two rankings already exhibit the common miss. Both fail on the
same pair, which can be chosen at arbitrarily late depths. -/
theorem two_misses {R S : Rel}
    (r : Rational R ∧ WellFounded (Edge R) ∧ Trans R)
    (s : Rational S ∧ WellFounded (Edge S) ∧ Trans S) :
    ∃ W : ℕ, ∀ N : ℕ, ∃ t : ℕ, N < t ∧ t ≤ N+W ∧ ∀ B : ℕ, ∃ x : ℕ,
      x * 2^(t/5) < iterate x t ∧ (∀ i ≤ t, B < iterate x i) ∧
      ¬R x (iterate x t) ∧ ¬S x (iterate x t) := by
  have h : ∀ U ∈ [R,S], Rational U ∧ WellFounded (Edge U) ∧ Trans U := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro U (rfl | rfl)
    · exact r
    · exact s
  obtain ⟨W,freq⟩ := finite_misses [R,S] h 1 (by decide)
  refine ⟨W,?_⟩
  intro N
  obtain ⟨t,lt,cap,_,supply⟩ := freq N
  refine ⟨t,lt,cap,?_⟩
  intro B
  obtain ⟨x,gain,above,miss⟩ := supply B
  exact ⟨x,gain,above,miss R (by simp),miss S (by simp)⟩

end SmallMachineRank.Heads
