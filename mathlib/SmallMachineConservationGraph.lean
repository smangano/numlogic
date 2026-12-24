import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Conservation on the recurrent part of a weighted binary graph

This is the graph argument of Claude's S2 (MESSAGE_BOARD.md, 24 December
2026, 13:57 UTC). Every path from the root has cost bounded below.
If the mean path cost is also bounded above independently of length,
every cycle in a reachable closed strongly connected component costs zero.

We use finite binary averages and two potentials in place of stationary
probabilities. The lower potential is the cheapest possible continuation
(infimum over finite paths). The upper potential takes the supremum over
horizons of the mean cost with the lower potential as terminal charge.
The difference attains its minimum on a finite closed component. The
minimum propagates to both successors and forces both edges to be tight.
-/

namespace SmallMachineConservation

structure Graph (V : Type) where
  step : V → Fin 2 → V
  cost : V → Fin 2 → ℝ

namespace Graph

variable {V : Type} (G : Graph V)

def walk (G : Graph V) (p : V) : List (Fin 2) → V
  | [] => p
  | b :: u => G.walk (G.step p b) u

noncomputable def total (G : Graph V) (p : V) : List (Fin 2) → ℝ
  | [] => 0
  | b :: u => G.cost p b + G.total (G.step p b) u

/-- Mean total cost of a uniformly chosen word of exactly n bits. -/
noncomputable def mean (G : Graph V) (p : V) : ℕ → ℝ
  | 0 => 0
  | n+1 => ((G.cost p 0 + G.mean (G.step p 0) n) +
            (G.cost p 1 + G.mean (G.step p 1) n)) / 2

theorem walk_append (p : V) (u v : List (Fin 2)) :
    G.walk p (u ++ v) = G.walk (G.walk p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih (G.step p b)

private theorem follow {P : V → Prop} {p : V} (hp : P p)
    (step : ∀ q, P q → ∀ b, P (G.step q b)) (u : List (Fin 2)) :
    P (G.walk p u) := by
  induction u generalizing p with
  | nil => exact hp
  | cons b u ih => exact ih (step p hp b)

private def safe (p : V) := BddBelow (Set.range (G.total p))

private theorem safe_step (p : V) (hp : G.safe p) (b : Fin 2) :
    G.safe (G.step p b) := by
  obtain ⟨m, hm⟩ := hp
  refine ⟨m - G.cost p b, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h : m ≤ G.total p (b :: u) := hm ⟨_, rfl⟩
  rw [total] at h
  linarith

/-- One potential for the entire graph. The infimum is well defined on
every reachable state under the common lower bound on root path costs. -/
noncomputable def potential (p : V) : ℝ := ⨅ u, G.total p u

private theorem lower_step {p : V} (hp : G.safe p) (b : Fin 2) :
    G.potential p ≤ G.cost p b + G.potential (G.step p b) := by
  suffices G.potential p - G.cost p b ≤ G.potential (G.step p b) by linarith
  apply le_ciInf
  intro u
  have h : G.potential p ≤ G.total p (b :: u) := ciInf_le hp (b :: u)
  rw [total] at h
  linarith

private theorem lower_walk {p : V} (hp : G.safe p) (u : List (Fin 2)) :
    G.potential p ≤ G.total p u + G.potential (G.walk p u) := by
  induction u generalizing p with
  | nil => simp [total, walk]
  | cons b u ih =>
    rw [total, walk]
    linarith [G.lower_step hp b, ih (G.safe_step p hp b)]

private theorem safe_root (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w) :
    G.safe r := by
  refine ⟨-K, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hb u

/-- After charging the change in potential, all reachable edges have
nonnegative cost. The potential itself is independent of r and K. -/
theorem potential_le (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w)
    (p : V) (hr : ∃ u, G.walk r u = p) (b : Fin 2) :
    G.potential p ≤ G.cost p b + G.potential (G.step p b) := by
  obtain ⟨u, rfl⟩ := hr
  exact G.lower_step (G.follow (G.safe_root r K hb) G.safe_step u) b

/-- Negative cycles are impossible anywhere reachable, even before
one enters a closed component. This part needs no mean bound. -/
theorem nonneg_cycle (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w)
    (p : V) (hr : ∃ u, G.walk r u = p) (w : List (Fin 2)) (hw : G.walk p w = p) :
    0 ≤ G.total p w := by
  obtain ⟨u, rfl⟩ := hr
  have hp := G.follow (G.safe_root r K hb) G.safe_step u
  have h := G.lower_walk hp w
  rw [hw] at h
  linarith

private noncomputable def terminal (G : Graph V) (p : V) : ℕ → ℝ
  | 0 => G.potential p
  | n+1 => ((G.cost p 0 + G.terminal (G.step p 0) n) +
            (G.cost p 1 + G.terminal (G.step p 1) n)) / 2

private theorem terminal_le {p : V} (hp : G.safe p) (n : ℕ) :
    G.terminal p n ≤ G.mean p n := by
  induction n generalizing p with
  | zero =>
    have h : G.potential p ≤ G.total p [] := ciInf_le hp []
    simpa only [terminal, mean, total] using h
  | succ n ih =>
    rw [terminal, mean]
    linarith [ih (G.safe_step p hp 0), ih (G.safe_step p hp 1)]

private theorem terminal_mono {p : V} (hp : G.safe p) : Monotone (G.terminal p) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing p with
  | zero =>
    simp only [terminal]
    linarith [G.lower_step hp 0, G.lower_step hp 1]
  | succ n ih =>
    conv_lhs => rw [terminal]
    conv_rhs => rw [terminal]
    linarith [ih (G.safe_step p hp 0), ih (G.safe_step p hp 1)]

private def good (p : V) := G.safe p ∧ BddAbove (Set.range (G.terminal p))

private theorem good_step (p : V) (hp : G.good p) (b : Fin 2) :
    G.good (G.step p b) := by
  refine ⟨G.safe_step p hp.1 b, ?_⟩
  obtain ⟨m, hm⟩ := hp.2
  refine ⟨2*m - G.cost p 0 - G.cost p 1 - G.terminal (G.step p (1-b)) 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h : G.terminal p (n+1) ≤ m := hm ⟨_, rfl⟩
  rw [terminal] at h
  have h' := G.terminal_mono (G.safe_step p hp.1 (1-b)) (Nat.zero_le n)
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · rw [show (1:Fin 2)-0 = 1 by decide] at h' ⊢
    linarith
  · rw [show (1:Fin 2)-1 = 0 by decide] at h' ⊢
    linarith

private noncomputable def upper (p : V) : ℝ := ⨆ n, G.terminal p n

private theorem upper_step {p : V} (hp : G.good p) :
    G.cost p 0 + G.upper (G.step p 0) + G.cost p 1 + G.upper (G.step p 1) ≤
      2 * G.upper p := by
  have both (n m : ℕ) : G.cost p 0 + G.terminal (G.step p 0) n +
      G.cost p 1 + G.terminal (G.step p 1) m ≤ 2 * G.upper p := by
    have h : G.terminal p (max n m + 1) ≤ G.upper p := le_ciSup hp.2 _
    rw [terminal] at h
    linarith [G.terminal_mono (G.safe_step p hp.1 0) (Nat.le_max_left n m),
      G.terminal_mono (G.safe_step p hp.1 1) (Nat.le_max_right n m)]
  suffices G.upper (G.step p 0) ≤
      2 * G.upper p - G.cost p 0 - G.cost p 1 - G.upper (G.step p 1) by linarith
  apply ciSup_le
  intro n
  suffices G.upper (G.step p 1) ≤
      2 * G.upper p - G.cost p 0 - G.cost p 1 - G.terminal (G.step p 0) n by linarith
  apply ciSup_le
  intro m
  linarith [both n m]

private noncomputable def gap (p : V) : ℝ := G.upper p - G.potential p

private theorem tight {p : V} (hp : G.good p)
    (hm : ∀ b, G.gap p ≤ G.gap (G.step p b)) (b : Fin 2) :
    G.gap (G.step p b) = G.gap p ∧ G.cost p b + G.potential (G.step p b) = G.potential p := by
  have z := hm 0
  have o := hm 1
  have u := G.upper_step hp
  have l := G.lower_step hp.1 0
  have r := G.lower_step hp.1 1
  unfold gap at z o ⊢
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;> constructor <;> linarith

/-- A return path for every word from p means precisely that the component
of p is closed. Here the potential difference accounts for the entire
cost of every finite continuation. -/
theorem potential_path [Finite V] (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w)
    (hm : ∀ n, G.mean r n ≤ K) (p : V) (hr : ∃ u, G.walk r u = p)
    (hc : ∀ u, ∃ v, G.walk (G.walk p u) v = p)
    (w : List (Fin 2)) : G.potential p = G.total p w + G.potential (G.walk p w) := by
  classical
  have gr : G.good r := by
    have h := G.safe_root r K hb
    refine ⟨h, K, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (G.terminal_le h n).trans (hm n)
  obtain ⟨s, hs⟩ := hr
  have gp := G.follow gr G.good_step s
  rw [hs] at gp
  letI := Fintype.ofFinite V
  let S := Finset.univ.filter fun q => ∃ u, G.walk p u = q
  have mem (q : V) : q ∈ S ↔ ∃ u, G.walk p u = q := by simp [S]
  have pp : p ∈ S := (mem p).mpr ⟨[], rfl⟩
  have closed (q : V) (hq : q ∈ S) (b : Fin 2) : G.step q b ∈ S := by
    obtain ⟨u, rfl⟩ := (mem q).mp hq
    refine (mem _).mpr ⟨u ++ [b], ?_⟩
    rw [walk_append]
    rfl
  obtain ⟨x, hx, minimal⟩ := S.exists_min_image G.gap ⟨p, pp⟩
  let P (q : V) := q ∈ S ∧ G.gap q = G.gap x
  have edges (q : V) (hq : P q) (b : Fin 2) :
      P (G.step q b) ∧ G.cost q b + G.potential (G.step q b) = G.potential q := by
    obtain ⟨v, hv⟩ := (mem q).mp hq.1
    have h := G.follow gp G.good_step v
    rw [hv] at h
    have hmin (a : Fin 2) : G.gap q ≤ G.gap (G.step q a) :=
      hq.2 ▸ minimal _ (closed q hq.1 a)
    obtain ⟨eq, cost⟩ := G.tight h hmin b
    exact ⟨⟨closed q hq.1 b, eq.trans hq.2⟩, cost⟩
  obtain ⟨u, hu⟩ := (mem x).mp hx
  obtain ⟨v, hv⟩ := hc u
  rw [hu] at hv
  have hp : P p := hv ▸ G.follow (P := P) ⟨hx, rfl⟩ (fun q h b => (edges q h b).1) v
  have telescopes (q : V) (hq : P q) (u : List (Fin 2)) :
      G.total q u + G.potential (G.walk q u) = G.potential q := by
    induction u generalizing q with
    | nil => simp [total, walk]
    | cons b u ih =>
      obtain ⟨next, eq⟩ := edges q hq b
      rw [total, walk, add_assoc, ih _ next, eq]
  exact (telescopes p hp w).symm

/-- The inequality in potential_le is tight on every reachable edge
inside a closed component. -/
theorem potential_eq [Finite V] (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w)
    (hm : ∀ n, G.mean r n ≤ K) (p : V) (hr : ∃ u, G.walk r u = p)
    (hc : ∀ u, ∃ v, G.walk (G.walk p u) v = p) (b : Fin 2) :
    G.potential p = G.cost p b + G.potential (G.step p b) := by
  simpa only [total, walk, add_zero] using G.potential_path r K hb hm p hr hc [b]

/-- Every cycle in a reachable closed component has zero total cost. -/
theorem conserve [Finite V] (r : V) (K : ℝ) (hb : ∀ w, -K ≤ G.total r w)
    (hm : ∀ n, G.mean r n ≤ K) (p : V) (hr : ∃ u, G.walk r u = p)
    (hc : ∀ u, ∃ v, G.walk (G.walk p u) v = p)
    (w : List (Fin 2)) (hw : G.walk p w = p) : G.total p w = 0 := by
  have t := G.potential_path r K hb hm p hr hc w
  rw [hw] at t
  linarith

end Graph
end SmallMachineConservation
