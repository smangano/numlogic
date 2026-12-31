import D221Selected
import D221Returns
import SmallMachine40338Bound

/-!
External calibration only. The selected padded score coincides exactly with
the old barrier. The finite score counts only the ones before it. The proof
of the correspondence adapts the barrier induction of D218Correspondence.
Nothing here imports the old termination or classification theorem.
-/
namespace D221
open SmallMachineSlow SmallMachine40338 D220

private theorem phases (i : Phase) : i = 0 ∨ i = 1 :=
  (show ∀ j : Phase, j = 0 ∨ j = 1 by decide) i

private theorem sink (r : Reader) (zero : read r 2 0 = 0)
    (stay : ∀ b : Fin 2, r.edge 2 b.val = (2,0)) (u : Nat) : read r 2 u = 0 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases z : u = 0
    · exact z ▸ zero
    rw [read_step r _ _ (by omega), stay ⟨u%2, by omega⟩]
    exact Nat.zero_add _ |>.trans (ih (u/2) (by omega))

private theorem padded_step (i : Phase) (u : Nat) :
    read padded (1-i.val) u = if i.val = 1 ∧ u%2 = 0 then 0
      else 1 + read padded i.val (u/2) := by
  by_cases z : u = 0
  · subst u
    rcases phases i with rfl|rfl <;> decide +kernel
  rw [read_step _ _ _ (by omega)]
  have parity : u%2 = 0 ∨ u%2 = 1 := by omega
  rcases phases i with rfl|rfl <;> rcases parity with e|e <;> rw [e]
  · rfl
  · rfl
  · exact (Nat.zero_add _).trans (sink padded (by decide +kernel) (by decide) _)
  · rfl

private theorem finite_le (q u : Nat) (hq : q ≤ 1) :
    read finite q u ≤ read padded q u := by
  induction u using Nat.strongRecOn generalizing q with
  | ind u ih =>
    by_cases z : u = 0
    · subst u
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl|rfl <;> decide +kernel
    have pos : 0 < u := by omega
    rw [read_step _ _ _ pos, read_step padded _ _ pos]
    have states : q = 0 ∨ q = 1 := by omega
    have parity : u%2 = 0 ∨ u%2 = 1 := by omega
    have tail0 := ih (u/2) (by omega) 0 (by decide)
    have tail1 := ih (u/2) (by omega) 1 (by decide)
    rcases states with rfl|rfl <;> rcases parity with e|e <;>
      rw [e] <;> first
      | exact Nat.add_le_add (Nat.le_refl 0) (Nat.le_of_eq
          ((sink finite (by decide +kernel) (by decide) _).trans
          (sink padded (by decide +kernel) (by decide) _).symm))
      | exact Nat.add_le_add_left tail1 1
      | exact Nat.add_le_add (show 0 ≤ 1 by decide) tail0
      | exact Nat.add_le_add_left tail0 1

private theorem height_at (i : Phase) (u b : Nat) (h : Barrier (i,u) b) :
    read padded (1-i.val) u = b := by
  induction b generalizing i u with
  | zero =>
    have a := h.1
    change (i.val+0)%2 = 1 at a
    have z := congrArg Fin.val h.2.1
    change (u / 2^0)%2 = 0 at z
    rw [padded_step, if_pos (by omega)]
  | succ b ih =>
    have skip : ¬ (i.val = 1 ∧ u%2 = 0) := by
      rintro ⟨one,zero⟩
      have first : Frozen (i,u) 0 := by change (i.val+0)%2 = 1; omega
      have e := congrArg Fin.val (h.2.2 0 (by omega) first)
      change (u / 2^0)%2 = 1 at e
      omega
    let j : Phase := ⟨1-i.val, by omega⟩
    have parity (k : Nat) : Frozen (j,u/2) k ↔ Frozen (i,u) (k+1) := by
      change (1-i.val+k)%2 = 1 ↔ (i.val+(k+1))%2 = 1
      omega
    have digit' (k : Nat) : wire (j,u/2) k = wire (i,u) (k+1) := by
      change low (u/2/2^k) = low (u/2^(k+1))
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have tail : Barrier (j,u/2) b := by
      refine ⟨(parity b).mpr h.1, (digit' b).trans h.2.1, ?_⟩
      intro k lt fr
      exact (digit' k).trans (h.2.2 (k+1) (by omega) ((parity k).mp fr))
    have eq := ih j (u/2) tail
    rw [show 1-j.val = i.val by change 1-(1-i.val) = i.val; omega] at eq
    rw [padded_step, if_neg skip, eq, Nat.add_comm]

theorem identify (p : Pair) :
    score padded (pack p) = height p ∧ score finite (pack p) ≤ height p := by
  have h := height_at p.1 p.2 (height p) (height_spec p)
  have e : padded.start (pack p%4) = 1-p.1.val ∧
      finite.start (pack p%4) = 1-p.1.val ∧ pack p / 4 = p.2 := by
    obtain ⟨i,u⟩ := p
    rcases phases i with rfl|rfl
    · simp [pack, P, padded, finite, show (2+4*u)%4 = 2 by omega] <;> omega
    · simp [pack, P, padded, finite, show (1+4*u)%4 = 1 by omega] <;> omega
  rw [score, score, e.1, e.2.1, e.2.2]
  exact ⟨h, Nat.le_trans (finite_le (1-p.1.val) p.2 (by omega)) (Nat.le_of_eq h)⟩

private theorem transfer (r : Reader) (cert : ∀ p, score r (pack p) ≤ height p) :
    Bounded (score r) := by
  intro x hx
  have pair : ∃ p, x = pack p := by
    rcases hx with h|h
    · exact ⟨(1,x/4),by change x = 1+4*(x/4); omega⟩
    · exact ⟨(0,x/4),by change x = 2+4*(x/4); omega⟩
  obtain ⟨p,rfl⟩ := pair
  obtain ⟨m,cap⟩ := height_bounded p
  refine ⟨m, fun t => ?_⟩
  rw [D216.code, run_pack]
  exact Nat.le_trans (cert _) (cap t)

theorem padded_bound : Bounded (score padded) :=
  transfer padded fun p => Nat.le_of_eq (identify p).1

theorem finite_bound : Bounded (score finite) :=
  transfer finite fun p => (identify p).2

theorem W_depth (x : Nat) (hx : onBlock x) : ∃ K : Nat,
    ∀ t k y : Nat, onBlock y → run 40338 x t = Depth.iter insertB k y → k ≤ K :=
  padded_depth padded_bound x hx

theorem W_depth_finite (x : Nat) (hx : onBlock x) : ∃ K : Nat,
    ∀ t k y : Nat, onBlock y → run 40338 x t = Depth.iter insertB k y → k ≤ K :=
  finite_depth finite_bound x hx

theorem all_four (x : Nat) : ∃ t, run 40338 x (t+4) = run 40338 x t :=
  four_of_depth W_depth x

theorem completed : D216.Target := by
  refine ⟨D216.valid, fun x => ?_⟩
  obtain ⟨t,h⟩ := all_four x
  exact ⟨t, t+4, by omega, h.symm⟩

end D221
