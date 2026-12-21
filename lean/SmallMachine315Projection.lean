import SmallMachine315Arithmetic
import SmallMachine315Rank
import SmallMachinePump

/-!
# Deleting one digit on periodic orbits of 315

The rank charges a nonzero multiple of four modulo 1024. It does
not charge residue zero. If a multiple of four occurs after the
last charge, every later value is divisible by four. Halving such
an orbit shows that its starting value must have been zero.
-/

namespace SmallMachine315
open SmallMachineSlow SmallMachinePump

def Periodic (x : Nat) : Prop := ∃ p, 0 < p ∧ run 315 x p = x

/-- Count the marked visits at times 0 through t-1. -/
def visits (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => visits x t +
      if run 315 x t % 1024 ≠ 0 ∧ run 315 x t % 4 = 0 then 1 else 0

theorem visits_le (x t : Nat) : visits x t ≤ 10 := by
  suffices visits x t + rank (run 315 x t) ≤ rank x by
    have := rank_le x
    omega
  induction t with
  | zero => simp [visits, run]
  | succ t ih =>
    rw [visits, run]
    have := rank_step (run 315 x t)
    omega

theorem run_positive {x : Nat} (hx : 0 < x) (t : Nat) : 0 < run 315 x t := by
  induction t with
  | zero => exact hx
  | succ t ih => exact positive _ ih

theorem run_zero (t : Nat) : run 315 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, arithmetic.1]

/-- If an orbit stays even, none of its values can be 2 modulo 4.
Dividing the entire orbit by two therefore gives another even orbit. -/
private theorem even_forever (x : Nat) (he : ∀ t, run 315 x t % 2 = 0) : x = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x = 0
    · exact hz
    have four (t : Nat) : run 315 x t % 4 = 0 := by
      have now := he t
      have after : tick 315 (run 315 x t) % 2 = 0 := he (t+1)
      by_cases h : run 315 x t % 4 = 2
      · have eq := (arithmetic.2 (run 315 x t / 4)).2.2.1
        rw [show 4*(run 315 x t / 4)+2 = run 315 x t by omega] at eq
        omega
      omega
    have half (t : Nat) : run 315 (x/2) t = run 315 x t / 2 := by
      induction t with
      | zero => rfl
      | succ t h =>
        rw [run, run, h]
        have := four t
        have eq := (arithmetic.2 (run 315 x t / 4)).1
        rw [show 4*(run 315 x t / 4) = run 315 x t by omega,
            show 2*(run 315 x t / 4) = run 315 x t / 2 by omega] at eq
        omega
    have small := ih (x/2) (by omega) (fun t => by rw [half]; have := four t; omega)
    have : x % 2 = 0 := he 0
    omega

/-- With no further charges, even an unmarked multiple of 1024
would force the whole remaining orbit to stay even. -/
private theorem off_four {x : Nat} (hx : 0 < x)
    (h : ∀ t, run 315 x t % 4 = 0 → run 315 x t % 1024 = 0) : x % 4 ≠ 0 := by
  intro bad
  have four (t : Nat) : run 315 x t % 4 = 0 := by
    induction t with
    | zero => exact bad
    | succ t ih =>
      have := h t ih
      let n := run 315 x t / 8
      have e : run 315 x t = 4*(2*n) := by omega
      rw [run, e, (arithmetic.2 (2*n)).1, show 2*(2*n) = 4*n by omega,
          (arithmetic.2 n).1]
      omega
  exact (Nat.ne_of_gt hx) (even_forever x fun t => by have := four t; omega)

/-- Every positive orbit eventually avoids the digit zero permanently. -/
theorem eventually_off_four {x : Nat} (hx : 0 < x) :
    ∃ a, ∀ t, a ≤ t → run 315 x t % 4 ≠ 0 := by
  have last : ∀ n i, visits x i + n = 10 → ∃ a, ∀ j, visits x j ≤ visits x a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      by_cases more : ∃ j, visits x i < visits x j
      · obtain ⟨j,hj⟩ := more
        have := visits_le x j
        exact ih (10 - visits x j) (by omega) j (by omega)
      exact ⟨i, fun j => Nat.le_of_not_lt (fun hj => more ⟨j,hj⟩)⟩
  obtain ⟨a,ha⟩ := last 10 0 rfl
  have steady (j : Nat) (h : a ≤ j) : visits x j = visits x a := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction s with
    | zero => rfl
    | succ s ih =>
      have le := ha (a+s+1)
      rw [Nat.add_succ, visits]
      rw [visits] at le
      omega
  refine ⟨a, fun t ht => off_four (run_positive hx t) ?_⟩
  intro s low
  rw [← run_add] at low ⊢
  have eq := steady (t+s+1) (by omega)
  rw [visits, steady (t+s) (by omega)] at eq
  by_cases z : run 315 x (t+s) % 1024 = 0
  · exact z
  rw [if_pos ⟨z,low⟩] at eq
  omega

theorem Periodic.advance {x : Nat} (h : Periodic x) (t : Nat) :
    Periodic (run 315 x t) := by
  obtain ⟨p,hp,ret⟩ := h
  exact ⟨p, hp, by rw [← run_add, Nat.add_comm t, run_add, ret]⟩

theorem Periodic.nonzero_digit {x : Nat} (h : Periodic x) (hx : 0 < x) : x % 4 ≠ 0 := by
  obtain ⟨p,hp,ret⟩ := h
  have repeat_at (n : Nat) : run 315 x (n*p) = x := by
    induction n with
    | zero => rw [Nat.zero_mul, run]
    | succ n ih => rw [Nat.succ_mul, run_add, ih, ret]
  obtain ⟨a,ha⟩ := eventually_off_four hx
  have clear := ha (a*p) (Nat.le_mul_of_pos_right a hp)
  rwa [repeat_at] at clear

theorem Periodic.project_run {x : Nat} (h : Periodic x) (t : Nat) :
    run 315 (x/4) t = run 315 x t / 4 := by
  by_cases hz : x = 0
  · subst x
    rw [Nat.zero_div, run_zero, Nat.zero_div]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, run]
    exact (split_digit _ ((h.advance t).nonzero_digit (run_positive (by omega) t))).1.symm

theorem Periodic.project {x : Nat} (h : Periodic x) : Periodic (x/4) := by
  obtain ⟨p,hp,ret⟩ := h
  exact ⟨p,hp,by rw [(Periodic.project_run ⟨p,hp,ret⟩ p), ret]⟩

end SmallMachine315
