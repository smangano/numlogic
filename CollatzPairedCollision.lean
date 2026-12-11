import CollatzShortConjugacy

/-!
# A simultaneous merger inside the paired language

Two T inputs four apart coalesce after 35 clocks. Their paired G
inputs twelve apart also coalesce, and the endpoints are paired again.
Every nonempty prefix of all four paths has multiplier strictly above
one, so none of these mergers requires a prior decrease below the seed.
The certificates specify all 23 odd-to-odd gaps on each path.

Only the four base representatives use finite computation. An affine
lifting argument proves every claim throughout four infinite progressions.
-/

namespace CollatzPairedCollision

open CollatzDescent CollatzDyadicGuard CollatzTwoUnit CollatzShortConjugacy

def tape (f : Nat → Nat) (x : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => x%2 :: tape f (f x) t

def bits : List Nat → List Nat
  | [] => []
  | a :: w => 1 :: (List.replicate (a-1) 0 ++ bits w)

variable {f : Nat → Nat}

private theorem shift (hf : f = step ∨ f = neighbor) (x p : Nat) :
    f (x+4*p) = f x + 2*(3^(x%2)*p) := by
  have basic : step (x+4*p) = step x + 2*(3^(x%2)*p) := by
    rw [show 4*p = 2*(2*p) by omega, step_add_two_mul]
    rcases show x%2 = 0 ∨ x%2 = 1 by omega with h|h <;> simp [stepScale, h] <;> omega
  rcases hf with rfl|rfl
  · exact basic
  · rw [neighbor, neighbor, Nat.add_mul_mod_self_left, basic]
    split <;> omega

/-- The extra bit fixes the last branch of the neighbor rule. -/
theorem affine (hf : f = step ∨ f = neighbor) (x p t : Nat) :
    tape f (x+2^(t+1)*p) t = tape f x t ∧
    run f (x+2^(t+1)*p) t = run f x t + 2*(3^(tape f x t).sum*p) := by
  induction t generalizing x p with
  | zero => simp [tape, run]
  | succ t ih =>
    have disp : 2^(t+2)*p = 4*(2^t*p) := by
      rw [Nat.pow_add, Nat.mul_comm (2^t), Nat.mul_assoc]
    have advance : f (x+2^(t+2)*p) = f x + 2^(t+1)*(3^(x%2)*p) := by
      rw [disp, shift hf, Nat.pow_succ']
      ac_rfl
    have parity : (x+2^(t+2)*p)%2 = x%2 := by rw [disp]; omega
    obtain ⟨word, last⟩ := ih (f x) (3^(x%2)*p)
    constructor
    · rw [tape, tape, parity, advance, word]
    · rw [run, run, advance, last, tape, List.sum_cons, Nat.pow_add]
      ac_rfl

private theorem tape_take (f : Nat → Nat) (x t i : Nat) (hi : i ≤ t) :
    (tape f x t).take i = tape f x i := by
  induction i generalizing x t with
  | zero => simp [tape]
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t => simp [tape, ih (f x) t (by omega)]

theorem multiplier (hf : f = step ∨ f = neighbor) (x t : Nat) :
    3^(tape f x t).sum * x ≤ 2^t * run f x t := by
  induction t generalizing x with
  | zero => simp [tape, run]
  | succ t ih =>
    have one : 3^(x%2)*x ≤ 2*f x := by
      rcases hf with rfl|rfl <;>
        rcases show x%2 = 0 ∨ x%2 = 1 by omega with e|e <;>
        simp [neighbor, step, e] <;> first | omega | split <;> omega
    rw [tape, List.sum_cons, Nat.pow_add, Nat.pow_succ', run]
    calc
      _ = 3^(tape f (f x) t).sum * (3^(x%2)*x) := by ac_rfl
      _ ≤ 3^(tape f (f x) t).sum * (2*f x) := Nat.mul_le_mul_left _ one
      _ = 2*(3^(tape f (f x) t).sum * f x) := by ac_rfl
      _ ≤ 2*(2^t * run f (f x) t) := Nat.mul_le_mul_left _ (ih (f x))
      _ = _ := by rw [Nat.mul_assoc]

private def check (p : List Nat) : Nat → Bool
  | 0 => true
  | i+1 => check p i && decide (2^(i+1) < 3^(p.take (i+1)).sum)

private theorem check_ok (p : List Nat) (t : Nat) (ok : check p t = true) :
    ∀ i, 0 < i → i ≤ t → 2^i < 3^(p.take i).sum := by
  induction t with
  | zero => intros; omega
  | succ t ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro i pos le
    by_cases eq : i = t+1
    · rw [eq]; exact ok.2
    · exact ih ok.1 i pos (by omega)

def Witness (f : Nat → Nat) (x z : Nat) (w : List Nat) : Prop :=
  tape f x 35 = bits w ∧ run f x 35 = z ∧ z%2 = 1 ∧
  ∀ i, 0 < i → i ≤ 35 → 2^i < 3^(tape f x i).sum ∧ x < run f x i

private def Certificate (f : Nat → Nat) (x z : Nat) (w : List Nat) : Prop :=
  0 < x ∧ tape f x 35 = bits w ∧ run f x 35 = z ∧ z%2 = 1 ∧
  (bits w).sum = 23 ∧ check (bits w) 35 = true

private theorem lift_cert (hf : f = step ∨ f = neighbor) (x z : Nat)
    (w : List Nat) (cert : Certificate f x z w) (h : Nat) :
    Witness f (x+2^36*h) (z + 2*(3^23*h)) w := by
  obtain ⟨pos, tape0, last0, odd, count, ok⟩ := cert
  obtain ⟨word, last⟩ := affine hf x h 35
  rw [tape0] at word
  rw [tape0, count, last0] at last
  refine ⟨word, last, by omega, fun i hi le => ?_⟩
  have surplus := check_ok (bits w) 35 ok i hi le
  rw [← word, tape_take _ _ _ _ le] at surplus
  refine ⟨surplus, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right surplus (by omega))
    (multiplier hf _ i)

def start (h : Nat) := 49617665019 + 2^36*h
def finish (h : Nat) := 135948785795 + 2*(3^23*h)

def left : List Nat := [1,2,1,2,1,2,2,1,1,2,2,2,1,2,1,2,1,2,1,2,2,1,1]
def common : List Nat := [1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,1,2,2,1]
def rightT := common ++ [4,3,3,1]
def rightG := common ++ [3,3,3,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem representatives :
    Certificate step 49617665019 135948785795 left ∧
    Certificate step 49617665023 135948785795 rightT ∧
    Certificate neighbor 148852995055 407846357383 left ∧
    Certificate neighbor 148852995067 407846357383 rightG := by
  unfold Certificate
  decide +kernel

/-- Four simultaneous no-drop certificates. The two right-hand paths
use the long-return family with k=2, while the left paths stay short. -/
theorem simultaneous (h : Nat) :
    Witness step (start h) (finish h) left ∧
    Witness step (start h+4) (finish h) rightT ∧
    Witness neighbor (phi (start h)) (phi (finish h)) left ∧
    Witness neighbor (phi (start h+4)) (phi (finish h)) rightG := by
  obtain ⟨a,b,c,d⟩ := representatives
  have base : phi (start h) = 148852995055 + 2^36*(3*h) := by unfold phi start; omega
  have next : phi (start h+4) = 148852995067 + 2^36*(3*h) := by unfold phi start; omega
  have endpt : phi (finish h) = 407846357383 + 2*(3^23*(3*h)) := by unfold phi finish; omega
  rw [base, next, endpt, show start h+4 = 49617665023 + 2^36*h by unfold start; omega]
  exact ⟨lift_cert (.inl rfl) _ _ _ a h, lift_cert (.inl rfl) _ _ _ b h,
    lift_cert (.inr rfl) _ _ _ c (3*h), lift_cert (.inr rfl) _ _ _ d (3*h)⟩

private theorem run_add (f : Nat → Nat) (x j k : Nat) :
    run f x (j+k) = run f (run f x j) k := by
  induction j generalizing x with
  | zero => simp [run]
  | succ j ih => rw [Nat.succ_add, run, ih]; rfl

/-- After a merger the lower threshold remains easier forever. No
restriction on the continuation after the collision is needed. -/
theorem dominate {x y z : Nat} {u v : List Nat} (low : Witness f x z u)
    (high : Witness f y z v) (lt : x < y) (t : Nat) :
    NoDrop f y t → NoDrop f x t := by
  intro survives i le
  by_cases zero : i = 0
  · rw [zero, run]
    exact Nat.le_refl _
  by_cases early : i ≤ 35
  · exact Nat.le_of_lt (low.2.2.2 i (by omega) early).2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ i by omega)
  have tail := survives (35+j) le
  rw [run_add, high.2.1] at tail
  rw [run_add, low.2.1]
  exact Nat.le_trans (Nat.le_of_lt lt) tail

/-- Neither larger seed can be the least no-drop start at any
horizon, even when later steps leave the paired language. -/
theorem excluded (h t : Nat) :
    (NoDrop step (start h+4) t →
      ∃ u, 1 < u ∧ u < start h+4 ∧ NoDrop step u t) ∧
    (NoDrop neighbor (phi (start h+4)) t →
      ∃ u, 1 < u ∧ u < phi (start h+4) ∧ NoDrop neighbor u t) := by
  obtain ⟨a,b,c,d⟩ := simultaneous h
  have big : 1 < start h := by unfold start; omega
  have lt : phi (start h) < phi (start h+4) := by unfold phi; omega
  exact ⟨fun nd => ⟨start h, big, by omega, dominate a b (by omega) t nd⟩,
    fun nd => ⟨phi (start h), by unfold phi; omega, lt, dominate c d lt t nd⟩⟩

/-- A paired G seed is automatically dominated by its direct
predecessor. Move back one clock on both sides to get a stronger
exclusion. The larger predecessor can be 0 or 2 modulo 3 and thus
need not have a smaller direct predecessor of its own. -/
theorem precursor_excluded (h t : Nat) :
    let x := start h
    NoDrop neighbor (2*(x+4)-3) t → NoDrop neighbor (2*x-3) t := by
  have odd : start h%2 = 1 := by unfold start; omega
  have big : 1 < start h := by unfold start; omega
  obtain ⟨_, low, _, first⟩ := paired_predecessor (start h) odd big
  obtain ⟨_, _, _, second⟩ := paired_predecessor (start h+4) (by omega) (by omega)
  obtain ⟨_,_,p,q⟩ := simultaneous h
  intro x survives
  rintro (_|i) le
  · exact Nat.le_refl _
  have tail := survives (i+1) le
  unfold x at tail ⊢
  rw [run, first]
  rw [run, second] at tail
  by_cases early : i ≤ 35
  · by_cases zero : i = 0
    · rw [zero, run]
      exact Nat.le_of_lt low
    · exact Nat.le_of_lt (Nat.lt_trans low (p.2.2.2 i (by omega) early).2)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ i by omega)
  rw [run_add, p.2.1]
  rw [run_add, q.2.1] at tail
  omega

end CollatzPairedCollision
