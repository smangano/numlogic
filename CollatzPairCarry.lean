import CollatzPairWindows

/-!
# A signed carry computable from either end of a Boolean word

The order-n forward difference is Δ^n f(i). The same carry is obtained
by growing a word on the right (ceil division by 8) or on the left
(ceil division by 9). The two rounding remainders are the next binary
and ternary groups. All definitions use integers, including negative
differences. The final theorem removes the trajectory from the criterion.
-/

namespace CollatzPairCarry

open CollatzBalancedPairs CollatzPairWindows

def diff (f : Nat → Nat) (i : Nat) : Nat → Int
  | 0 => f i
  | k+1 => diff f (i+1) k - diff f i k

/-- Read labels from left to right. The empty word has carry zero. -/
def carry (e : Nat → Nat) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => (carry e i k + diff e i k + 7) / 8

/-- Read the same labels from right to left. -/
def back (e : Nat → Nat) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => (back e (i+1) k + diff e i k + 8) / 9

variable {w e : Nat → Nat} {n : Nat}

theorem triangle (h : Window w e n) (i k : Nat) (room : i+k < n) :
    8 * diff w i (k+1) = diff w i k + diff e i k ∧
    9 * diff w i (k+1) = diff w (i+1) k + diff e i k := by
  induction k generalizing i with
  | zero =>
    have := h.link i room
    simp only [diff]
    omega
  | succ k ih =>
    obtain ⟨a,b⟩ := ih i (by omega)
    obtain ⟨c,d⟩ := ih (i+1) (by omega)
    simp only [diff] at a b c d ⊢
    omega

private theorem cut_div (h : Window w e n) (i k : Nat) (room : i+k < n) :
    w (i+1) / 8^k / 9 = w i / 8^(k+1) := by
  have same : w (i+1) / 9 = w i / 8 := by
    have := h.link i (by omega)
    have := h.bit i (by omega)
    omega
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul,
    same, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- Subtracting the common quotient leaves the signed carry. -/
theorem read (h : Window w e n) (i k : Nat) (room : i+k ≤ n) :
    diff w i k = carry e i k + ↑(w i / 8^k) := by
  induction k with
  | zero => simp [diff, carry]
  | succ k ih =>
    have := (triangle h i k (by omega)).1
    rw [ih (by omega)] at this
    rw [carry, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    omega

theorem read_back (h : Window w e n) (i k : Nat) (room : i+k ≤ n) :
    diff w i k = back e i k + ↑(w i / 8^k) := by
  induction k generalizing i with
  | zero => simp [diff, back]
  | succ k ih =>
    have := (triangle h i k (by omega)).2
    rw [ih (i+1) (by omega)] at this
    rw [back, ← cut_div h i k (by omega)]
    omega

/-- This is an identity on arbitrary finite Boolean words. It does
not require knowing an integer path, its seed, or any of its states. -/
theorem two_ends (e : Nat → Nat) (i k : Nat) (bits : ∀ j < i+k, e j ≤ 1) :
    carry e i k = back e i k := by
  obtain ⟨r,c,_⟩ := normal_form e (i+k) bits
  have lo := read c.toWindow i k (Nat.le_refl _)
  have hi := read_back c.toWindow i k (Nat.le_refl _)
  omega

/-- Remainder on adding a pair of future. -/
def next8 (e : Nat → Nat) (i k : Nat) : Int :=
  8 * carry e i (k+1) - carry e i k - diff e i k

/-- Remainder on adding a pair of past. -/
def next9 (e : Nat → Nat) (i k : Nat) : Int :=
  9 * carry e i (k+1) - carry e (i+1) k - diff e i k

/-- The two remainders recover actual digits at opposite endpoints.
The left side is computed entirely from the Boolean word. -/
theorem digits (h : Window w e n) (i k : Nat) (room : i+k < n) :
    next8 e i k = ↑(w i / 8^k % 8) ∧
    next9 e i k = ↑(w (i+k+1) / 9^k % 9) := by
  obtain ⟨a,b⟩ := triangle h i k room
  have m := read h i (k+1) (by omega)
  have l := read h i k (by omega)
  have r := read h (i+1) k (by omega)
  have sub : Window (fun j => w (i+1+j)) (fun j => e (i+1+j)) k := by
    refine ⟨fun j hj => h.bit _ (by omega), fun j hj => ?_⟩
    rw [← Nat.add_assoc]
    exact h.link _ (by omega)
  have eq := sub.conserved (Nat.le_refl k)
  simp only [modulus_end, Nat.add_zero, show i+1+k=i+k+1 by omega] at eq
  unfold next8 next9
  rw [eq]
  have d := cut_div h i k room
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at m d
  omega

/-- Zero new high groups mean that the normalized starting residues
have stopped changing. -/
theorem stable {r s : Nat → Nat} (cr : Canonical r e n)
    (cs : Canonical s e (n+1)) :
    s 0 = r 0 ↔ next8 e 0 n = 0 := by
  obtain ⟨a,ha,_,same⟩ := cr.future cs
  have seed := same 0 (Nat.zero_le n)
  rw [modulus_zero] at seed
  have small := cr.small 0 (Nat.zero_le n)
  rw [modulus_zero] at small
  have digit := (digits cs.toWindow 0 n (by omega)).1
  rw [seed, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt small, Nat.zero_add, Nat.mod_eq_of_lt ha] at digit
  rw [seed, digit]
  simp [Nat.mul_eq_zero]

private def follow (x : Nat) (e : Nat → Nat) : Nat → Nat
  | 0 => x
  | j+1 => (9 * follow x e j + e j) / 8

private theorem follows (h : Window w e n) (x : Nat) (seed : w 0 = x)
    (j : Nat) (hj : j ≤ n) : follow x e j = w j := by
  induction j with
  | zero => exact seed.symm
  | succ j ih =>
    rw [follow, ih (by omega), ← h.link _ hj]
    omega

/-- For a nonzero infinite Boolean word, the only remaining condition
is eventual exact division at the binary end of the common carry.
The excluded all-zero word has the algebraic realization w = 0. -/
theorem fixed_seed_iff (bits : ∀ j, e j ≤ 1) (one : ∃ j, e j = 1) :
    (∃ w, ∀ n, Path w e n) ↔ ∃ N, ∀ n ≥ N, next8 e 0 n = 0 := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w 0, fun n hn => ?_⟩
    have win : Window w e (n+1) := ⟨(h _).bit, (h _).link⟩
    have big : w 0 < 8^n := Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide) n))
    rw [(digits win 0 n (by omega)).1, Nat.div_eq_of_lt big]
    rfl
  · rintro ⟨N,zero⟩
    have exists_c (k : Nat) : ∃ r, Canonical r e k := by
      obtain ⟨r,c,_⟩ := normal_form e k (fun j _ => bits j)
      exact ⟨r,c⟩
    let r := fun k => Classical.choose (exists_c k)
    have c (k : Nat) : Canonical (r k) e k := Classical.choose_spec (exists_c k)
    let x := r N 0
    have fixed (k : Nat) (le : N ≤ k) : r k 0 = x := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
      induction d with
      | zero => rfl
      | succ d ih =>
        exact ((stable (c (N+d)) (c (N+d+1))).mpr (zero (N+d) (by omega))).trans (ih (by omega))
    have win (k : Nat) : Window (follow x e) e k := by
      let m := N+k
      have cw := (c m).toWindow
      have same := follows cw x (fixed m (by unfold m; omega))
      refine ⟨fun j _ => bits j, fun j hj => ?_⟩
      rw [same (j+1) (by unfold m; omega), same j (by unfold m; omega)]
      exact cw.link j (by unfold m; omega)
    obtain ⟨j,hj⟩ := one
    have pos : 0 < follow x e (j+1) := by
      have := (win (j+1)).link j (by omega)
      omega
    have base := (win (j+1)).physical (by omega) (Nat.le_refl _) pos
    exact ⟨follow x e, fun k => ⟨base.start,(win k).bit,(win k).link⟩⟩

end CollatzPairCarry
