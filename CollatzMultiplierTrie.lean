import CollatzMultiplierRun
import CollatzMultiplierCore

/-!
# A machine for a prescribed finite isometry

An isometry of the words through width N prescribes, at each node of
the complete binary tree, whether the next output bit copies or flips
the current input bit. Storing the node gives a single reversible
machine that implements all the prescribed widths simultaneously.
The machine copies the remaining input bits after depth N.
-/

namespace CollatzMultiplier

private structure Node (N : Nat) where
  j : Nat
  p : Nat
  depth : j ≤ N
  fit : p < 2^j

private def Node.advance {N : Nat} (s : Node N) (i : Nat) : Node N :=
  if h : s.j < N then
    ⟨s.j+1, s.p + 2^s.j*(i%2), h, by
      have := s.fit
      rw [Nat.pow_succ']
      rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e <;> rw [e] <;> simp <;> omega⟩
  else s

private def trie (N : Nat) (H : Nat → Nat) : Machine where
  State := Node N
  start := ⟨0, 0, Nat.zero_le _, by decide⟩
  q := 2^(N+1)-1
  encode := fun s => ⟨2^s.j+s.p-1, by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) s.depth
    have := s.fit
    rw [Nat.pow_succ']
    omega⟩
  inj := by
    rintro ⟨j,p,_,hp⟩ ⟨k,r,_,hr⟩ eq
    have e := congrArg Fin.val eq
    dsimp only at e
    have ordered (u v x : Nat) (lt : u < v) (fit : x < 2^u) : 2^u+x < 2^v := by
      have b := Nat.pow_le_pow_right (by decide : 0 < 2) lt
      rw [Nat.pow_succ'] at b
      omega
    have jk : j = k := by
      have := ordered j k p
      have := ordered k j r
      omega
    subst k
    have : p = r := by omega
    subst r
    rfl
  flip := fun s => decide (s.j < N ∧ H s.p / 2^s.j % 2 = 1)
  next := Node.advance

private theorem trie_bit (N : Nat) (H : Nat → Nat)
    (iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n))
    (j p x : Nat) (hj : j < N) (hp : p < 2^j) :
    bit (decide (j < N ∧ H p / 2^j % 2 = 1)) (x%2) =
      H (p+2^j*x) / 2^j % 2 := by
  have low : H (p+2^j*x) % 2^j = H p % 2^j :=
    (iso j (by omega) _ _).mpr (Nat.add_mul_mod_self_left _ _ _)
  have eq := iso (j+1) hj (p+2^j*x) p
  have pos := Nat.two_pow_pos j
  rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x := H p), low, Nat.add_left_cancel_iff,
      Nat.mul_left_cancel_iff pos, Nat.mod_mul (x := p+2^j*x), Nat.mod_mul (x := p),
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hp,
      Nat.zero_add, Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff pos] at eq
  simp only [bit, decide_eq_true_eq]
  split <;> omega

private theorem trie_read (N : Nat) (H : Nat → Nat)
    (iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n))
    (n : Nat) (s : Node N) (x : Nat) (room : s.j+n ≤ N) :
    (trie N H).read s n x = H (s.p+2^s.j*x) / 2^s.j % 2^n := by
  induction n generalizing s x with
  | zero => simp [Machine.read, Nat.mod_one]
  | succ n ih =>
    have h : s.j < N := by omega
    have depth : (s.advance (x%2)).j = s.j+1 := by
      rw [Node.advance, dif_pos h]
    have child : (s.advance (x%2)).p = s.p+2^s.j*(x%2) := by
      rw [Node.advance, dif_pos h]
      dsimp only
      rw [Nat.mod_mod]
    rw [Machine.read]
    change bit (decide (s.j < N ∧ H s.p / 2^s.j % 2 = 1)) (x%2) +
      2 * (trie N H).read (s.advance (x%2)) n (x/2) = _
    rw [trie_bit N H iso s.j s.p x h s.fit,
        ih _ _ (by rw [depth]; omega), child, depth]
    have split : s.p+2^s.j*(x%2) + 2^(s.j+1)*(x/2) = s.p+2^s.j*x := by
      rw [Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [split, Nat.pow_succ' (n := n), Nat.mod_mul (x := H _ / _),
      Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- At any fixed finite width an isometry on the low bits can be
implemented simultaneously at that width and at every lower width. -/
theorem realize_bounded (N : Nat) (H : Nat → Nat)
    (iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n)) :
    ∃ M : Machine, M.q = 2^(N+1)-1 ∧ ∀ n, n ≤ N → ∀ x, M.run n x = H x % 2^n := by
  refine ⟨trie N H, rfl, fun n hn x => ?_⟩
  let root : Node N := ⟨0, 0, Nat.zero_le _, by decide⟩
  change (trie N H).read root n x = _
  rw [trie_read N H iso n root x (by simpa [root] using hn)]
  simp [root]

theorem realize (N : Nat) (H : Nat → Nat)
    (iso : ∀ n, n ≤ N → ∀ x y : Nat, (H x % 2^n = H y % 2^n ↔ x % 2^n = y % 2^n)) :
    ∃ M : Machine, ∀ n, n ≤ N → ∀ x, M.run n x = H x % 2^n := by
  obtain ⟨M, _, correct⟩ := realize_bounded N H iso
  exact ⟨M, correct⟩

end CollatzMultiplier
