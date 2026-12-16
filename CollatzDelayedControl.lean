import CollatzPrefixControl
import CollatzControlSymmetry

/-!
# Delayed observation of a Collatz prefix

A prefix is fixed before z is supplied. At d ticks after the boundary we
observe just the parity bit. The resulting functions of z separate all
affine actions modulo 2^(d+1), even though any one run gives only one bit.
-/

namespace BooleanMachine

open CollatzDescent CollatzRunDescent

def observe (d x : Nat) : Bool := decide (iterate x d % 2 = 1)

private theorem half_flip (d x : Nat) : observe d (x + 2^d) ≠ observe d x := by
  have e := iterate_add_pow_mul x 1 d
  rw [Nat.mul_one, Nat.mul_one] at e
  have odd : 3^(oddCount x d) % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold observe
  rw [e, Nat.add_mod, odd]
  simp
  omega

private theorem full_period (d x : Nat) : observe d (x + 2^(d+1)) = observe d x := by
  unfold observe
  rw [Nat.pow_succ, iterate_add_pow_mul, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero,
    Nat.mod_mod]

/-- Equality of affine maps modulo M follows from the two coefficients. -/
private theorem affine_mod {a b c e M : Nat}
    (ha : a%M = c%M) (hb : b%M = e%M) (x : Nat) :
    (a*x+b)%M = (c*x+e)%M := by
  rw [Nat.add_mod, Nat.mul_mod, ha, hb, ← Nat.mul_mod, ← Nat.add_mod]

private theorem precompose (h a b c : Nat) (hh : 3 ≤ h) :
    ∃ u, (3^a*u+b)%2^h = c%2^h := by
  let P := 2^(h-2)
  let M := 2^h
  have ppos : 0 < P := Nat.pow_pos (by decide)
  have inv : (3^a * 3^(a*(P-1))) % M = 1 % M := by
    rw [← Nat.pow_add, show a + a*(P-1) = a*P by
      rw [Nat.mul_sub, Nat.mul_one]; have := Nat.mul_le_mul_left a ppos; omega]
    change 3^(a*P)%2^h = 3^0%2^h
    exact (three_period h hh _ _).mpr (by simp [P])
  let v := c+M-b%M
  have le : b%M ≤ c+M := by
    have := Nat.mod_lt b (show 0 < M from Nat.pow_pos (by decide))
    omega
  refine ⟨3^(a*(P-1))*v, ?_⟩
  rw [← Nat.mul_assoc, affine_mod inv (rfl : b%M = b%M), Nat.one_mul,
    ← Nat.add_mod_mod, Nat.sub_add_cancel le, Nat.add_mod_right]

private theorem no_symmetry_after_affine (d a b : Nat) (hd : 2 ≤ d)
    (s u : Nat)
    (sym : ∀ x, observe d (3^a*(3^s*x+u)+b) = observe d (3^a*x+b)) :
    3^s % 2^(d+1) = 1 ∧ u % 2^(d+1) = 0 := by
  let f := fun x => observe d (3^a*x+b)
  have per (x) : f (x + 2^(d+1)) = f x := by
    apply periodic_respects_mod (full_period d)
    rw [Nat.mul_add, Nat.add_right_comm, Nat.add_mul_mod_self_right]
  have flip (x) : f (x + 2^(d+1-1)) ≠ f x := by
    have odd : 3^a % 2 = 1 := by rw [Nat.pow_mod]; simp
    obtain ⟨j,k,e⟩ := Nat.mod_eq_mod_iff.mp (show 3^a%2 = 1%2 from odd)
    have hm : (3^a*(x+2^d)+b)%2^(d+1) = (3^a*x+b+2^d)%2^(d+1) := by
      apply Nat.mod_eq_mod_iff.mpr
      refine ⟨j, k, ?_⟩
      rw [Nat.pow_succ]; grind
    dsimp [f]
    rw [periodic_respects_mod (full_period d) hm]
    exact half_flip d _
  exact no_affine_symmetry (d+1) (by omega) f per flip s u sym

/-- Equality as functions on z forces equality of both affine coefficients. -/
theorem delayed_exact (d a b t c : Nat) (hd : 2 ≤ d) :
    (∀ z, observe d (3^a*z+b) = observe d (3^t*z+c)) ↔
    a % 2^(d-1) = t % 2^(d-1) ∧ b % 2^(d+1) = c % 2^(d+1) := by
  have hh : 3 ≤ d+1 := by omega
  have period := three_period (d+1) hh
  rw [show d+1-2 = d-1 by omega] at period
  constructor
  · intro eq
    let P := 2^(d-1)
    let r := t+P-a%P
    have lt := Nat.mod_lt a (show 0 < P from Nat.pow_pos (by decide))
    have slopes : 3^(a+r)%2^(d+1) = 3^t%2^(d+1) := by
      apply (period _ _).mpr
      change (a+(t+P-a%P))%P = t%P
      rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right]
    obtain ⟨u,offset⟩ := precompose (d+1) a b c hh
    have sym (x) : observe d (3^a*(3^r*x+u)+b) = observe d (3^a*x+b) := by
      rw [eq x]
      apply periodic_respects_mod (full_period d)
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
      exact affine_mod slopes offset x
    obtain ⟨hs,hu⟩ := no_symmetry_after_affine d a b hd r u sym
    constructor
    · apply (period _ _).mp
      rw [← slopes, Nat.pow_add 3 a r, Nat.mul_mod (3^a), hs, Nat.mul_one, Nat.mod_mod]
    · rw [← offset, Nat.add_mod, Nat.mul_mod, hu, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  · rintro ⟨ha,hb⟩ z
    exact periodic_respects_mod (full_period d) (affine_mod ((period a t).mpr ha) hb z)

/-- A finite table of inputs suffices to distinguish the responses. -/
theorem delayed_exact_block (d a b t c : Nat) (hd : 2 ≤ d) :
    (∀ z < 2^(d+1), observe d (3^a*z+b) = observe d (3^t*z+c)) ↔
    a % 2^(d-1) = t % 2^(d-1) ∧ b % 2^(d+1) = c % 2^(d+1) := by
  rw [← delayed_exact d a b t c hd]
  refine ⟨fun eq z => ?_, fun eq z _ => eq z⟩
  have reduce (i u : Nat) :
      observe d (3^i*z+u) = observe d (3^i*(z%2^(d+1))+u) := by
    apply periodic_respects_mod (full_period d)
    symm
    rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  rw [reduce a b, reduce t c]
  exact eq _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-- The parity response is exactly simulated by the two small residues. -/
theorem delayed_encoding (d k p : Nat) (hd : 2 ≤ d) :
    ∃ a < 2^(d-1), ∃ b < 2^(d+1), ∀ z,
      observe (k+d) (p+2^k*z) = observe d (3^a*z+b) := by
  refine ⟨oddCount p k % 2^(d-1), Nat.mod_lt _ (Nat.pow_pos (by decide)),
    iterate p k % 2^(d+1), Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  intro z
  have eq : observe (k+d) (p+2^k*z) =
      observe d (3^(oddCount p k)*z+iterate p k) := by
    unfold observe
    rw [iterate_add_steps, iterate_add_pow_mul, Nat.add_comm (iterate p k)]
  rw [eq]
  exact (delayed_exact _ _ _ _ _ hd).mpr (by simp) z

/-- Every response in the advertised family occurs at a common prefix length. -/
theorem delayed_realization (d m K a b : Nat) (hd : 2 ≤ d)
    (room : 2*2^(d+1) ≤ 3^m) (budget : 4*m + 2^(d-1) ≤ K+1) :
    ∃ p < 2^K, ∀ z, observe (K+d) (p+2^K*z) = observe d (3^a*z+b) := by
  have bound : 4*m + 2^(d+1-2) ≤ K+1 := by
    rw [show d+1-2 = d-1 by omega]; exact budget
  obtain ⟨p,fit,correct⟩ := control_upper (d+1) m K (by omega) room bound a b
  refine ⟨p,fit,fun z => ?_⟩
  have eq : observe (K+d) (p+2^K*z) = observe d (iterate (p+2^K*z) K) := by
    unfold observe
    rw [iterate_add_steps]
  rw [eq]
  apply periodic_respects_mod (full_period d)
  rw [correct, Nat.add_comm b]

end BooleanMachine
