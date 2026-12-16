import CollatzMultiplierCore
import CollatzMultiplierScale
import CollatzMultiplierRun

/-!
# One-tick conjugacy with signed odd constants

The integer numerator may be negative. Perform the division in the
integers and reduce to n bits afterwards. Each clock equation thus
compares two n-bit outputs given n+1 bits of input.
-/

namespace CollatzMultiplier

def tick (a : Nat) (c : Int) (n x : Nat) : Nat :=
  (((if x%2=0 then (x:Int) else (a:Int)*x+c) / 2) % (2:Int)^n).toNat

def Matches (M : Machine) (a : Nat) (c : Int) (b : Nat) (d : Int) : Prop :=
  ∀ n x, M.run n (tick a c n x) = tick b d n (M.run (n+1) x)

private theorem cast_tick (a : Nat) (c : Int) (n x : Nat) :
    (tick a c n x : Int) =
      ((if x%2=0 then (x:Int) else (a:Int)*x+c) / 2) % (2:Int)^n := by
  unfold tick
  rw [Int.ofNat_toNat, Int.max_eq_left (Int.emod_nonneg _ (by
    have : 0 < (2:Int)^n := Int.pow_pos (by decide)
    omega))]

theorem tick_one (a n x : Nat) : tick a 1 n x = step a x % 2^n := by
  apply Int.ofNat_inj.mp
  rw [cast_tick, Int.natCast_emod, Int.natCast_pow, step]
  split <;> simp [Int.natCast_ediv, Int.natCast_add, Int.natCast_mul]

theorem tick_lt (a : Nat) (c : Int) (n x : Nat) : tick a c n x < 2^n := by
  rw [← Int.ofNat_lt, cast_tick, Int.natCast_pow]
  exact Int.emod_lt_of_pos _ (Int.pow_pos (by decide))

theorem tick_mod (a : Nat) (c : Int) (n x : Nat) :
    tick a c n (x % 2^(n+1)) = tick a c n x := by
  have shift (u t : Nat) : tick a c n (u+2^(n+1)*t) = tick a c n u := by
    apply Int.ofNat_inj.mp
    rw [cast_tick, cast_tick, Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow,
      show ((2:Nat):Int) = 2 by rfl]
    split
    · rw [Int.add_mul_ediv_left _ _ (by decide), Int.add_mul_emod_self_left]
    · rw [Int.mul_add, Int.add_right_comm, Int.mul_left_comm (a:Int) 2,
        Int.add_mul_ediv_left _ _ (by decide), Int.mul_left_comm (a:Int),
        Int.add_mul_emod_self_left]
  exact ((congrArg (tick a c n) (Nat.mod_add_div x (2^(n+1)))).symm.trans
    (shift _ _)).symm

private theorem cancel_odd (n : Nat) {c x y : Int} (hc : c%2=1)
    (eq : c*x % 2^n = c*y % 2^n) : x % 2^n = y % 2^n := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.mul_sub,
    ← Int.dvd_iff_emod_eq_zero, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_pow, Int.natAbs_mul] at eq
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  have unit : Nat.Coprime 2 c.natAbs := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec, show c.natAbs % 2 = 1 by omega]
    decide
  exact (unit.pow_left n).dvd_of_dvd_mul_left eq

private theorem numer (a : Nat) (c : Int) (n x : Nat) (ha : a%2=1) (hc : c%2=1) :
    2 * (tick a c n x : Int) % 2^(n+1) =
      (if x%2=0 then (x:Int) else (a:Int)*x+c) % (2:Int)^(n+1) := by
  have even : (if x%2=0 then (x:Int) else (a:Int)*x+c) % 2 = 0 := by
    split
    · omega
    · rw [Int.add_emod, Int.mul_emod, hc, show (a:Int)%2 = 1 by omega]
      omega
  rw [cast_tick, Int.pow_succ', Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<2)]
  conv => rhs; rw [← Int.mul_ediv_cancel_of_emod_eq_zero even,
    Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<2)]
  rw [Int.emod_emod]

private theorem mul_eq {x y m : Int} (e : x%m = y%m) (a : Int) :
    a*x % m = a*y % m := by
  rw [Int.mul_emod, e, ← Int.mul_emod]

private theorem scaled_tick (a n x y : Nat) (c d : Int)
    (ha : a%2=1) (hc : c%2=1) (hd : d%2=1)
    (eq : c*y % 2^(n+1) = d*x % (2:Int)^(n+1)) :
    c * (tick a d n y : Int) % 2^n = d * (tick a c n x : Int) % 2^n := by
  have parity : y%2=x%2 := by
    have e := congrArg (· % (2:Int)) eq
    have dv : (2:Int) ∣ 2^(n+1) := ⟨(2:Int)^n, Int.pow_succ' _ _⟩
    dsimp only at e
    rw [Int.emod_emod_of_dvd _ dv, Int.emod_emod_of_dvd _ dv, Int.mul_emod, hc,
      Int.mul_emod d, hd] at e
    omega
  have l := mul_eq (numer a d n y ha hd) c
  have r := mul_eq (numer a c n x ha hc) d
  rw [Int.mul_left_comm c 2, parity] at l
  rw [Int.mul_left_comm d 2] at r
  have e : 2 * (c * (tick a d n y : Int)) % 2^(n+1) =
      2 * (d * (tick a c n x : Int)) % 2^(n+1) := by
    rw [l, r]
    split
    · exact eq
    · rw [Int.mul_add, Int.mul_add d, Int.mul_left_comm c, Int.mul_left_comm d,
        Int.mul_comm c d, Int.add_emod, mul_eq eq, ← Int.add_emod]
  rw [Int.pow_succ', Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int) < 2),
    Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int) < 2)] at e
  omega

/-- When the multiplier is fixed, scaling by d/c matches each tick. -/
theorem same_multiplier (a : Nat) (c d : Int)
    (ha : a%2=1) (hc : c%2=1) (hd : d%2=1) :
    ∃ M : Machine, M.q = 2 * (c.natAbs + d.natAbs) + 1 ∧ Matches M a c a d := by
  obtain ⟨M, size, sc⟩ := scale c d hc hd
  refine ⟨M, size, fun n x => ?_⟩
  have eq := cancel_odd n hc ((sc n (tick a c n x)).trans
    (scaled_tick a n x _ c d ha hc hd (sc (n+1) x)).symm)
  have p : ((2^n : Nat) : Int) = 2^n := Int.natCast_pow _ _
  rw [← p, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt (M.run_lt _ _),
    Nat.mod_eq_of_lt (tick_lt _ _ _ _)] at eq
  exact Int.ofNat_inj.mp eq

end CollatzMultiplier
