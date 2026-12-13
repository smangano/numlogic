import CollatzCycleWords

/-! Independently programmable local cycle-divisibility tests. Each slot uses
the same length and number of odd steps. A switch exchanges the first
parities 10 and 01. -/
namespace CollatzCycleModuli

open CollatzCycleWords

def pair : Bool → List Bool
  | false => [true, false]
  | true => [false, true]

def base : Nat → List Bool
  | 0 => []
  | h+1 => pair false ++ base h

def slot (h : Nat) (b : Bool) := pair b ++ base h

def encode (h : Nat) : List Bool → List Bool
  | [] => []
  | b :: bs => slot h b ++ encode h bs

private theorem pair_ones (b : Bool) : ones (pair b) = 1 := by cases b <;> decide
private theorem pair_length (b : Bool) : (pair b).length = 2 := by cases b <;> decide
private theorem pair_offset (b : Bool) : offset (pair b) = 1 + b.toNat := by cases b <;> decide

theorem base_ones (h : Nat) : ones (base h) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [base,ones_append,pair_ones,ih,Nat.add_comm]

theorem base_length (h : Nat) : (base h).length = 2*h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [base,pair_length,ih]; omega

theorem base_offset (h : Nat) : offset (base h) + 3^h = 4^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [base,offset_append,base_ones,pair_offset,pair_length,Nat.pow_succ' (m:=3),
      Nat.pow_succ' (m:=4)]
    change 3^h*1 + 4*offset (base h) + 3*3^h = 4*4^h
    omega

private theorem slot_ones (h : Nat) (b : Bool) : ones (slot h b) = h+1 := by
  simp [slot,ones_append,pair_ones,base_ones,Nat.add_comm]

private theorem slot_dyadic (h : Nat) (b : Bool) : 2^(slot h b).length = 4^(h+1) := by
  rw [slot,List.length_append,pair_length,base_length,
    show 2+2*h = 2*(h+1) by omega, Nat.pow_mul]

private theorem slot_offset (h : Nat) (b : Bool) :
    3*offset (slot h b) = 3*offset (base (h+1)) + 3^(h+1)*b.toNat := by
  simp only [slot,base,offset_append,base_ones,pair_length,pair_offset,
    Bool.toNat_false,Nat.add_zero,Nat.mul_one,Nat.mul_add,Nat.pow_succ']
  ac_rfl

private theorem addCong {a b c d m : Nat} (h : a%m=b%m) (k : c%m=d%m) :
    (a+c)%m=(b+d)%m := by rw [Nat.add_mod a c,Nat.add_mod b d,h,k]

private theorem mulCong {a b c d m : Nat} (h : a%m=b%m) (k : c%m=d%m) :
    (a*c)%m=(b*d)%m := by rw [Nat.mul_mod a c,Nat.mul_mod b d,h,k]

private theorem base_zero (h m : Nat) (period : m ∣ 4^(h+1)-3^(h+1)) :
    offset (base (h+1)) % m = 0 := by
  have eq := base_offset (h+1)
  have off : 4^(h+1)-3^(h+1)=offset (base (h+1)) := by omega
  exact Nat.mod_eq_zero_of_dvd (off ▸ period)

/-- Up to a power of 3 that is a unit modulo m, the offset counts the switches. -/
theorem encode_mod (h m : Nat) (period : m ∣ 4^(h+1)-3^(h+1)) (bs : List Bool) :
    (3*offset (encode h bs)) % m = (3^(ones (encode h bs))*ones bs) % m := by
  have zero := base_zero h m period
  have common : (4^(h+1))%m = (3^(h+1))%m := by
    rw [← base_offset, Nat.add_mod, zero, Nat.zero_add, Nat.mod_mod]
  induction bs with
  | nil => simp [encode,ones,offset]
  | cons b bs ih =>
    let tail := encode h bs
    let A := 3^(ones tail)
    let Q := 3^(h+1)
    have tile : (3*offset (slot h b))%m = (Q*b.toNat)%m := by
      rw [slot_offset,Nat.add_mod,Nat.mul_mod 3 (offset _),zero,Nat.mul_zero,
        Nat.zero_mod,Nat.zero_add,Nat.mod_mod]
    have eq1 := mulCong (show A%m=A%m from rfl) tile
    have eq2 := mulCong common ih
    have eq := addCong eq1 eq2
    have cc : ones (b::bs) = b.toNat + ones bs := by cases b <;> simp [ones,Nat.add_comm]
    simp only [encode,offset_append,ones_append,slot_ones,slot_dyadic,Nat.pow_add,cc]
    change (3*(A*offset (slot h b)+4^(h+1)*offset tail))%m =
      ((Q*A)*(b.toNat+ones bs))%m
    calc
      _ = (A*(3*offset (slot h b))+4^(h+1)*(3*offset tail))%m := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ = (A*(Q*b.toNat)+Q*(A*ones bs))%m := eq
      _ = _ := by rw [Nat.mul_add]; congr 1 <;> ac_rfl

theorem local_filter (h m : Nat) (period : m ∣ 4^(h+1)-3^(h+1))
    (unit : Nat.Coprime m 3) (bs : List Bool) :
    m ∣ offset (encode h bs) ↔ m ∣ ones bs := by
  have eq := encode_mod h m period bs
  have leading : m ∣ 3*offset (encode h bs) ↔ m ∣ offset (encode h bs) :=
    ⟨unit.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d 3⟩
  have trailing : m ∣ 3^(ones (encode h bs))*ones bs ↔ m ∣ ones bs :=
    ⟨(unit.pow_right _).dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d _⟩
  rw [← leading, ← trailing, Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,eq]

private theorem encode_shape (h : Nat) (bs : List Bool) :
    2^(encode h bs).length = (4^(h+1))^bs.length ∧
    3^ones (encode h bs) = (3^(h+1))^bs.length := by
  induction bs with
  | nil => simp [encode,ones]
  | cons b bs ih =>
    simp only [encode,List.length_append,ones_append,Nat.pow_add,
      slot_dyadic,slot_ones,ih.1,ih.2,List.length_cons,Nat.pow_succ',and_self]

/-- The selected modulus really divides the cycle denominator. -/
theorem denominator_filter (h m : Nat) (period : m ∣ 4^(h+1)-3^(h+1))
    (bs : List Bool) : m ∣ 2^(encode h bs).length - 3^ones (encode h bs) := by
  have common : (4^(h+1))%m = (3^(h+1))%m := by
    rw [← base_offset, Nat.add_mod, base_zero h m period, Nat.zero_add, Nat.mod_mod]
  have eq : ((4^(h+1))^bs.length)%m = ((3^(h+1))^bs.length)%m := by
    rw [Nat.pow_mod (4^(h+1)), Nat.pow_mod (3^(h+1)), common]
  rw [(encode_shape h bs).1,(encode_shape h bs).2]
  refine ⟨((4^(h+1))^bs.length)/m-((3^(h+1))^bs.length)/m, ?_⟩
  have a := Nat.mod_add_div ((4^(h+1))^bs.length) m
  have b := Nat.mod_add_div ((3^(h+1))^bs.length) m
  rw [Nat.mul_sub]
  omega

/-- Repeat each input bit k times, retaining physically disjoint switch banks. -/
def bank (k : Nat) : List Bool → List Bool
  | [] => []
  | b::bs => List.replicate k b ++ bank k bs

private theorem ones_replicate (k : Nat) (b : Bool) :
    ones (List.replicate k b) = k*b.toNat := by
  induction k with
  | zero => simp [ones]
  | succ k ih =>
    cases b <;> simp [List.replicate_succ,ones,Bool.toNat_false,Bool.toNat_true] at ih ⊢ <;> omega

theorem ones_bank (k : Nat) (bs : List Bool) : ones (bank k bs) = k*ones bs := by
  induction bs with
  | nil => simp [bank,ones]
  | cons b bs ih =>
    simp only [bank,ones_append,ones_replicate,ih]
    cases b <;> simp [ones,Nat.mul_add,Nat.add_comm]

/-- The two chosen factors of the full cycle denominator impose independent
divisibility tests on the Hamming weights of two disjoint input words.
Other factors of that denominator may impose additional constraints. -/
theorem independent_filters (h m n : Nat) (cop : Nat.Coprime m n)
    (mu : Nat.Coprime m 3) (nu : Nat.Coprime n 3)
    (period : m*n ∣ 4^(h+1)-3^(h+1)) (x y : List Bool) :
    let w := encode h (bank n x ++ bank m y)
    (m*n ∣ 2^w.length - 3^ones w) ∧
      (m ∣ offset w ↔ m ∣ ones x) ∧ (n ∣ offset w ↔ n ∣ ones y) := by
  dsimp only
  refine ⟨denominator_filter h (m*n) period _, ?_, ?_⟩
  · rw [local_filter h m (Nat.dvd_trans (Nat.dvd_mul_right m n) period) mu,
      ones_append,ones_bank,ones_bank,Nat.dvd_add_left (Nat.dvd_mul_right m _)]
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d n⟩
  · rw [local_filter h n (Nat.dvd_trans (Nat.dvd_mul_left n m) period) nu,
      ones_append,ones_bank,ones_bank,Nat.dvd_add_right (Nat.dvd_mul_right n _)]
    exact ⟨cop.symm.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d m⟩

private theorem repeat_residue (m : Nat) (f : Nat → Nat) (bounded : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have := bounded 0 (by omega); omega
  | succ m ih =>
    by_cases endHit : ∃ i ≤ m, f i = f (m+1)
    · obtain ⟨i, hi, eq⟩ := endHit; exact ⟨i,m+1,by omega,by omega,eq⟩
    · have absent (i) (hi : i ≤ m) : f i ≠ f (m+1) := fun eq => endHit ⟨i,hi,eq⟩
      let g (i : Nat) := if f i = m then f (m+1) else f i
      have small (i) (hi : i ≤ m) : g i < m := by
        have := bounded i (by omega); have := bounded (m+1) (by omega)
        have := absent i hi; dsimp [g]; split <;> omega
      obtain ⟨i,j,lt,le,eq⟩ := ih g small
      refine ⟨i,j,lt,by omega,?_⟩
      have := absent i (by omega); have := absent j le
      dsimp [g] at eq; split at eq <;> split at eq <;> omega

private theorem congr_dvd_sub {a b m : Nat} (eq : a%m=b%m) : m ∣ a-b := by
  refine ⟨a/m-b/m, ?_⟩
  have := Nat.mod_add_div a m; have := Nat.mod_add_div b m
  rw [Nat.mul_sub]; omega

private theorem unit_period (a m : Nat) (positive : 0 < m) (basePos : 0 < a)
    (unit : m.Coprime a) : ∃ k > 0, k ≤ m ∧ (a^k)%m = 1%m := by
  obtain ⟨i,j,lt,le,eq⟩ := repeat_residue m (fun i => a^i%m) (fun _ _ => Nat.mod_lt _ positive)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [Nat.pow_add] at eq
  have divides := congr_dvd_sub eq.symm
  have diff : a^i*a^k - a^i = a^i*(a^k-1) := by rw [Nat.mul_sub,Nat.mul_one]
  rw [diff] at divides
  obtain ⟨q, hq⟩ := (unit.pow_right i).dvd_of_dvd_mul_left divides
  have pos := Nat.pow_pos basePos (n:=k)
  have split : a^k=1+m*q := by omega
  exact ⟨k,by omega,by omega,by rw [split,Nat.add_mul_mod_self_left]⟩

/-- A common stride of at most m² exists for every positive modulus coprime to 6,
so a bounded search suffices to construct the slot size. -/
theorem bounded_period (m : Nat) (pos : 0 < m) (cop : m.Coprime 6) :
    ∃ h < m*m, m ∣ 4^(h+1)-3^(h+1) := by
  have units : m.Coprime 2 ∧ m.Coprime 3 := Nat.coprime_mul_iff_right.mp cop
  obtain ⟨u,hu,bu,eu⟩ := unit_period 4 m pos (by decide) (units.1.pow_right 2)
  obtain ⟨v,hv,bv,ev⟩ := unit_period 3 m pos (by decide) units.2
  have uv := Nat.mul_pos hu hv
  have bound := Nat.mul_le_mul bu bv
  refine ⟨u*v-1, by omega, ?_⟩
  rw [show u*v-1+1 = u*v by omega]
  apply congr_dvd_sub
  calc
    (4^(u*v))%m = (1^v)%m := by rw [Nat.pow_mul,Nat.pow_mod (4^u),eu,← Nat.pow_mod]
    _ = (1^u)%m := by simp
    _ = (3^(u*v))%m := by rw [Nat.mul_comm u v,Nat.pow_mul,Nat.pow_mod (3^v),ev,← Nat.pow_mod]

/-- Two arbitrary chosen coprime moduli away from 2 and 3 admit a single
common slot size that works for *all* independently chosen payloads. -/
theorem arbitrary_filters (m n : Nat) (pos : 0 < m*n) (cop : m.Coprime n)
    (units : (m*n).Coprime 6) : ∃ h < (m*n)*(m*n), ∀ x y : List Bool,
    let w := encode h (bank n x ++ bank m y)
    (m*n ∣ 2^w.length - 3^ones w) ∧
      (m ∣ offset w ↔ m ∣ ones x) ∧ (n ∣ offset w ↔ n ∣ ones y) := by
  obtain ⟨h,bound,period⟩ := bounded_period (m*n) pos units
  have both : (m*n).Coprime 2 ∧ (m*n).Coprime 3 := Nat.coprime_mul_iff_right.mp units
  obtain ⟨mu,nu⟩ := Nat.coprime_mul_iff_left.mp both.2
  exact ⟨h, bound, independent_filters h m n cop mu nu period⟩

end CollatzCycleModuli
