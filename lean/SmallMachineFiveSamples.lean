import Std

/-!
Five samples of a fixed numerator under successive powers of four.
The stride 3^v freezes the residue modulo 3^u when u ≤ v+1, while
the nonzero residue modulo 11 visits five distinct values.
-/

namespace SmallMachineFiveSamples

private theorem lifts (v : Nat) : ∃ c, 4^(3^v) = 1 + 3^(v+1)*c := by
  induction v with
  | zero => exact ⟨1, by decide⟩
  | succ v ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Nat.pow_succ 3 v, Nat.pow_mul, hc, Nat.pow_succ 3 (v+1), Nat.pow_succ 3 v]
    refine ⟨c + (3^v*3)*c^2 + 3*(3^v)^2*c^3, ?_⟩
    grind

private theorem power_mod {u v : Nat} (hu : u ≤ v+1) (j : Nat) :
    4^(j*3^v) % (3^u) = 1 % (3^u) := by
  obtain ⟨c, hc⟩ := lifts v
  obtain ⟨a, ha⟩ := Nat.pow_dvd_pow 3 hu
  rw [Nat.mul_comm j, Nat.pow_mul, Nat.pow_mod _ j, hc, ha, Nat.mul_assoc,
      Nat.add_mul_mod_self_left, ← Nat.pow_mod, Nat.one_pow]

/-- Multiply by a common power of four to undo the arbitrary starting offset b. -/
private theorem frozen {u v b h j c : Nat} (hu : u ≤ v+1)
    (hs : (4^(b+j*3^v)*c) % (11*3^u) = h % (11*3^u)) :
    c % (3^u) = (4^(b*3^v-b)*h) % (3^u) := by
  have he : (b*3^v-b) + (b+j*3^v) = (b+j)*3^v := by
    have := Nat.le_mul_of_pos_right b (Nat.pow_pos (by decide : 0 < 3) (n := v))
    rw [Nat.add_mul]
    omega
  have ht := congrArg (fun t => t % (3^u)) hs
  dsimp only at ht
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)] at ht
  rw [← Nat.mul_mod_mod _ h, ← ht, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add,
      he, ← Nat.mod_mul_mod, power_mod hu, Nat.mod_mul_mod, Nat.one_mul]

private theorem stride_mod (v : Nat) :
    4^(3^v)%11 = 4 ∨ 4^(3^v)%11 = 9 ∨ 4^(3^v)%11 = 3 ∨ 4^(3^v)%11 = 5 := by
  induction v with
  | zero => exact .inl rfl
  | succ v ih =>
    rw [Nat.pow_succ 3 v, Nat.pow_mul, Nat.pow_mod _ 3]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private theorem order_five : ∀ x : Fin 11, x.val = 4 ∨ x.val = 9 ∨ x.val = 3 ∨ x.val = 5 →
    ∀ y : Fin 11, y.val ≠ 0 → ∀ n : Fin 5, 0 < n.val → (x.val^n.val*y.val)%11 ≠ y.val := by
  decide +kernel

private theorem distinct {u v b h i j c : Nat} (hh : h % 11 ≠ 0) (hij : i < j) (hj : j < 5)
    (hi' : (4^(b+i*3^v)*c) % (11*3^u) = h % (11*3^u))
    (hj' : (4^(b+j*3^v)*c) % (11*3^u) = h % (11*3^u)) : False := by
  have hi11 := congrArg (fun t => t % 11) hi'
  have hj11 := congrArg (fun t => t % 11) hj'
  dsimp only at hi11 hj11
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at hi11 hj11
  have he : b+j*3^v = 3^v*(j-i)+(b+i*3^v) := by
    rw [Nat.mul_comm _ (j-i), Nat.sub_mul]
    have := Nat.mul_le_mul_right (3^v) (Nat.le_of_lt hij)
    omega
  rw [he, Nat.pow_add, Nat.pow_mul 4 (3^v), Nat.mul_assoc, ← Nat.mul_mod_mod,
      hi11, ← Nat.mod_mul_mod, Nat.pow_mod, Nat.mod_mul_mod] at hj11
  exact order_five ⟨_, Nat.mod_lt _ (by decide)⟩ (stride_mod v)
    ⟨_, Nat.mod_lt _ (by decide)⟩ hh ⟨j-i, by omega⟩ (by dsimp; omega) hj11

private theorem pigeon (q : Fin 5 → Nat) (small : ∀ i, q i < 4)
    (inj : ∀ i j, i.val < j.val → q i ≠ q j) : False := by
  have a := small 0
  have b := small 1
  have c := small 2
  have d := small 3
  have e := small 4
  have ab := inj 0 1 (by decide)
  have ac := inj 0 2 (by decide)
  have ad := inj 0 3 (by decide)
  have ae := inj 0 4 (by decide)
  have bc := inj 1 2 (by decide)
  have bd := inj 1 3 (by decide)
  have be := inj 1 4 (by decide)
  have cd := inj 2 3 (by decide)
  have ce := inj 2 4 (by decide)
  have de := inj 3 4 (by decide)
  grind

theorem impossible_stride {u v h b : Nat} (hu : u ≤ v+1) (hh : h % 11 ≠ 0)
    (samples : ∀ j : Nat, j < 5 → ∃ c : Nat, c < 4 * 3^u ∧
      (4^(b+j*3^v)*c) % (11*3^u) = h % (11*3^u)) : False := by
  let c (i : Fin 5) := Classical.choose (samples i.val i.isLt)
  have cs (i : Fin 5) : c i < 4 * 3^u ∧
      (4^(b+i.val*3^v)*c i) % (11*3^u) = h % (11*3^u) :=
    Classical.choose_spec (samples i.val i.isLt)
  apply pigeon (fun i => c i / 3^u)
  · intro i
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 3))).mpr (cs i).1
  · intro i j hij same
    have he : c i = c j := by
      calc
        c i = c i % (3^u) + 3^u*(c i / 3^u) := (Nat.mod_add_div _ _).symm
        _ = c j % (3^u) + 3^u*(c j / 3^u) := by
          rw [frozen hu (cs i).2, frozen hu (cs j).2, same]
        _ = c j := Nat.mod_add_div _ _
    exact distinct hh hij j.isLt (cs i).2 (he.symm ▸ (cs j).2)

theorem impossible {u h b : Nat} (hh : h % 11 ≠ 0)
    (samples : ∀ j : Nat, j < 5 → ∃ c : Nat, c < 4 * 3^u ∧
      (4^(b+j*3^u)*c) % (11*3^u) = h % (11*3^u)) : False :=
  impossible_stride (Nat.le_succ u) hh samples

theorem impossible_short {u h b : Nat} (hh : h % 11 ≠ 0)
    (samples : ∀ j : Nat, j < 5 → ∃ c : Nat, c < 4 * 3^u ∧
      (4^(b+j*3^(u-1))*c) % (11*3^u) = h % (11*3^u)) : False :=
  impossible_stride (u := u) (v := u-1) (by omega) hh samples

end SmallMachineFiveSamples
