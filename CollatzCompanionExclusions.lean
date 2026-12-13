import CollatzCoalescence
import CollatzMergerSignature

/-! Three low-bit patterns of the row index force a balanced meeting with a
strictly smaller companion. The ten initial shortcuts precede both clocks. -/

namespace CollatzCompanionExclusions

open CollatzDescent CollatzMergerSignature

structure Witness where
  residue : Nat
  depth : Nat
  index : Nat
  odds : Nat
  finish : Nat

def witness : Fin 3 → Witness
  | 0 => ⟨254977, 19, 0, 4, 2326103⟩
  | 1 => ⟨155033, 19, 0, 3, 471446⟩
  | _ => ⟨144417, 18, 1, 3, 878330⟩

def seed (b : Nat) (r : Fin 3) := 1024 * (3*b + r.val) + 511
def companion (b j : Nat) := 1024 * (b+j) - 1

private abbrev Path (x h p v : Nat) := oddCount x h = p ∧ iterate x h = v

set_option maxRecDepth 4096 in
/-- Direct checks at the three representatives. The initial runs have
different odd counts, giving equal changes in their post-prefix states
when the high bits of the row index change. -/
theorem representative_paths : ∀ r : Fin 3,
    let w := witness r
    let n := seed w.residue r
    let m := companion w.residue w.index
    0 < w.residue ∧ m < n ∧ oddCount n 10 = 9 ∧ oddCount m 10 = 10 ∧
      Path (iterate n 10) w.depth w.odds w.finish ∧
      Path (iterate m 10) w.depth w.odds w.finish := by
  decide +kernel

private theorem lift_path {x h p v : Nat} (ok : Path x h p v) (k : Nat) :
    Path (x + 2^h*k) h p (v + 3^p*k) := by
  simp only [Path, iterate_add_pow_mul, oddCount_add_pow_mul, ok.1, ok.2, and_self]

/-- In each of the three specified congruence classes, the indicated
smaller seed meets at the stated depth, for every choice of higher bits. -/
theorem forced_meeting (b : Nat) (r : Fin 3)
    (suffix : b % 2^(witness r).depth = (witness r).residue) :
    let w := witness r
    let n := seed b r
    let m := companion b w.index
    let finish := w.finish + 3^w.odds * (59049 * (b / 2^w.depth))
    m < n ∧ Path (iterate n 10) w.depth w.odds finish ∧
      Path (iterate m 10) w.depth w.odds finish := by
  let w := witness r
  let k := b / 2^w.depth
  let d := 2^w.depth * k
  have form : b = w.residue + d := by
    have decomp := Nat.mod_add_div b (2^w.depth)
    change b % 2^w.depth = w.residue at suffix
    rw [suffix] at decomp
    exact decomp.symm
  obtain ⟨pos, smaller, no, mo, np, mp⟩ := representative_paths r
  change 0 < w.residue at pos
  change companion w.residue w.index < seed w.residue r at smaller
  have nshift : seed b r = seed w.residue r + 2^10*(3*d) := by
    unfold seed
    omega
  have mshift : companion b w.index = companion w.residue w.index + 2^10*d := by
    unfold companion
    omega
  have commute : 59049*d = 2^w.depth*(59049*k) := Nat.mul_left_comm _ _ _
  have yn : iterate (seed b r) 10 = iterate (seed w.residue r) 10 + 2^w.depth*(59049*k) := by
    rw [nshift, iterate_add_pow_mul, no, ← commute]
    omega
  have ym : iterate (companion b w.index) 10 =
      iterate (companion w.residue w.index) 10 + 2^w.depth*(59049*k) := by
    rw [mshift, iterate_add_pow_mul, mo, ← commute]
  exact ⟨by change companion b w.index < seed b r; omega, yn ▸ lift_path np _, ym ▸ lift_path mp _⟩

theorem cannot_miss_smaller (b : Nat) (r : Fin 3)
    (suffix : b % 2^(witness r).depth = (witness r).residue) :
    ¬ MissesSmaller (seed b r) b := by
  obtain ⟨smaller, np, mp⟩ := forced_meeting b r suffix
  intro misses
  exact misses (witness r).index smaller
    ⟨(witness r).depth, np.2.trans mp.2.symm, np.1.trans mp.1.symm⟩

/-- If the inverse word with `p` odd shortcuts and `a` halving shortcuts
exists and expands forward, it produces a strictly smaller predecessor.
A globally least nonconvergent seed therefore avoids this ternary class. -/
theorem least_forbidden_ternary {s : Nat} (least : LeastNonconverger s)
    (p a : Nat) (hp : 0 < p) (scale : 2^(p+a) < 3^p) :
    ¬ 3^p ∣ (2^a*s + 1) := by
  rintro ⟨q, factor⟩
  have qpos : 0 < q := by
    cases q with
    | zero => simp at factor
    | succ => omega
  have scaled : 2^a * (2^p*q) < 2^a*s+1 := by
    calc
      2^a * (2^p*q) = 2^(p+a)*q := by rw [Nat.pow_add]; ac_rfl
      _ < 3^p*q := Nat.mul_lt_mul_of_pos_right scale qpos
      _ = 2^a*s+1 := factor.symm
  have le : 2^p*q ≤ s :=
    Nat.le_of_mul_le_mul_left (by omega : 2^a*(2^p*q) ≤ 2^a*s) (Nat.two_pow_pos _)
  have low : 2 ≤ 2^p*q := calc
    2 = 2^1*1 := by decide
    _ ≤ 2^p*q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hp) qpos
  have path := CollatzRunDescent.iterate_odd_then_even_of_factor q p a s qpos
    (by omega)
  obtain ⟨t, h⟩ := least.smaller (2^p*q-1) (by omega) (by omega)
  obtain ⟨i, hi | hi⟩ := CollatzCoalescence.reaches_cycle_of_merge s (2^p*q-1)
    0 (p+a) path.symm ⟨t, Or.inl h⟩
  · exact least.avoids_one i hi
  · apply least.avoids_one (i+1)
    rw [CollatzRunDescent.iterate_add_steps, hi]
    decide

end CollatzCompanionExclusions
