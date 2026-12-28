import SmallMachine1494Symbolic
import SmallMachineCopyRaw

/-!
# Repeating a genuine label block on 1494

The common-label and pumping steps from notes/1494-repeated-lifts.md.
These concern genuine paths. A symbolic certificate need not restrict
its accepted words to genuine paths, so the pumping step alone does
not exclude such certificates.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Lift SmallMachine1494Free

variable {x y z t : Nat} {u v w : List Tag}

/-- In a fixed word each tag specifies the branch as well as the parity. -/
theorem Path.unique (p : Path x w z) (q : Path x w t) : z = t := by
  induction w generalizing x with
  | nil => rw [Path] at p q; exact p.symm.trans q
  | cons a w ih =>
    rw [Path] at p q
    exact ih p.2 q.2

theorem Path.append_iff : Path x (u ++ v) z ↔ ∃ y, Path x u y ∧ Path y v z := by
  induction u generalizing x with
  | nil => simp [Path]
  | cons a u ih =>
    rw [List.cons_append, Path, ih]
    constructor
    · rintro ⟨h,y,left,right⟩
      exact ⟨y, by rw [Path]; exact ⟨h,left⟩, right⟩
    · rintro ⟨y,left,right⟩
      rw [Path] at left
      exact ⟨left.1, y, left.2, right⟩

/-- Every common next label recovers one low bit of the two starting
rows. After that bit the same scanner state acts on both quotients. -/
theorem Path.common_labels (p : Path x w z) (q : Path y w t) :
    x % 2^w.length = y % 2^w.length := by
  induction w generalizing x y with
  | nil => simp [Nat.mod_one]
  | cons a w ih =>
    rw [Path] at p q
    have lo := p.1.trans q.1.symm
    have hi := ih p.2 q.2
    rw [g_eq, g_eq _ y, lo] at hi
    have top := (SmallMachineCopyRaw.scan_prefix _ _ _ _).mp hi
    rw [List.length_cons, Nat.pow_succ']
    have e := Nat.div_add_mod (x % (2 * 2^w.length)) 2
    have f := Nat.div_add_mod (y % (2 * 2^w.length)) 2
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, top,
      show x%2 = y%2 from congrArg Fin.val lo] at e
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at f
    exact e.symm.trans f

/-- Arbitrarily many common labels imply equal starting rows. -/
theorem same_start (h : ∀ b : Nat, ∃ w : List Tag, b ≤ w.length ∧
    ∃ z t, Path x w z ∧ Path y w t) : x = y := by
  obtain ⟨a, len, _, _, p, q⟩ := h (x+y)
  have big : x+y < 2^a.length := Nat.lt_of_le_of_lt len Nat.lt_two_pow_self
  have eq := p.common_labels q
  rwa [Nat.mod_eq_of_lt (show x < 2^a.length by omega),
    Nat.mod_eq_of_lt (show y < 2^a.length by omega)] at eq

private theorem copies_length (n : Nat) :
    (List.replicate n u).flatten.length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
      Nat.succ_mul, Nat.add_comm]

/-- If a fixed label block can be repeated arbitrarily many times from
one integer, one copy already returns to that integer. -/
theorem repeat_return (many : ∀ b : Nat, ∃ k ≥ b, ∃ z, Path x (List.replicate k u).flatten z) :
    Path x u x := by
  by_cases empty : u = []
  · rw [empty, Path]
  obtain ⟨k, hk, _, long⟩ := many 1
  cases k with
  | zero => omega
  | succ k =>
    rw [List.replicate_succ, List.flatten_cons, Path.append_iff] at long
    obtain ⟨y, first, _⟩ := long
    suffices eq : x = y from eq ▸ first
    apply same_start
    intro b
    obtain ⟨n, hn, z, h⟩ := many (b+1)
    cases n with
    | zero => omega
    | succ n =>
      have left := h
      rw [List.replicate_succ', List.flatten_append, Path.append_iff] at left
      obtain ⟨a, pref, _⟩ := left
      rw [List.replicate_succ, List.flatten_cons, Path.append_iff] at h
      obtain ⟨d, head, tail⟩ := h
      have eq := first.unique head
      subst d
      refine ⟨(List.replicate n u).flatten, ?_, a, z, pref, tail⟩
      rw [copies_length]
      exact Nat.le_trans (Nat.le_of_succ_le_succ hn)
        (Nat.le_mul_of_pos_right n (List.length_pos_iff.mpr empty))

end SmallMachine1494Symbolic
