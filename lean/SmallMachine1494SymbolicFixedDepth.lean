import SmallMachine1494SymbolicDeterminism

/-!
# A finite palette at every fixed lift depth

This is the standard subset construction used in symbolic_lifts.image,
without minimization. For each prefix keep all possible states of the
preceding reader paired with the bit at the current cut. The resulting
bound is uniform in word length, but depends on the lift depth.
-/

namespace SmallMachine1494Symbolic
open SmallMachineSlow SmallMachine1494Lift

/-- A raw subset bound, counting even unreachable states. -/
def fixedPalette : Nat → Nat
  | 0 => 1
  | d+1 => 2^(2*fixedPalette d)

namespace FixedDepth

private theorem binary (n : Nat) :
    ∃ f : (Fin n → Prop) → Fin (2^n), Function.Injective f := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨0, by decide⟩, ?_⟩
    intro p q _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨code, inj⟩ := ih
    let tail (p : Fin (n+1) → Prop) (i : Fin n) := p i.succ
    let f (p : Fin (n+1) → Prop) : Fin (2^(n+1)) :=
      ⟨2*(code (tail p)).val + if p 0 then 1 else 0, by
        rw [Nat.pow_succ']
        split <;> omega⟩
    refine ⟨f, ?_⟩
    intro p q eq
    have e := congrArg Fin.val eq
    simp only [f] at e
    have same : tail p = tail q := by
      apply inj
      apply Fin.ext
      split at e <;> split at e <;> omega
    funext i
    cases i using Fin.cases with
    | zero =>
      apply propext
      split at e <;> split at e <;> first | omega | simp_all
    | succ j => exact congrFun same j

variable {S : Type} {n : Nat}

private theorem subset_code (idx : S → Fin n) (inj : Function.Injective idx) :
    ∃ f : (S → Bit → Prop) → Fin (2^(2*n)), Function.Injective f := by
  let site (s : S) (b : Bit) : Fin (2*n) := ⟨2*(idx s).val + b.val, by omega⟩
  let repr (p : S → Bit → Prop) (i : Fin (2*n)) := ∃ s b, site s b = i ∧ p s b
  have read (p : S → Bit → Prop) (s : S) (b : Bit) : repr p (site s b) ↔ p s b := by
    constructor
    · rintro ⟨t,a,e,h⟩
      have eq := congrArg Fin.val e
      simp only [site] at eq
      have et : t = s := inj (Fin.ext (by omega))
      have ea : a = b := Fin.ext (by omega)
      rwa [← et, ← ea]
    · exact fun h => ⟨s,b,rfl,h⟩
  obtain ⟨code, unique⟩ := binary (2*n)
  refine ⟨fun p => code (repr p), ?_⟩
  intro p q eq
  have same : repr p = repr q := unique eq
  funext s b
  exact propext ((read p s b).symm.trans (same ▸ read q s b))

private def update (step : S → Tag → S) (p : S → Bit → Prop) (a : Tag) (y : S) (b : Bit) :=
  ∃ x t, p x (parity t) ∧ projectTag t b = a ∧ step x t = y

private theorem run (step : S → Tag → S) (final : S → Prop)
    (p : S → Bit → Prop) (w : List Tag) :
    (∃ y b, w.foldl (update step) p y b ∧ final y) ↔
      ∃ v r x, project v r = w ∧ p x (initial v r) ∧ final (v.foldl step x) := by
  induction w generalizing p with
  | nil =>
    constructor
    · rintro ⟨y,b,h,ok⟩
      exact ⟨[],b,y,rfl,h,ok⟩
    · rintro ⟨v,r,x,eq,h,ok⟩
      cases v with
      | nil => exact ⟨x,r,h,ok⟩
      | cons => contradiction
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨v,r,y,eq,⟨x,t,h,tag,rfl⟩,ok⟩
      exact ⟨t :: v, r, x, by rw [project, tag, eq], h, ok⟩
    · rintro ⟨v,r,x,eq,h,ok⟩
      cases v with
      | nil => contradiction
      | cons t ts =>
        rw [project, List.cons.injEq] at eq
        exact ⟨ts,r,step x t,eq.2,⟨x,t,h,eq.1,rfl⟩,ok⟩

private theorem reader (d : Nat) :
    ∃ (S : Type) (start : S) (step : S → Tag → S) (final : S → Prop)
      (idx : S → Fin (fixedPalette d)), Function.Injective idx ∧
        ∀ w, LiftDepth d w ↔ final (w.foldl step start) := by
  induction d with
  | zero =>
    exact ⟨Unit, (), fun _ _ => (), fun _ => True, fun _ => ⟨0,by decide⟩,
      fun {_ _} _ => rfl, fun _ => Iff.rfl⟩
  | succ d ih =>
    obtain ⟨S, start, step, final, idx, inj, lang⟩ := ih
    obtain ⟨code, unique⟩ := subset_code idx inj
    refine ⟨S → Bit → Prop, fun x _ => x = start, update step,
      fun p => ∃ y b, p y b ∧ final y, code, unique, ?_⟩
    intro w
    dsimp only
    rw [LiftDepth, run]
    constructor
    · rintro ⟨v,r,eq,ok⟩
      exact ⟨v,r,start,eq,rfl,(lang v).mp ok⟩
    · rintro ⟨v,r,x,eq,rfl,ok⟩
      exact ⟨v,r,eq,(lang v).mpr ok⟩

end FixedDepth

/-- One color per reader state works for all words at the given depth. -/
theorem fixed_depth_colors (d : Nat) {w : List Tag} (h : LiftDepth d w) :
    DeterministicColors w d (fixedPalette d) := by
  obtain ⟨S, start, step, final, idx, inj, lang⟩ := FixedDepth.reader d
  let q (i : Nat) := (w.take i).foldl step start
  refine ⟨fun i => idx (q i), ?_, ?_⟩
  · intro i j hi hj same label
    have next (k : Nat) (hk : k < w.length) : q (k+1) = step (q k) w[k] := by
      unfold q
      rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
      rfl
    change idx (q (i+1)) = idx (q (j+1))
    rw [next i hi, next j hj, inj same, label]
  · intro i j _ _ same
    apply (lang _).mpr
    rw [List.foldl_append, show (w.take i).foldl step start = q j from inj same]
    unfold q
    rw [← List.foldl_append, List.take_append_drop]
    exact (lang _).mp h

/-- At fixed depth, increasing word length alone cannot force
arbitrarily large deterministic palettes. -/
theorem fixed_depth_bound (d : Nat) :
    ∃ r, ∀ w, LiftDepth d w → DeterministicColors w d r :=
  ⟨fixedPalette d, fun _ h => fixed_depth_colors d h⟩

end SmallMachine1494Symbolic
