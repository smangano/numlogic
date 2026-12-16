import SmallMachineRankCore

/-!
# Finite-state comparisons by reading a pair of integers

A run reads the low bits first, through the longer of the two words.
Shorter words present zeros for the remaining columns. The compiled
synchronous DFA reads canonical words and replaces missing bits by zero.
-/
namespace SmallMachineRank
open SmallMachineRegular SmallMachineU.EnvelopeLower

def Bounded (S : Type) : Prop :=
  ∃ n, ∃ enc : S → Fin n, Function.Injective enc

namespace Bounded
variable {A B : Type}

theorem of_inj (b : Bounded B) (f : A → B) (hf : Function.Injective f) : Bounded A := by
  obtain ⟨n,g,hg⟩ := b
  exact ⟨n,fun x => g (f x),fun _ _ h => hf (hg h)⟩

theorem fin (n : Nat) : Bounded (Fin n) :=
  ⟨n,id,fun _ _ h => h⟩

theorem bool : Bounded Bool := by
  refine ⟨2,fun b => if b then 1 else 0,?_⟩
  intro x y
  cases x <;> cases y <;> decide

theorem ordering : Bounded Ordering := by
  let f : Ordering → Fin 3 := fun o => match o with
    | .lt => 0
    | .eq => 1
    | .gt => 2
  refine ⟨3,f,?_⟩
  intro x y
  cases x <;> cases y <;> decide

private theorem pair_bound {n m : Nat} (i : Fin n) (j : Fin m) :
    i.val*m + j.val < n*m := by
  have := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at this
  omega

theorem prod (a : Bounded A) (b : Bounded B) : Bounded (A × B) := by
  obtain ⟨n,f,hf⟩ := a
  obtain ⟨m,g,hg⟩ := b
  let join (x : A × B) : Fin (n*m) :=
    ⟨(f x.1).val*m + (g x.2).val,pair_bound _ _⟩
  have le (x y : A × B) (e : join x = join y) : (f x.1).val ≤ (f y.1).val := by
    apply Nat.le_of_not_gt
    intro lt
    have h := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at h
    have eq := congrArg Fin.val e
    dsimp only [join] at eq
    omega
  refine ⟨n*m,join,?_⟩
  intro x y e
  have eq := Nat.le_antisymm (le x y e) (le y x e.symm)
  have second := congrArg Fin.val e
  dsimp only [join] at second
  rw [eq] at second
  exact Prod.ext (hf (Fin.ext eq)) (hg (Fin.ext (Nat.add_left_cancel second)))

end Bounded

def run {S : Type} (step : S → Bool → Bool → S) (start : S) (x y : Nat) : Nat → S
  | 0 => start
  | n+1 => step (run step start x y n) (x.testBit n) (y.testBit n)

private theorem column (x i : Nat) (hx : 0 < x) :
    ((bits x).drop i).head?.getD false = x.testBit i := by
  by_cases h : i < width x
  · rw [List.head?_drop,List.getElem?_eq_getElem (by rw [bits_length]; exact h)]
    unfold bits
    rw [List.getElem_ofFn]
    rfl
  have w := width_pos.mpr hx
  rw [List.drop_eq_nil_of_le (by rw [bits_length]; omega),
    (SmallMachineU.top x (width x - 1) (by omega)).2 i (by omega)]
  rfl

private theorem scan_next {q : Nat} (D : DFA Bool q) (s : Fin q) (u v : List Bool)
    (someBit : 0 < u.length + v.length) :
    scan D s u v = scan D (D.step s u.head? v.head?) u.tail v.tail := by
  cases u with
  | nil =>
    cases v with
    | nil => contradiction
    | cons => rfl
  | cons b u =>
    cases v with
    | nil => cases u <;> rfl
    | cons => rfl

/-- Realize a finite-control bit scan by the same DFA model used
in the lower bound. No extra sentinel or end-of-input step is needed. -/
theorem regular_run {S : Type} (step : S → Bool → Bool → S) (start : S)
    (accept : S → Prop) (finite : Bounded S) (R : Rel)
    (h : ∀ x y, 0 < x → 0 < y →
      (accept (run step start x y (max (width x) (width y))) ↔ R x y)) :
    Regular R := by
  classical
  obtain ⟨n,enc,inj⟩ := finite
  let dec (i : Fin n) := if p : ∃ s, enc s = i then Classical.choose p else start
  have undo (s : S) : dec (enc s) = s := by
    have p : ∃ t, enc t = enc s := ⟨s,rfl⟩
    unfold dec
    rw [dif_pos p]
    exact inj (Classical.choose_spec p)
  let D : DFA Bool n := {
    init := enc start
    step := fun i a b => enc (step (dec i) (a.getD false) (b.getD false))
    final := fun i => accept (dec i) }
  refine ⟨n,D,?_⟩
  intro x y hx hy
  let N := max (width x) (width y)
  have loop (i : Nat) (bound : i ≤ N) :
      scan D D.init (bits x) (bits y) =
        scan D (enc (run step start x y i)) ((bits x).drop i) ((bits y).drop i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have next : 0 < ((bits x).drop i).length + ((bits y).drop i).length := by
        rw [List.length_drop,List.length_drop,bits_length,bits_length]
        unfold N at bound
        omega
      rw [ih (by omega),scan_next D _ _ _ next,List.tail_drop,List.tail_drop]
      change scan D (enc (step (dec (enc (run step start x y i)))
        (((bits x).drop i).head?.getD false) (((bits y).drop i).head?.getD false))) _ _ = _
      rw [undo,column x i hx,column y i hy,run]
  have final := loop N (Nat.le_refl _)
  rw [List.drop_eq_nil_of_le (by rw [bits_length]; exact Nat.le_max_left _ _),
      List.drop_eq_nil_of_le (by rw [bits_length]; exact Nat.le_max_right _ _)] at final
  rw [DFA.Accepts,final]
  change accept (dec (enc (run step start x y N))) ↔ R x y
  rw [undo]
  exact h x y hx hy

end SmallMachineRank
