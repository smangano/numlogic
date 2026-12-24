import SmallMachineDiagonalCheck

/-!
# Soundness of the diagonal certificate

Induct on the remaining input cells at an arbitrary checked vertex. The
two sweeps consume exactly one cell each. The right boundary inserts a
single extra output cell, which the terminal inequality also prices.
The proof does not assume that the generated graph is complete or that
the generator found optimal credits.
-/
namespace SmallMachineDiagonal
open SmallMachineSlow

theorem language_all (q : Cell) (h : Nat) (ys : List Cell) : language 0 q h ys := by
  induction ys generalizing h with
  | nil => trivial
  | cons y ys ih => exact ⟨rfl, ih _⟩

namespace Cert
variable {C : Cert}

/-- The language only reads the last two history digits, even when
the price reads all four. -/
private theorem lang_cons (ok : C.Valid) (a h : Nat) (y : Cell) (ys : List Cell) :
    language a C.q (h%64) (y::ys) ↔
    allows a C.q h y = true ∧ language a C.q (push C.span C.q h y % 64) ys := by
  have e : push 8 C.q (h%64) y = push C.span C.q h y % 64 := by
    simp only [push, skip, Nat.mod_mod]
    split
    · rfl
    · rcases ok.span with es | es <;> rw [es] <;> omega
  rw [language, e]
  simp only [allows, skip, Nat.mod_mod]

/-- If no earlier cell has been charged, we still remove the leading
quiet cells of this suffix. Otherwise they count in full. -/
private def lengthCost (C : Cert) (h : Nat) (ys : List Cell) : Int :=
  (C.scale * (if h % 64 = 0 then (trim C.q ys).length else ys.length) : Nat)

private theorem length_cons (C : Cert) (h : Nat) (y : Cell) (ys : List Cell) :
    C.lengthCost h (y::ys) = C.units h y + C.lengthCost (push C.span C.q h y) ys := by
  by_cases e : skip C.q h y = true
  · have ep := e
    simp only [skip, Bool.and_eq_true, beq_iff_eq] at ep
    simp [units, lengthCost, push, skip, ep.1, trim, ep.2]
  · have active : push C.span C.q h y % 64 ≠ 0 := by
      rw [push, if_neg e]
      omega
    have count : (if h % 64 = 0 then (trim C.q (y::ys)).length else (y::ys).length) =
        ys.length + 1 := by
      split
      · have hy : y ≠ C.q := by intro hy; exact e (by simp [skip, *])
        simp [trim, hy]
      · rfl
    rw [lengthCost, count, units, if_neg e, lengthCost, if_neg active, Nat.mul_succ]
    omega

private theorem checks (ok : C.Valid) (i : Nat) (hi : i < C.size) :
    C.stop i = true ∧ ∀ y, C.edge i y = true := by
  have h := ok.rows i hi
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,j⟩ := h
  refine ⟨a, fun y => ?_⟩
  have cases6 : ∀ z : Cell, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  rcases cases6 y with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private def output (C : Cert) (v : Cut) (ys : List Cell) :=
  sweep C.c (!C.p) v.d (sweep C.c C.p v.b ys)

private theorem output_end (C : Cert) (v : Cut) :
    C.output v [] = [v.last C.c C.p] := by
  cases e : C.p <;> simp [output, sweep, e, Cut.last]

private theorem output_cons (C : Cert) (v : Cut) (y : Cell) (ys : List Cell) :
    C.output v (y::ys) = v.second C.c y :: C.output (C.move v y) ys := rfl

private theorem suffix (ok : C.Valid) (ys : List Cell) (i : Nat) (hi : i < C.size)
    (v : Cut) (hv : C.cut i = v) (good : language C.src C.q (v.h%64) ys) :
    language C.dst C.q (v.k%64) (C.output v ys) ∧
    C.credit i + C.price v.k (C.output v ys) ≤ C.price v.h ys ∧
    C.lengthCost v.h ys ≤ C.reserve v.h + C.price v.h ys := by
  induction ys generalizing i v with
  | nil =>
    have h := (checks ok i hi).1
    simp only [stop, hv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [output_end, lang_cons ok, price, price, price]
    exact ⟨⟨h.1.1, trivial⟩, by rw [← Int.add_assoc]; exact h.1.2,
      by simpa [lengthCost, trim] using h.2⟩
  | cons y ys ih =>
    rw [lang_cons ok] at good
    have h := (checks ok i hi).2 y
    simp only [edge, hv, good.1, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha,hj⟩,hm⟩,hc⟩,hl⟩ := h
    obtain ⟨out,ineq,len⟩ := ih _ hj (C.move v y) hm good.2
    rw [output_cons, lang_cons ok, price, price, length_cons]
    refine ⟨⟨ha,out⟩, ?_, ?_⟩
    · simp only [move] at ineq ⊢
      omega
    · simp only [move] at len
      omega

/-- Each checked table proves a language inclusion, a price comparison
and the scaled length estimate, simultaneously for every word. -/
theorem Valid.sound (ok : C.Valid) (ys : List Cell) (good : language C.src C.q 0 ys) :
    language C.dst C.q 0 (double C.c C.p ys) ∧
    C.price 0 (double C.c C.p ys) ≤ C.price 0 ys ∧
    ((C.scale * (trim C.q ys).length : Nat) : Int) ≤ C.price 0 ys + (512*C.scale : Nat) := by
  obtain ⟨a,b,d⟩ := suffix ok ys 0 ok.size _ ok.cut good
  rw [ok.credit, Int.zero_add] at b
  refine ⟨a,b,?_⟩
  change C.lengthCost 0 ys ≤ C.reserve 0 + C.price 0 ys at d
  simp only [lengthCost, Nat.zero_mod, if_true, reserve, beq_self_eq_true] at d
  omega

end Cert
end SmallMachineDiagonal
