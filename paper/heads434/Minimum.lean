import ScoreBridge
import CollatzProof.Arctic.CoreHelp
import CollatzProof.Arctic.CoreU
import CollatzProof.Arctic.RateUpper

/-!
# A minimum visible rate compatible with the bounded domain

Minimize over occurrences of the complete marker in words of G,
allowing *any* following suffix. The visible rates range over a finite
set, even when G or the set of possible suffixes is infinite. A support
match just before the idempotent marker therefore suffices to reproduce
both the rate and membership in G. The other end of the comparison
needs only some occurrence of the complete marker.
-/

namespace SmallMachineRank.Heads

open SmallMachineU.EnvelopeLower Collatz.Arctic Collatz.Arctic.MinIdeal

private lemma digit_tail (n : ℕ) : IsDigits (binTail n) := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  split <;> simp

private lemma recover_digits {w : Word} (hw : IsDigits w) :
    (w.map Collatz.Arctic.toBool).map ofBool = w := by
  rw [List.map_map]
  apply (List.map_congr_left _).trans (List.map_id _)
  intro a ha
  rcases hw a ha with rfl | rfl <;> rfl

/-- Any digit marker can be placed below the suppressed leading digit.
We request an extra bit to keep the entire marker in the tail. -/
theorem factors_binTail {G : ℕ → Prop} (pos : ∀ x, G x → 0 < x)
    (factors : ∀ w : Bin, ∃ x, G x ∧ w <:+: bits x)
    (m : Word) (digits : IsDigits m) :
    ∃ x, G x ∧ m <:+: binTail x := by
  obtain ⟨x,hx,part⟩ := factors (false :: m.map Collatz.Arctic.toBool).reverse
  have mem : false :: m.map Collatz.Arctic.toBool <:+:
      true :: (binTail x).map Collatz.Arctic.toBool := by
    simpa [bits_binTail (pos x hx)] using part.reverse
  obtain ⟨l,r,eq⟩ := mem
  cases l with
  | nil => simp at eq
  | cons b l =>
    have parts := (List.cons.inj eq).2
    change (l ++ (false :: m.map Collatz.Arctic.toBool)) ++ r = (binTail x).map Collatz.Arctic.toBool at parts
    have he := congrArg (List.map ofBool) parts
    simp only [List.map_append,List.map_cons,recover_digits digits,recover_digits (digit_tail x)] at he
    refine ⟨x,hx,l.map ofBool ++ [ofBool false],r.map ofBool,?_⟩
    simpa only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using he

variable {D : ℕ} {E : BRel (Fin D)}

/-- Arbitrarily varying the suffix and the set of hit classes gives
only finitely many rates. Each is the supremum of a subset of the
finite range of the class-rate map. -/
theorem finite_rates (hE : E * E = E) (A : Interp D) (c : Fin D → Arc) :
    {a : ℝ | ∃ z I, a = alphaZ hE A c z I}.Finite := by
  have : Finite (Cls E hE) := inferInstanceAs (Finite (Quotient (clsSetoid hE)))
  refine ((Set.finite_range (classRate hE A)).powerset.image sSup).subset ?_
  rintro a ⟨z,I,rfl⟩
  refine ⟨visibleRates hE A c z I,?_,rfl⟩
  rintro r ⟨j,_,_,_,_,_,rfl⟩
  exact ⟨j,rfl⟩

private lemma support_suffix (A : Interp D) (u : Fin D → Arc) (p p' z : Word)
    (h : suppF (vecAfter u A p) = suppF (vecAfter u A p')) :
    suppF (vecAfter u A (p ++ z)) = suppF (vecAfter u A (p' ++ z)) := by
  apply Finset.coe_injective
  rw [coe_suppF,coe_suppF,vecAfter_append,vecAfter_append,suppV_vecAfter (vecAfter u A p),
    suppV_vecAfter (vecAfter u A p'),← coe_suppF,← coe_suppF,h]

/-- The minimizing header reaches a recurrent support. Steering a
source to the same support after the aligning word preserves the
minimum, even when the earlier supports are different. -/
theorem minimum_rate (G : ℕ → Prop) (A : Interp D) (u c : Fin D → Arc)
    (pos : ∀ x, G x → 0 < x)
    (factors : ∀ w : Bin, ∃ x, G x ∧ w <:+: bits x)
    (same : ∀ x y, 0 < x → 0 < y →
      suppF (vecAfter u A (binTail x)) = suppF (vecAfter u A (binTail y)) → (G x ↔ G y))
    (hE : E * E = E) (us : Word) (hus : IsDigits us) (wstar w₀ : List Bool)
    (absorb : ∀ q, Dfa.Recurrent (supDelta A) (Dfa.run (supDelta A) q w₀)) :
    ∃ (α : ℝ) (X : Finset (Fin D)) (τ : ℕ) (z : Word), 0 ≤ α ∧ 1 ≤ τ ∧ IsDigits z ∧
      Dfa.run (supDelta A) (suppF u) ((binTail τ).map Collatz.Arctic.toBool) = X ∧
      Dfa.Recurrent (supDelta A) X ∧
      (∀ (x : ℕ) (pre : Word), 0 < x → binTail x = pre ++ us ++ z →
        suppF (vecAfter u A pre) = Dfa.run (supDelta A) X wstar →
        G x ∧ α = alphaZ hE A c z (hitSet hE (suppV (vecAfter u A pre)))) ∧
      (∀ (x : ℕ) (pre y z : Word), 0 < x → G x → binTail x = pre ++ y ++ us ++ z →
        (w₀.map ofBool ++ wstar.map ofBool) <:+ y →
        α ≤ alphaZ hE A c z (cfgOf A hE y (suppF (vecAfter u A pre)))) := by
  let mark := w₀.map ofBool ++ wstar.map ofBool
  let candidates : Set ℝ := {a | ∃ x b z, G x ∧ binTail x = b ++ mark ++ us ++ z ∧
    a = alphaZ hE A c z (hitSet hE (suppV (vecAfter u A (b ++ mark))))}
  have finite : candidates.Finite := by
    apply (finite_rates hE A c).subset
    rintro a ⟨_,_,_,_,_,e⟩
    exact ⟨_,_,e⟩
  have mark_digits : IsDigits mark :=
    isDigits_append (isDigits_ofBool w₀) (isDigits_ofBool wstar)
  have inhabited : candidates.Nonempty := by
    obtain ⟨x,hx,b,z,eq⟩ := factors_binTail pos factors (mark ++ us)
      (isDigits_append mark_digits hus)
    refine ⟨_,x,b,z,hx,?_,rfl⟩
    simpa only [List.append_assoc] using eq.symm
  obtain ⟨α,⟨x,b,z,hx,shape,minimal⟩,le⟩ := Set.exists_min_image candidates id finite inhabited
  have hd := digit_tail x
  rw [shape] at hd
  have bz : IsDigits z := fun a ha => hd a (by simp [ha])
  have bb : IsDigits b := fun a ha => hd a (by simp [ha])
  let head := b.map Collatz.Arctic.toBool ++ w₀
  let X := Dfa.run (supDelta A) (suppF u) head
  let τ := 2 ^ head.length + valMSB (head.map ofBool)
  have hit : suppF (vecAfter u A (b ++ mark)) = Dfa.run (supDelta A) X wstar := by
    rw [suppF_vecAfter_run u A _ (isDigits_append bb mark_digits)]
    simp only [X,head,mark,List.map_append,map_toBool_ofBool,Dfa.run_append]
  refine ⟨α,X,τ,z,?_,?_,bz,?_,?_,?_,?_⟩
  · rw [minimal]
    apply Real.sSup_nonneg
    rintro a ⟨_,_,_,_,_,_,rfl⟩
    exact rate_nonneg _ _
  · unfold τ
    exact le_add_right Nat.one_le_two_pow
  · rw [show binTail τ = _ from binTail_tau head, map_toBool_ofBool]
  · unfold X head
    rw [Dfa.run_append]
    exact absorb _
  · intro n pre hn hpre hmatch
    have equal := hit.trans hmatch.symm
    constructor
    · apply (same x n (pos x hx) hn _).mp hx
      rw [shape,hpre]
      exact support_suffix A u _ _ _ (support_suffix A u _ _ _ equal)
    · rw [minimal,← coe_suppF,← coe_suppF,equal]
  · intro n pre y z' _ hn hs part
    obtain ⟨before,hbefore⟩ := part
    rw [← hitSet_vecAfter_eq_cfgOf]
    apply le
    refine ⟨n,pre ++ before,z',hn,?_,?_⟩
    · rw [hs,← hbefore,← List.append_assoc pre before]
    · rw [← hbefore,← List.append_assoc pre before]
      rfl

end SmallMachineRank.Heads
