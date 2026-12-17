import SmallMachineRankOnes
import SmallMachineRankShift

/-!
# Extending a comparison on both tracks at once

The same run of q ones can occur at the same place in every word of an
orbit segment. Repeating it by a multiple of lcm(1,...,q) preserves all
pair decisions, regardless of the states entering the run. For a lifted
negative orbit we can also perform the insertion arithmetically, so the
new words are still successive terms of a genuine Collatz orbit.
-/
namespace SmallMachineRank.Low
open SmallMachineRegular SmallMachineU.EnvelopeLower SmallMachineFiveArithmetic

def period : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (period n) (n+1)

theorem period_pos (q : Nat) : 0 < period q := by
  induction q with
  | zero => exact Nat.one_pos
  | succ q ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem divides_period {d q : Nat} (hd : 0 < d) (le : d ≤ q) : d ∣ period q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [period]
    by_cases h : d = q+1
    · rw [h]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

/-- Every initial state uses the same extension length. -/
private theorem after_ones {q : Nat} (D : DFA Bool q) (s : Fin q) (j : Nat) :
    scan D s (List.replicate (q+period q*j) true) (List.replicate (q+period q*j) true) =
      scan D s (List.replicate q true) (List.replicate q true) := by
  let f := fun i => scan D s (List.replicate i true) (List.replicate i true)
  let g := fun v => D.step v (some true) (some true)
  have step (i : Nat) : f (i+1) = g (f i) := by
    unfold f g
    rw [List.replicate_succ',scan_append _ _ _ _ _ _ rfl]
    rfl
  obtain ⟨a,lt,e⟩ := unary_loop f g step
  have move (n : Nat) : f (q+n) = f (a+n) := by
    induction n with
    | zero => exact e.symm
    | succ n ih => rw [← Nat.add_assoc,← Nat.add_assoc,step,step,ih]
  have cycle (n : Nat) : f (q+(q-a)*n) = f q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [move,Nat.mul_succ,show a+((q-a)*n+(q-a)) = q+(q-a)*n by omega,ih]
  obtain ⟨l,h⟩ := Nat.dvd_trans (divides_period (d:=q-a) (q:=q) (by omega) (by omega))
    (Nat.dvd_mul_right (period q) j)
  exact h.symm ▸ cycle l

private theorem orbit_block {H c V Q q : Nat} (hH : 0 < H) (hc : 0 < c)
    (hq : 0 < q) (cap : c + q ≤ Q) (lo : 5*Q ≤ V)
    (t : Nat) (ht : t ≤ 2*Q) :
    ∃ u w : List Bool, u.length = c + 2*Q ∧ ∀ j : Nat,
      bits (Nat.repeat (rule false) t (H*2^(V+j)-c)) =
        (u ++ List.replicate (q+j) true) ++ w := by
  have small : mag c t ≤ 2^(c+2*Q) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (mag_bound _ _) (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨u,w,l,e⟩ := expandable_ones
    (Nat.mul_pos (Nat.pow_pos (n:=odds c t) (by decide : 0 < 3)) hH)
    (mag_pos hc t) small hq (v:=V-t) (by omega)
  refine ⟨u,w,l,fun j => ?_⟩
  have tiny : c < 2^(V+j) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [lift_shadow hH hc tiny (by omega : t ≤ V+j),
      show V+j-t = V-t+j by omega,e]

/-- A single padded orbit contains the entire old comparison table, at
the same times, with all widths increased by the requested multiple. -/
theorem repeat_table {q H c V Q : Nat} {R : Rel} (D : DFA Bool q)
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (hH : 0 < H) (hc : 0 < c) (cap : c + q ≤ Q) (lo : 5*Q ≤ V) (j : Nat) :
    let f := fun a t => Nat.repeat (rule false) t (H*2^(V+a)-c)
    let p := period q*j
    (∀ t, t ≤ 2*Q → width (f p t) = width (f 0 t) + p) ∧
    (∀ t u, t ≤ 2*Q → u ≤ 2*Q → (R (f p t) (f p u) ↔ R (f 0 t) (f 0 u))) := by
  intro f p
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) D.init.isLt
  have block := orbit_block hH hc hq cap lo
  have pos (a t : Nat) (ht : t ≤ 2*Q) : 0 < f a t := by
    obtain ⟨u,w,_,e⟩ := block t ht
    apply width_pos.mp
    unfold f
    rw [← bits_length,e,List.length_append,List.length_append,List.length_replicate]
    omega
  constructor
  · intro t ht
    obtain ⟨u,w,_,e⟩ := block t ht
    unfold f
    rw [← bits_length,← bits_length,e,e]
    simp only [List.length_append,List.length_replicate]
    omega
  intro t v ht hv
  obtain ⟨u,w,lu,eu⟩ := block t ht
  obtain ⟨a,b,la,ea⟩ := block v hv
  rw [← ok _ _ (pos p t ht) (pos p v hv),← ok _ _ (pos 0 t ht) (pos 0 v hv)]
  have expand (i : Nat) : scan D D.init (bits (f i t)) (bits (f i v)) =
      scan D (scan D (scan D D.init u a) (List.replicate (q+i) true)
        (List.replicate (q+i) true)) w b := by
    unfold f
    rw [eu,ea,scan_append _ _ _ _ _ _ (by simp [lu,la]),
      scan_append _ _ _ _ _ _ (by omega)]
  unfold DFA.Accepts
  rw [expand,expand,after_ones D _ j]
  rfl

end SmallMachineRank.Low
