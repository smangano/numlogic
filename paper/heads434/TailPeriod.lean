import TailPump
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose

/-!
# A polynomial threshold for deleting second-tape symbols

Reserve a prefix with a pump of length d ≤ q. Shorten the rest while
preserving the state, first-tape position and second-tape count modulo d.
This uses at most q³ distinct triples, even with independent heads.
-/

namespace SmallMachineRank.Tail
open SmallMachineRank.Heads

variable {q : ℕ} {D : Reader q} {s t : Fin q}
variable {x : List Bool} {b v d : ℕ}

private abbrev run (n : ℕ) := List.replicate n true

/-- Splice two cuts having the same triple. The cuts may be selected
independently since only the state and unread tapes enter the suffix. -/
private theorem shorten (p : Path D s x (run b) v t) (short : x.length < q)
    (hd : 0 < d) (dq : d ≤ q) (long : q^3 ≤ b) :
    ∃ c r, c < b ∧ c ≡ b [MOD d] ∧ Path D s x (run c) r t := by
  have cuts (j : Fin (b+1)) : ∃ (u i : Fin q) (l r : ℕ),
      Path D s (x.take i.val) (run j.val) l u ∧
      Path D u (x.drop i.val) (run (b-j.val)) r t := by
    obtain ⟨u,y,z,l,r,eq,_,left,right⟩ := split_output p
      (y₁ := run j.val) (y₂ := run (b-j.val))
      (by dsimp [run]; rw [← List.replicate_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)])
    rw [eq, List.length_append] at short
    refine ⟨u,⟨y.length,by omega⟩,l,r,?_⟩
    change Path D s (x.take y.length) _ l u ∧ Path D u (x.drop y.length) _ r t
    rw [eq, List.take_left, List.drop_append_length]
    exact ⟨left,right⟩
  choose u i l r paths using cuts
  let key : Fin (b+1) → Fin q × Fin q × Fin d :=
    fun j => (u j, i j, ⟨j.val % d, Nat.mod_lt _ hd⟩)
  have count : Fintype.card (Fin q × Fin q × Fin d) < Fintype.card (Fin (b+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have bound := Nat.mul_le_mul_left q (Nat.mul_le_mul_left q dq)
    rw [show q*(q*q) = q^3 by simp [pow_succ, Nat.mul_assoc]] at bound
    omega
  obtain ⟨j,k,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key count
  have hit : ∃ j k : Fin (b+1), j.val < k.val ∧ key j = key k := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | lt
    · exact ⟨j,k,lt,eq⟩
    · exact ⟨k,j,lt,eq.symm⟩
  obtain ⟨j,k,lt,same⟩ := hit
  have su : u j = u k := congrArg Prod.fst same
  have si : i j = i k := congrArg (fun p => p.2.1) same
  have residue : j.val ≡ k.val [MOD d] := congrArg (fun p : Fin q × Fin q × Fin d => p.2.2.val) same
  have left := (paths j).1
  rw [su, si] at left
  have both := Heads.append left (paths k).2
  rw [List.take_append_drop] at both
  refine ⟨j.val + (b-k.val), l j+r k, by omega, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] using
      residue.add_right (b-k.val)
  · rw [run, List.replicate_add]
    exact both

private theorem compress (p : Path D s x (run b) v t) (short : x.length < q)
    (hd : 0 < d) (dq : d ≤ q) :
    ∃ c r, c < q^3 ∧ c ≡ b [MOD d] ∧ Path D s x (run c) r t := by
  induction b using Nat.strong_induction_on generalizing v with
  | h b ih =>
    by_cases long : q^3 ≤ b
    · obtain ⟨a,w,lt,res,path⟩ := shorten p short hd dq long
      obtain ⟨c,r,bound,eq,final⟩ := ih a lt path
      exact ⟨c,r,bound,eq.trans res,final⟩
    · exact ⟨b,v,by omega,Nat.ModEq.refl _,p⟩

/-- Reserve q² output digits for the pump and shrink the remaining
output below q³. The pump can then restore the exact requested length. -/
theorem uniform_period (D : Reader q) :
    ∀ (a e i : ℕ), q^2 + q^3 ≤ a → (∀ d, 0 < d → d ≤ q → d ∣ e) → i < q →
      ∀ (s t : Fin q) (v : ℕ),
        Path D s (List.replicate i true) (List.replicate (a+e) true) v t →
        ∃ r, Path D s (List.replicate i true) (List.replicate a true) r t := by
  intro a e i large div short s t v path
  obtain ⟨u,x,y,l,r,eq,_,left,right⟩ := split_output path
    (y₁ := run (q^2)) (y₂ := run (a+e-q^2))
    (by dsimp [run]; rw [← List.replicate_add,Nat.add_sub_of_le (by omega)])
  have len := congrArg List.length eq
  rw [List.length_replicate,List.length_append] at len
  have big : q*(x.length+1) ≤ q^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left q (by omega)
  obtain ⟨d,hd,dq,pump⟩ := small_pump big left
  obtain ⟨c,w,bound,res,last⟩ := compress right (by omega) hd dq
  have zero : e ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (div d hd dq)
  have exactlen : q^2 + c ≡ a [MOD d] := by
    have h := (res.add_left (q^2)).trans
      (show q^2+(a+e-q^2) ≡ a [MOD d] by
        rw [Nat.add_sub_of_le (by omega)]
        simpa using zero.add_left a)
    exact h
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : q^2+c ≤ a)).mp exactlen
  obtain ⟨_,grown⟩ := pump k
  have both := Heads.append grown last
  rw [← eq, run, ← List.replicate_add, Nat.mul_comm k d,
    show q^2+d*k+c = a by omega] at both
  exact ⟨_,both⟩

end SmallMachineRank.Tail
