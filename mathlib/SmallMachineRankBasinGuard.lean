import SmallMachineRankBasin
import SmallMachineRankWrapDensity
import SmallMachineRankOffset

/-!
# Applying the density theorem to a guarded comparator

The reader, the guard and the constants are chosen before the desired
width. The low offset reaches 1 under 3x−1 in bounded time. The high
word remains free to vary throughout its comparison type.
-/
namespace SmallMachineRank.Basin
open SmallMachineRegular SmallMachineRank.Low SmallMachineU.EnvelopeLower

variable {q : ℕ} (D : DFA Bool q)

/-- Every flank that can enclose arbitrary bits at bounded cost admits
an offset that reaches 1. No existence assumption on the basin remains. -/
theorem offset_meets_one {C : ℕ} (L : List Bool) (hw : Guard.Wraps D C L) (N : ℕ) :
    ∃ c t : ℕ, N < c ∧ Offset D L c ∧ mag c t = 1 := by
  obtain ⟨σ,f,step,init,accept,ok⟩ := offset_regular D L
  exact regular_meets_one step init accept ok (offset_density D L hw) N

/-- Bound the length, offset and hitting time uniformly, by taking
one witness for each eligible relation on the finite state set. -/
theorem bounded_offsets :
    ∃ B : ℕ, ∀ {C : ℕ} (L : List Bool), Guard.Wraps D C L →
    ∃ (d : List Bool) (c t : ℕ), Link D d = Link D L ∧
      d.length ≤ B ∧ 0 < c ∧ c ≤ B ∧ c < 2^d.length ∧
      c + value d = 2^d.length ∧ t ≤ B ∧ mag c t = 1 := by
  classical
  let P := fun (r : Fin q → Fin q → Prop) (b : ℕ) =>
    ∃ (d : List Bool) (c t : ℕ), Link D d = r ∧
      d.length ≤ b ∧ 0 < c ∧ c ≤ b ∧ c < 2^d.length ∧
      c + value d = 2^d.length ∧ t ≤ b ∧ mag c t = 1
  let bound (r : Fin q → Fin q → Prop) :=
    if h : ∃ b, P r b then Nat.find h else 0
  refine ⟨Finset.univ.sup bound,?_⟩
  intro C L hw
  have ex : ∃ b, P (Link D L) b := by
    obtain ⟨c,t,hc,⟨d,pos,eq,sum⟩,hit⟩ := offset_meets_one D L hw 0
    exact ⟨d.length+c+t,d,c,t,eq,by omega,hc,by omega,by omega,sum,by omega,hit⟩
  have witness : P (Link D L) (bound (Link D L)) := by
    rw [show bound (Link D L) = Nat.find ex by simp only [bound,dif_pos ex]]
    exact Nat.find_spec ex
  obtain ⟨d,c,t,eq,l,hc,b,lt,sum,ht,hit⟩ := witness
  have cap : bound (Link D L) ≤ Finset.univ.sup bound := Finset.le_sup (Finset.mem_univ _)
  exact ⟨d,c,t,eq,l.trans cap,hc,b.trans cap,lt,sum,ht.trans cap,hit⟩

/-- The seed construction of Sections 2 and 3 of low-linear-wait.md.
The occurrence excluded on a preferred answer must be in the part of
the answer facing blanks. The offset, its hitting time and V−W are all
bounded by a single constant independent of W and the high word. -/
theorem guarded_family {R : Rel}
    (ok : ∀ x y, 0 < x → 0 < y → (D.Accepts (bits x) y ↔ R x y))
    (wf : WellFounded (Edge R)) :
    ∃ u : List Bool, u.getLast? = some true ∧ ∃ B : ℕ, ∀ W : ℕ,
      ∃ (V c t : ℕ) (H : List Bool), W ≤ V ∧ V ≤ W+B ∧
        0 < c ∧ c < 2^V ∧ c ≤ B ∧ t ≤ B ∧ mag c t = 1 ∧
        Guard.Wraps D B H ∧
        ∀ h : List Bool, Link D h = Link D H → h.getLast? = some true →
          let x := (value h + 1)*2^V - c
          0 < x ∧ width x = V + h.length ∧
          ∀ y, 0 < y → Guard.Padded u q (width x) (bits y) → ¬ R x y := by
  obtain ⟨u,last,C,choose⟩ := Guard.guarded_flanks D ok wf
  obtain ⟨B,low⟩ := bounded_offsets D
  refine ⟨u,last,C+B,?_⟩
  intro W
  obtain ⟨j,L,H,lo,hi,left,right,reject⟩ := choose W
  obtain ⟨d,c,t,ed,ld,pos,cap,small,sum,ht,hit⟩ := low L left
  have lt := Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left d.length j))
  refine ⟨j+d.length,c,t,H,by omega,by omega,pos,lt,by omega,by omega,hit,?_,?_⟩
  · intro v
    obtain ⟨a,b,l,endbit,e⟩ := right v
    exact ⟨a,b,by omega,endbit,e⟩
  intro h eh hh x
  have canonical : (d ++ List.replicate j true ++ h).getLast? = some true := by
    rw [List.getLast?_append,hh]; rfl
  obtain ⟨z,hz,ez⟩ := of_bits _ canonical
  have e : z = x := by
    have v := marked_value j d h
    rw [← ez,value_bits,show 2^d.length - value d = c by omega] at v
    exact v
  rw [← e]
  refine ⟨hz,?_,reject d h ed eh z hz ez⟩
  rw [← bits_length,ez,List.length_append,List.length_append,List.length_replicate]
  omega

end SmallMachineRank.Basin
