import SmallMachineFactors
import SmallMachineGray

/-! # The forty tables from the 5bd7a5e handoff

The 17 lists are common scan rules up to a change of state names.
Changing the starting phase can still change the escape question.
The separate list of 24 representatives uses only proved reductions.
-/

namespace SmallMachineFamilies
open SmallMachineSlow SmallMachineFactors SmallMachineDivergence SmallMachineRemainder

def families : List (List Nat) := [
  [29132],
  [11286,23643,28724],
  [315,28706],
  [1611,20358,28707],
  [11502,23649,28940],
  [321,19278,28922],
  [5022,17169,28935],
  [28350],
  [13814,40338],
  [9450,14252],
  [13820,40554],
  [1494,14031,18015],
  [14247],
  [13815,40374],
  [13173,17262,25803],
  [2469,10134,14235],
  [10257,13377,25902]]

def relabel (shift : State) (rev : Bool) (q : State) : State :=
  (if rev then -q else q) + shift

def same (c d : Nat) : Prop :=
  ∃ shift : State, ∃ rev : Bool, SameRows c d (relabel shift rev)

instance (c d : Nat) : Decidable (same c d) := by unfold same; infer_instance

def unresolved := original.filter (· != 29132)
def targets := finalRepresentatives.filter (· != 29132)

def permutationRows (c : Nat) : Prop :=
  ∀ q : State, out c q 0 ≠ out c q 1

instance (c : Nat) : Decidable (permutationRows c) := by
  unfold permutationRows; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem renamed :
    (∀ i b q r, relabel i b q = relabel i b r → q = r) ∧
    (∀ group ∈ families, ∀ c ∈ group, same c (group.headD 0)) ∧
    (∀ a ∈ families, ∀ b ∈ families, same (a.headD 0) (b.headD 0) → a = b) := by
  decide +kernel

theorem census : families.length = 17 ∧ families.flatten.Nodup ∧
    families.flatten.length = 40 ∧ (∀ c ∈ original, c ∈ families.flatten) ∧
    unresolved.length = 39 ∧ targets.length = 24 ∧ targets.Nodup ∧
    (original.filter (fun c => decide (permutationRows c))) =
      [1494,14031,18015,29132,1611,11286,20358,23643,28707,28724] := by
  decide +kernel

private def project (c : Nat) :=
  ((reductions.find? (fun p => p.1 == c)).map (fun p => p.2.1)).getD c

def representative (c : Nat) :=
  ((gates.find? (fun p => p.1 == project c)).map Prod.snd).getD (project c)

private theorem routes : ∀ c ∈ unresolved,
    representative c ∈ targets ∧
    (c = project c ∨ ∃ p ∈ reductions, p.1 = c ∧ p.2.1 = project c) ∧
    (project c = representative c ∨ (project c,representative c) ∈ gates) := by
  decide +kernel

theorem reduced {c : Nat} (h : c ∈ unresolved) :
    representative c ∈ targets ∧ (Diverges c ↔ Diverges (representative c)) := by
  obtain ⟨mem,a,b⟩ := routes _ h
  have first : Diverges c ↔ Diverges (project c) := by
    rcases a with eq|⟨⟨u,v,n⟩,hm,hu,hv⟩
    · exact iff_of_eq (congrArg Diverges eq)
    · change u = c at hu
      change v = project c at hv
      rw [hu,hv] at hm
      exact equivalent hm
  refine ⟨mem, first.trans ?_⟩
  rcases b with eq|hm
  · exact iff_of_eq (congrArg Diverges eq)
  · exact gate_equivalent hm

/-! ## Information retained by successive low-bit readings -/

def collisions : List (Nat × Nat × Nat) :=
  [(315,1,3), (28706,2,6), (11502,9,27), (23649,17,53), (28940,8,26),
   (321,1,3), (19278,3,7), (28922,2,6), (5022,3,5), (17169,5,9),
   (28935,2,4), (28350,3,5), (13814,2,12), (40338,1,15), (9450,1,5),
   (14252,4,6), (13820,6,12), (40554,13,25), (14247,4,6), (13815,2,12),
   (40374,5,25), (13173,14,50), (17262,7,25), (25803,7,25), (2469,2,10),
   (10134,1,5), (14235,1,3), (10257,1,3), (13377,2,6), (25902,1,3)]

theorem partition :
    (∀ c ∈ original, Flushes c ∧ (∃ x : Fin 8, tick c (2*x.val) ≠ x.val)) ∧
    (∀ c ∈ original, ¬permutationRows c ↔ c ∈ collisions.map Prod.fst) ∧
    collisions.length = 30 ∧ (collisions.map Prod.fst).Nodup ∧
    ∀ p ∈ collisions, 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      low p.2.1 = low p.2.2 ∧ tick p.1 p.2.1 = tick p.1 p.2.2 := by
  decide +kernel

theorem lost {c : Nat} (hc : c ∈ original) (h : ¬permutationRows c) :
    ∃ x y, 0 < x ∧ x < y ∧ ∀ t, low (run c x t) = low (run c y t) := by
  obtain ⟨⟨d,x,y⟩,mem,eq⟩ := List.mem_map.mp ((partition.2.1 c hc).mp h)
  change d = c at eq
  subst d
  obtain ⟨pos,lt,lo,e⟩ := partition.2.2.2.2 _ mem
  refine ⟨x,y,pos,lt,?_⟩
  intro t
  cases t with
  | zero => exact lo
  | succ t =>
    change tick c x = tick c y at e
    rw [Nat.add_comm,SmallMachinePump.run_add,SmallMachinePump.run_add,
      show run c x 1 = run c y 1 from e]

private theorem recover {c : Nat} (hf : Flushes c) (h : permutationRows c)
    (k : Nat) (q : State) (x y : Nat)
    (e : scan c q x % 2^k = scan c q y % 2^k) : x % 2^k = y % 2^k := by
  induction k generalizing x y q with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.pow_succ'] at e ⊢
    have a : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
    have b : out c q (low y) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step hf q x,scan_step hf q y] at e
    have lo := congrArg (· % 2) e
    have hi := congrArg (· / 2) e
    simp only [Nat.mod_mul_right_mod] at lo
    simp only [Nat.mod_mul_right_div_self] at hi
    have d : out c q (low x) = out c q (low y) := by omega
    have l : low x = low y := by
      have choices : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
      rcases choices (low x) with u|u <;> rcases choices (low y) with v|v <;>
        rw [u,v] at d ⊢ <;> first | rfl | exact (h q d).elim | exact (h q d.symm).elim
    have drop (v w : Nat) (hv : v < 2) : (v + 2*w)/2 = w := by omega
    rw [drop _ _ a, drop _ _ b, l] at hi
    have u := ih _ _ _ hi
    have m : x%2 = y%2 := congrArg Fin.val l
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self] at u
    have := Nat.mod_mul_right_mod x 2 (2^k)
    have := Nat.mod_mul_right_mod y 2 (2^k)
    omega

theorem retained {c : Nat} (hc : c ∈ original) (h : permutationRows c)
    (k x y : Nat) (trace : ∀ t < k, low (run c x t) = low (run c y t)) :
    x % 2^k = y % 2^k := by
  have hf := (partition.1 c hc).1
  induction k generalizing x y with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have b : low x = low y := trace 0 (by omega)
    have e : tick c x % 2^k = tick c y % 2^k := by
      apply ih
      intro t ht
      have := trace (1+t) (by omega)
      rw [SmallMachinePump.run_add, SmallMachinePump.run_add] at this
      exact this
    rw [tick_step hf,tick_step hf,b] at e
    have u := recover hf h _ _ _ _ e
    rw [Nat.pow_succ']
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self] at u
    have m : x%2 = y%2 := congrArg Fin.val b
    have := Nat.mod_mul_right_mod x 2 (2^k)
    have := Nat.mod_mul_right_mod y 2 (2^k)
    omega

end SmallMachineFamilies
