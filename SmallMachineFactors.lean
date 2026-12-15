import SmallMachineCycling
import SmallMachineRemainder

/-!
# Reducing forty open tables to twenty-five representatives

For each triple (c,d,n), deleting n low wires before running d gives
the same result as deleting them after running c. This gives an exact
equivalence for escape, since deletion has bounded finite fibres and
every finite word has a lift. Ten pairs work directly. For five more
the deletion works on an invariant residue class that all escaping
orbits eventually enter. The census refers to the lists at 5bd7a5e.
-/

namespace SmallMachineFactors
open SmallMachineSlow SmallMachineRemainder SmallMachineDivergence SmallMachinePump

/-- Check the state reached after n arbitrary wires and one more wire.
Only the state after this last wire matters, since its output is dropped. -/
def starts (c d : Nat) (f : State → State) : Nat → State → Bool
  | 0, q => decide (∀ b : Bit, f (next c q b) = next d 0 b)
  | n+1, q => starts c d f n (next c q 0) && starts c d f n (next c q 1)

variable {c d n : Nat}

private theorem drop_first (hf : Flushes c) (q : State) (x : Nat) :
    scan c q x / 2 = scan c (next c q (low x)) (x/2) := by
  rw [scan_step hf]
  have : out c q (low x) < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The row correspondence need not send the start state to the start
state. It suffices that both scans enter corresponding states immediately
before the first retained output wire. -/
theorem delete {f : State → State} (h : SameRows c d f) (q : State)
    (hs : starts c d f n q = true) (x : Nat) :
    scan c q x / 2 / 2^n = tick d (x / 2^n) := by
  induction n generalizing q x with
  | zero =>
    rw [starts, decide_eq_true_eq] at hs
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one, drop_first h.1, h.scan_eq, hs,
      tick_step h.2.1]
  | succ n ih =>
    rw [starts, Bool.and_eq_true] at hs
    have hs' : starts c d f n (next c q (low x)) = true := by
      rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (low x) with e | e
      · rw [e]; exact hs.1
      · rw [e]; exact hs.2
    rw [drop_first h.1, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    exact ih _ hs' _

/-- All the state correspondences here are cyclic shifts. -/
def Factor (c d n : Nat) : Prop :=
  ∃ k : State, SameRows c d (· + k) ∧ starts c d (· + k) n 0 = true

instance (c d n : Nat) : Decidable (Factor c d n) := by
  unfold Factor
  infer_instance

theorem Factor.tick_eq (h : Factor c d n) (x : Nat) :
    tick c x / 2^n = tick d (x / 2^n) := by
  obtain ⟨_, rows, hs⟩ := h
  exact delete rows 0 hs x

theorem Factor.run_eq (h : Factor c d n) (x t : Nat) :
    run c x t / 2^n = run d (x / 2^n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, h.tick_eq, ih, run]

theorem Factor.escapes (h : Factor c d n) (x : Nat) :
    Escapes c x ↔ Escapes d (x / 2^n) := by
  constructor
  · intro esc b
    obtain ⟨t, ht⟩ := esc ((b+1)*2^n)
    refine ⟨t,fun s hs => ?_⟩
    rw [← h.run_eq]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (Nat.le_of_lt (ht s hs))
  · intro esc b
    obtain ⟨t, ht⟩ := esc b
    refine ⟨t,fun s hs => ?_⟩
    have le := ht s hs
    rw [← h.run_eq] at le
    exact Nat.lt_of_lt_of_le le (Nat.div_le_self _ _)

theorem Factor.diverges (h : Factor c d n) : Diverges c ↔ Diverges d := by
  have ev := h.escapes
  obtain ⟨_, rows, _⟩ := h
  constructor
  · rintro ⟨_, x, esc⟩
    exact ⟨rows.2.1, _, (ev x).mp esc⟩
  · rintro ⟨_, x, esc⟩
    refine ⟨rows.1, x * 2^n, (ev _).mpr ?_⟩
    rwa [Nat.mul_div_cancel _ (Nat.two_pow_pos n)]

/-- The last coordinate gives the number of deleted wires. In particular
the two entries with n = 0 certify equality of the tick functions. -/
def reductions : List (Nat × Nat × Nat) :=
  [(2469,10134,1), (10257,25902,0), (13173,17262,1), (13377,25902,1),
   (14235,10134,2), (18015,1494,1), (25803,17262,0), (28706,315,1),
   (28707,1611,1), (28922,321,1)]

theorem checked : ∀ r ∈ reductions, Factor r.1 r.2.1 r.2.2 := by
  decide +kernel

theorem equivalent (hm : (c,d,n) ∈ reductions) : Diverges c ↔ Diverges d :=
  (checked _ hm).diverges

def original := SmallMachineCycling.remaining ++ SmallMachineDivergence.remaining
def representatives := original.filter (fun c => !(reductions.map Prod.fst).contains c)

theorem census : original.length = 40 ∧ original.Nodup ∧
    reductions.length = 10 ∧ representatives.length = 30 ∧ representatives.Nodup ∧
    ∀ r ∈ reductions, r.1 ∈ original ∧ r.2.1 ∈ representatives := by
  decide +kernel

theorem represented (hm : c ∈ original) :
    ∃ d ∈ representatives, Diverges c ↔ Diverges d := by
  by_cases removed : c ∈ reductions.map Prod.fst
  · obtain ⟨⟨c',d,n⟩,hr,rfl⟩ := List.mem_map.mp removed
    exact ⟨d,(census.2.2.2.2.2 _ hr).2,equivalent hr⟩
  · exact ⟨c,List.mem_filter.mpr ⟨hm, by simp [removed]⟩,Iff.rfl⟩

/-! ## Orbits that enter an invariant residue class

For three pairs an odd input stays odd. For two further pairs a word
ending in two low ones retains both. After removing these fixed bits the
remaining orbit is exactly the orbit of the partner. It suffices to prove
that every escaping orbit eventually enters the corresponding class.
-/

variable {q : State}

private def tz (x : Nat) : Nat :=
  if x = 0 ∨ x%2 ≠ 0 then 0 else tz (x/2) + 1
termination_by x
decreasing_by omega

/-- On the indicated state an initial string of zeros is copied exactly,
including the first one that follows it. -/
private def Copies (c : Nat) (q : State) : Prop :=
  Flushes c ∧ next c q 0 = q ∧ ∀ b : Bit, out c q b = b.val

private theorem Copies.tz_eq (h : Copies c q) (x : Nat) (px : 0 < x) :
    0 < scan c q x ∧ tz (scan c q x) = tz x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have eq := scan_step h.1 q x
    rw [h.2.2] at eq
    have bit : (low x).val = x%2 := rfl
    by_cases hx : x%2 = 0
    · rw [show low x = 0 from Fin.ext hx, h.2.1] at eq
      change scan c q x = 0 + 2 * scan c q (x/2) at eq
      obtain ⟨pos, same⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨by omega, ?_⟩
      rw [tz, if_neg (by omega), tz.eq_1 x, if_neg (by omega),
        show scan c q x / 2 = scan c q (x/2) by omega, same]
    · refine ⟨by omega, ?_⟩
      rw [tz, if_pos (by omega), tz.eq_1 x, if_pos (by omega)]

/-- A positive tail cannot shed one trailing zero at every tick. -/
private theorem Copies.impossible (h : Copies c q) (z : Nat → Nat)
    (pos : ∀ i, 0 < z i)
    (step : ∀ i, z i % 2 = 0 ∧ z (i+1) = scan c q (z i / 2)) : False := by
  have bound (i : Nat) : tz (z i) + i = tz (z 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨even, eq⟩ := step i
      have := pos i
      rw [eq, (h.tz_eq (z i / 2) (by omega)).2]
      rw [tz.eq_1 (z i), if_neg (by omega)] at ih
      omega
  have := bound (tz (z 0) + 1)
  omega

private theorem enter {m : Nat} (mp : 0 < m) (hc : Flushes c) (hd : Flushes d)
    (gate : ∀ z, tick c (m*z + (m-1)) = m * tick d z + (m-1))
    (hits : ∀ x, Escapes c x → ∃ t, run c x t % m = m-1) :
    Diverges c ↔ Diverges d := by
  have orbit (z t : Nat) : run c (m*z + (m-1)) t = m * run d z t + (m-1) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ih, gate, run]
  constructor
  · rintro ⟨_, x, esc⟩
    obtain ⟨t, ht⟩ := hits x esc
    let z := run c x t / m
    have shape : run c x t = m*z + (m-1) := by
      rw [← ht, Nat.add_comm]
      exact (Nat.mod_add_div _ _).symm
    refine ⟨hd,z,fun b => ?_⟩
    obtain ⟨u,hu⟩ := esc (m*b + (m-1))
    refine ⟨u,fun s hs => ?_⟩
    have le := hu (t+s) (by omega)
    rw [run_add, shape, orbit] at le
    exact Nat.lt_of_mul_lt_mul_left (by omega : m*b < m * run d z s)
  · rintro ⟨_, x, esc⟩
    refine ⟨hc,m*x + (m-1),fun b => ?_⟩
    obtain ⟨t,ht⟩ := esc b
    refine ⟨t,fun s hs => ?_⟩
    rw [orbit]
    exact Nat.lt_of_lt_of_le (ht s hs)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ mp) (Nat.le_add_right _ _))

private theorem odd_case (h : Copies c 0) (h1 : next c 0 1 = 1)
    (rows : SameRows c d swapAB) (out1 : ∀ b : Bit, out d 0 b = 1) :
    Diverges c ↔ Diverges d := by
  apply enter (m := 2) (by decide) h.1 rows.2.1
  · intro z
    change tick c (2*z + 1) = 2 * tick d z + 1
    rw [tick_step h.1, show low (2*z+1) = 1 from Fin.ext (by simp [low]),
      show (2*z+1)/2 = z by omega, h1, rows.scan_eq, show swapAB 1 = 0 by rfl,
      scan_step rows.2.1, out1, tick_step rows.2.1, Nat.add_comm]
  · intro x esc
    apply Classical.byContradiction
    intro never
    obtain ⟨t,ht⟩ := esc 0
    have even (i : Nat) : run c x i % 2 = 0 := by
      have : run c x i % 2 ≠ 2 - 1 := fun a => never ⟨i,a⟩
      omega
    apply h.impossible (fun i => run c x (t+i)) (fun i => ht _ (by omega))
    intro i
    refine ⟨even _, ?_⟩
    rw [← Nat.add_assoc, run, tick_step h.1,
      show low (run c x (t+i)) = 0 from Fin.ext (even _), h.2.1]

/-- To know seven retained bits only eight input bits are needed. -/
private theorem scan_mod (hf : Flushes c) (n : Nat) (q : State) (x y : Nat)
    (eq : x % 2^n = y % 2^n) : scan c q x % 2^n = scan c q y % 2^n := by
  induction n generalizing q x y with
  | zero => rw [Nat.pow_zero]; omega
  | succ n ih =>
    rw [Nat.pow_succ'] at eq ⊢
    have decomp (a : Nat) : a % (2*2^n) = a%2 + 2*((a/2)%2^n) := by
      exact Nat.mod_mul
    rw [decomp, decomp y] at eq
    have bits : low x = low y := Fin.ext (by simp only [low]; omega)
    have halves := ih (next c q (low y)) (x/2) (y/2) (by omega)
    have e (b z : Nat) (hb : b < 2) :
        (b+2*z)%(2*2^n) = b+2*(z%2^n) := by
      rw [decomp, show (b+2*z)%2 = b by omega, show (b+2*z)/2 = z by omega]
    have ho : out c q (low y) < 2 := Nat.mod_lt _ (by decide)
    rw [scan_step hf q x, scan_step hf q y, bits, e _ _ ho, e _ _ ho, halves]

private def rank (R : List Nat) (x : Nat) := R[x%128]?.getD 0

/-- On paths avoiding 11, the rank never increases. A visit to
residue 2 modulo 4 requires a strict decrease. -/
private def Scores (c : Nat) (R : List Nat) : Prop :=
  ∀ x ∈ List.range 256, x % 4 ≠ 3 → tick c x % 4 ≠ 3 →
    rank R (tick c x) + (if x%4 = 2 then 1 else 0) ≤ rank R x

private instance (c : Nat) (R : List Nat) : Decidable (Scores c R) := by
  unfold Scores
  infer_instance

private theorem scores_all (hf : Flushes c) {R : List Nat} (h : Scores c R)
    (x : Nat) (hx : x % 4 ≠ 3) (hy : tick c x % 4 ≠ 3) :
    rank R (tick c x) + (if x%4 = 2 then 1 else 0) ≤ rank R x := by
  have e : scan c 0 x % 256 = scan c 0 (x%256) % 256 :=
    scan_mod hf 8 0 x (x%256) (Nat.mod_mod x 256).symm
  have e' : tick c x % 128 = tick c (x%256) % 128 := by unfold tick; omega
  have le := h (x%256) (List.mem_range.mpr (by omega)) (by omega) (by omega)
  rw [show x%256%4 = x%4 by omega] at le
  unfold rank at le ⊢
  rw [e', show x%128 = x%256%128 by omega]
  exact le

private theorem minimum (f : Nat → Nat) : ∃ i, ∀ j, f i ≤ f j := by
  suffices ∀ n i, f i ≤ n → ∃ k, ∀ j, f k ≤ f j from this (f 0) 0 (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    by_cases less : ∃ k, f k < f i
    · obtain ⟨k,hk⟩ := less
      exact ih (f k) (by omega) k (by omega)
    · exact ⟨i,fun j => Nat.le_of_not_lt (fun l => less ⟨j,l⟩)⟩

private theorem low_two {R : List Nat} (h : Copies c 2) (scores : Scores c R)
    (shape : ∀ x, x % 4 < 2 → tick c x = (1-x%4) + 2 * scan c 2 (x/4))
    (x : Nat) (esc : Escapes c x) : ∃ t, run c x t % 4 = 3 := by
  apply Classical.byContradiction
  intro never
  have avoid (i : Nat) : run c x i % 4 ≠ 3 := fun eq => never ⟨i,eq⟩
  let f i := rank R (run c x i)
  have drop (i : Nat) : f (i+1) + (if run c x i % 4 = 2 then 1 else 0) ≤ f i :=
    scores_all h.1 scores _ (avoid i) (avoid (i+1))
  obtain ⟨a,ha⟩ := minimum f
  have small (j : Nat) : run c x (a+j) % 4 < 2 := by
    have le (k : Nat) : f (a+k) ≤ f a := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        rw [← Nat.add_assoc]
        have := drop (a+k)
        omega
    have dec := drop (a+j)
    have := ha (a+j+1)
    have := le j
    have := avoid (a+j)
    split at dec <;> omega
  obtain ⟨t,ht⟩ := esc 3
  let X i := run c x (a+(t+i))
  have px (i : Nat) : 0 < X i / 4 := by
    unfold X
    have := ht (a+(t+i)) (by omega)
    omega
  apply h.impossible (fun i => X i / 4) px
  intro i
  have hi : X i % 4 < 2 := small _
  have hn : X (i+1) % 4 < 2 := small _
  have eq : X (i+1) = tick c (X i) := by
    unfold X
    rw [← Nat.add_assoc, ← Nat.add_assoc, run, Nat.add_assoc]
  rw [shape _ hi, scan_step h.1, h.2.2] at eq
  have lo : (low (X i /4)).val = (X i/4)%2 := rfl
  have even : X i / 4 % 2 = 0 := by omega
  rw [show low (X i / 4) = 0 from Fin.ext even, h.2.1] at eq
  have z : (0 : Bit).val = 0 := rfl
  exact ⟨even, by omega⟩

private def CStart (c d : Nat) : Prop :=
  Copies c 2 ∧ SameRows c d (· + 2) ∧ (∀ b : Bit, out d 0 b = 1) ∧
  next c 0 1 = 2 ∧ next c 2 1 = 1 ∧
  ∀ b : Bit, next c (next c 0 b) 0 = 2 ∧ out c (next c 0 b) 0 = 1-b.val

private instance (c : Nat) (q : State) : Decidable (Copies c q) := by
  unfold Copies
  infer_instance

private instance (c d : Nat) : Decidable (CStart c d) := by
  unfold CStart
  infer_instance

private theorem two_case {R : List Nat} (h : CStart c d) (hs : Scores c R) :
    Diverges c ↔ Diverges d := by
  obtain ⟨copy,rows,out1,n1,n2,start⟩ := h
  apply enter (m := 4) (by decide) copy.1 rows.2.1
  · intro z
    change tick c (4*z + 3) = 4 * tick d z + 3
    rw [tick_step copy.1, show low (4*z+3) = 1 from Fin.ext (by simp [low]; omega),
      n1, show (4*z+3)/2 = 2*z+1 by omega, scan_step copy.1,
      show low (2*z+1) = 1 from Fin.ext (by simp [low]), n2, copy.2.2,
      show (2*z+1)/2 = z by omega, rows.scan_eq, show (1 : State) + 2 = 0 by rfl,
      scan_step rows.2.1, out1, tick_step rows.2.1]
    change 1 + 2*(1 + 2*_) = _
    omega
  · apply low_two copy hs
    intro x hx
    obtain ⟨succ, out0⟩ := start (low x)
    rw [tick_step copy.1, scan_step copy.1,
      show low (x/2) = 0 from Fin.ext (by change x/2%2 = 0; omega),
      succ, out0, show x/2/2 = x/4 by omega,
      show (low x).val = x%4 by change x%2 = x%4; omega]

-- Scores indexed by the low seven bits. For 28940 only three matter.
-- To recover them, start with zeros and maximize the right side of
-- rank[x] ≥ rank[y] + [x % 4 = 2] over the two choices of wire 7
-- until stable. Skip transitions with either end equal to 3 mod 4.
private def score35 : List Nat := [
  2,2,0,0, 0,3,3,0, 3,0,0,0, 0,2,4,0,
  0,1,0,0, 0,2,1,0, 1,0,0,0, 0,3,2,0,
  2,0,0,0, 0,1,3,0, 1,0,0,0, 0,3,2,0,
  0,2,0,0, 0,3,1,0, 3,0,0,0, 0,1,4,0,
  0,2,0,0, 0,3,1,0, 2,0,0,0, 0,3,3,0,
  0,2,0,0, 0,3,1,0, 1,0,0,0, 0,3,2,0,
  2,0,0,0, 0,1,3,0, 1,0,0,0, 0,2,2,0,
  0,1,0,0, 0,2,1,0, 2,0,0,0, 0,1,3,0]

private def score40 : List Nat := (List.range 128).map fun i => if i%8 = 2 then 1 else 0

def gates : List (Nat × Nat) :=
  [(5022,17169), (11502,23649), (19278,321), (28935,17169), (28940,23649)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem gate_equivalent (hm : (c,d) ∈ gates) : Diverges c ↔ Diverges d := by
  simp [gates] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply odd_case <;> decide +kernel
  · apply odd_case <;> decide +kernel
  · apply odd_case <;> decide +kernel
  · exact two_case (R := score35) (by decide +kernel) (by decide +kernel)
  · exact two_case (R := score40) (by decide +kernel) (by decide +kernel)

def finalRepresentatives := representatives.filter (fun c => !(gates.map Prod.fst).contains c)

theorem final_census : gates.length = 5 ∧ finalRepresentatives.length = 25 ∧
    finalRepresentatives.Nodup ∧
    ∀ r ∈ gates, r.1 ∈ representatives ∧ r.2 ∈ finalRepresentatives := by
  decide +kernel

theorem final_represented (hm : c ∈ original) :
    ∃ d ∈ finalRepresentatives, Diverges c ↔ Diverges d := by
  obtain ⟨r,hr,e⟩ := represented hm
  by_cases removed : r ∈ gates.map Prod.fst
  · obtain ⟨⟨r',d⟩,hg,rfl⟩ := List.mem_map.mp removed
    exact ⟨d,(final_census.2.2.2 _ hg).2,e.trans (gate_equivalent hg)⟩
  · exact ⟨r,List.mem_filter.mpr ⟨hr, by simp [removed]⟩,e⟩

end SmallMachineFactors
