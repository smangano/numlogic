import SmallMachine1494RawRecord
import SmallMachine1494Loop

/-!
# Every sufficiently wide finite window of 1494 can be replayed with padding

For k ticks, keep a cut k+c places above the bottom of the original input.
It is c places above the bottom at the end. At c = 3^k the path of k-tuples
below the cut has already gone through a loop. By the loop lemma the tuple
there can be prepared starting with k As. This permits changing the low
end to k zeros and preserving every width difference in the window.
-/

namespace SmallMachine1494Replay
open SmallMachineSlow SmallMachineGrowth SmallMachine1494Loop
open SmallMachine1494Top SmallMachine1494LateRecord SmallMachine1494Reserve
open SmallMachine1494RawRecord SmallMachine1494FixedClock
open SmallMachineCopyRaw (hf)
open SmallMachinePump (run_add)

private def enter (x : Nat) : Nat → State
  | 0 => 0
  | d+1 => next 1494 (enter x d) (low (x/2^d))

private theorem scan_high (x d : Nat) :
    scan 1494 0 x / 2^d = scan 1494 (enter x d) (x/2^d) := by
  induction d with
  | zero => simp [enter]
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, scan_step hf, enter,
      ← Nat.div_div_eq_div_mul x]
    have : out 1494 (enter x d) (low (x/2^d)) < 2 := Nat.mod_lt _ (by decide)
    omega

private theorem high_step (x d : Nat) :
    tick 1494 x / 2^d = scan 1494 (enter x (d+1)) (x/2^(d+1)) := by
  rw [tick, Nat.div_div_eq_div_mul, ← Nat.pow_succ', scan_high]

/-- The states at an absolute column, with the cut measured from the
bottom of the last row. -/
def column (x c : Nat) : Nat → List State
  | 0 => []
  | k+1 => enter x (c+k+1) :: column (tick 1494 x) c k

private theorem column_length (x c k : Nat) : (column x c k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [column, List.length_cons, ih]

private theorem column_step (x c k : Nat) :
    column x (c+1) k = (feed 1494 (column x c k) ((x/2^(c+k))%2)).1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have bit : tick 1494 x / 2^(c+k) % 2 =
        out 1494 (enter x (c+k+1)) (low (x/2^(c+k+1))) := by
      rw [high_step, scan_step hf]
      have : out 1494 (enter x (c+k+1)) (low (x/2^(c+k+1))) < 2 :=
        Nat.mod_lt _ (by decide)
      omega
    have lo (a : Nat) : low (a%2) = low a := Fin.ext (Nat.mod_mod a 2)
    rw [column, column, show c+1+k+1 = c+k+1+1 by omega, enter, ih, bit,
      ← Nat.add_assoc, feed, lo]

private theorem column_path (x c k l : Nat) :
    ∃ w : List Bit, w.length = l ∧ walk (column x c k) w = column x (c+l) k := by
  induction l generalizing c with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ l ih =>
    obtain ⟨w,hw,eq⟩ := ih (c+1)
    refine ⟨low (x/2^(c+k)) :: w, by simp [hw], ?_⟩
    rw [walk_cons, show c+(l+1) = c+1+l by omega, ← eq, column_step x c k]
    rfl

private theorem blank (x k : Nat) :
    column (2^k*x) 0 k = List.replicate k 0 := by
  have head (a n : Nat) : enter (2^n*a) n = 0 := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [enter, Nat.pow_succ, Nat.mul_assoc, ih, Nat.mul_div_cancel_left _
        (Nat.two_pow_pos _), show low (2*a) = 0 by apply Fin.ext; simp [low]]
      rfl
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [column, Nat.zero_add, head, List.replicate_succ]
    have step := padded_run x (n := k+1) (t := 1) (by omega)
    change tick 1494 (2^(k+1)*x) = 2^k * _ at step
    rw [step, ih]

private def pack : List Bit → Nat → Nat
  | [], z => z
  | b::bs, z => b.val + 2 * pack bs z

private theorem prepare (k : Nat) (s : List Bit) (z : Nat) :
    ∃ r, 2^k*r / 2^(s.length+k) = z ∧
      column (2^k*r) s.length k = walk (List.replicate k 0) s := by
  have advance (x c : Nat) (u : List Bit)
      (h : x / 2^(c+k) = pack u z) :
      x / 2^(c+u.length+k) = z ∧ column x (c+u.length) k = walk (column x c k) u := by
    induction u generalizing c with
    | nil => exact ⟨h, rfl⟩
    | cons b u ih =>
      rw [pack] at h
      have nextbit : x / 2^(c+k) % 2 = b.val := by omega
      have top : x / 2^(c+1+k) = pack u z := by
        rw [show c+1+k = c+k+1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul, h]
        omega
      obtain ⟨hi,eq⟩ := ih (c+1) top
      rw [List.length_cons, show c+(u.length+1) = c+1+u.length by omega,
        hi, eq, column_step, nextbit, walk_cons]
      exact ⟨rfl,rfl⟩
  refine ⟨pack s z, ?_⟩
  have h := advance (2^k * pack s z) 0 s (by
    rw [Nat.zero_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)])
  rwa [Nat.zero_add, blank] at h

/-! A finite column alphabet. The numerical pigeonhole proof is the one in
SmallMachineRankCutCollision, here reused also for a row orbit. -/

private theorem pigeon (n : Nat) (g : Nat → Nat) (bound : ∀ i, i ≤ n → g i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  induction n generalizing g with
  | zero => have := bound 0 (by omega); omega
  | succ n ih =>
    by_cases same : ∃ i, i ≤ n ∧ g i = g (n+1)
    · obtain ⟨i,hi,e⟩ := same
      exact ⟨i,n+1,by omega,Nat.le_refl _,e⟩
    -- Remove the value at the last index by shifting larger values down.
    have avoid (i : Nat) (hi : i ≤ n) : g i ≠ g (n+1) :=
      fun eq => same ⟨i,hi,eq⟩
    let shift := fun i => if g i < g (n+1) then g i else g i - 1
    have small (i : Nat) (hi : i ≤ n) : shift i < n := by
      have := avoid i hi
      have := bound i (by omega)
      have := bound (n+1) (by omega)
      unfold shift
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih shift small
    refine ⟨i,j,lt,by omega,?_⟩
    have := avoid j le
    have := avoid i (by omega)
    unfold shift at eq
    split at eq <;> split at eq <;> omega

private def code : List State → Nat
  | [] => 0
  | q :: w => q.val + 3 * code w

private theorem code_bound (w : List State) : code w < 3^w.length := by
  induction w with
  | nil => decide
  | cons q w ih =>
    rw [code, List.length_cons, Nat.pow_succ]
    omega

private theorem code_inj {u v : List State} (len : u.length = v.length)
    (e : code u = code v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons q u ih =>
    cases v with
    | nil => simp at len
    | cons r v =>
      rw [code,code] at e
      simp only [List.length_cons] at len
      rw [show q = r from Fin.ext (by omega), ih (v := v) (by omega) (by omega)]

theorem reachable (x k : Nat) :
    ∃ s, walk (List.replicate k 0) s = column x (3^k) k := by
  obtain ⟨i,j,lt,le,e⟩ := pigeon (3^k) (fun c => code (column x c k))
    (fun c _ => by simpa only [column_length] using code_bound (column x c k))
  have same : column x i k = column x j k :=
    code_inj (by rw [column_length,column_length]) e
  obtain ⟨u,hu,loop⟩ := column_path x i k (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt), ← same] at loop
  obtain ⟨s,start⟩ := lift_loop (column x i k) u (by
    intro h; rw [h,List.length_nil] at hu; omega) loop
  rw [column_length] at start
  obtain ⟨v,_,tail⟩ := column_path x i k (3^k-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ 3^k)] at tail
  exact ⟨s++v, by rw [walk_append,start,tail]⟩

private theorem width_high (x d : Nat) : width (x/2^d) = width x - d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases h : x/2^d = 0
    · rw [h,width_zero] at ih
      rw [h,Nat.zero_div,width_zero]
      omega
    rw [width_step h] at ih
    omega

private theorem drop_bound (x i : Nat) :
    width x ≤ width (run 1494 x i) + 2*i ∧
    width (run 1494 x i) ≤ width x + i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run]
    by_cases h : run 1494 x i = 0
    · rw [h,width_zero] at ih
      rw [h,SmallMachine1494Top.zero,width_zero]
      omega
    have := dichotomy h
    omega

private theorem match_top {x c y d k : Nat}
    (same : x/2^(c+k) = y/2^(d+k)) (states : column x c k = column y d k)
    (i : Nat) (hi : i ≤ k) :
    run 1494 x i / 2^(c+k-i) = run 1494 y i / 2^(d+k-i) := by
  induction k generalizing x y i with
  | zero => have : i = 0 := by omega
            simpa [this, run]
  | succ k ih =>
    cases i with
    | zero => exact same
    | succ i =>
      rw [column,column] at states
      obtain ⟨hd,tl⟩ := List.cons.inj states
      have eq : tick 1494 x / 2^(c+k) = tick 1494 y / 2^(d+k) := by
        rw [high_step,high_step, hd, ← Nat.add_assoc, ← Nat.add_assoc] at *
        rw [same]
      rw [show i+1 = 1+i by omega, run_add, run_add,
        show c+(k+1)-(1+i) = c+k-i by omega, show d+(k+1)-(1+i) = d+k-i by omega]
      exact ih eq tl i (by omega)

/-- A tall input can be replaced by a padded one, with all width changes
unchanged up to and including time k. The two starting widths may differ. -/
theorem replay (x k : Nat) (wide : 3^k + 2*k < width x) :
    ∃ r, 0 < r ∧ ∀ i ≤ k,
      width (run 1494 x i) + width (2^k*r) = width (run 1494 (2^k*r) i) + width x := by
  obtain ⟨s,hs⟩ := reachable x k
  obtain ⟨r,hr,eq⟩ := prepare k s (x/2^(3^k+k))
  have sizes (i : Nat) (hi : i ≤ k) :
      width (run 1494 x i) + s.length = width (run 1494 (2^k*r) i) + 3^k := by
    have e := congrArg width (match_top hr.symm (by rw [eq,hs]) i hi)
    rw [width_high,width_high, Nat.add_sub_assoc hi, Nat.add_sub_assoc hi] at e
    have h : 3^k + (k - i) < width (run 1494 x i) := by
      clear e
      have := (drop_bound x i).1
      omega
    have hh := Nat.sub_pos_of_lt h
    rw [e] at hh
    have b := Nat.lt_of_sub_pos hh
    have h1 := Nat.sub_add_cancel (Nat.le_of_lt h)
    have h2 := Nat.sub_add_cancel (Nat.le_of_lt b)
    rw [e] at h1
    omega
  refine ⟨r, ?_, fun i hi => ?_⟩
  · have h := sizes 0 (by omega)
    simp only [run] at h
    apply Nat.pos_of_ne_zero
    intro hr0
    rw [show r = 0 by omega, Nat.mul_zero,width_zero] at h
    omega
  · have h := sizes 0 (by omega)
    simp only [run] at h
    have := sizes i hi
    omega

theorem wide_record {x n : Nat} (h : Record x n)
    (wide : 3^(n+1) + 2*(n+1) < width x) :
    ∃ r, 0 < r ∧ RawRecord r n := by
  obtain ⟨r,pos,eq⟩ := replay x (n+1) wide
  refine ⟨r,pos,(padded_record_iff pos).mp ?_⟩
  apply (envelope_lt_iff _ _ _).mpr
  intro i hi
  have := (envelope_lt_iff _ _ _).mp h i hi
  have := eq i (by omega)
  have := eq (n+1) (by omega)
  omega

/-- A strict record has no repeated earlier row. -/
private theorem fresh {x n : Nat} (h : Record x n) {i j : Nat} (lt : i < j)
    (le : j ≤ n+1) : run 1494 x i ≠ run 1494 x j := by
  intro e
  have bad := (envelope_lt_iff _ _ _).mp h (i+(n+1-j)) (by omega)
  rw [run_add,e,← run_add,Nat.add_sub_of_le le] at bad
  exact Nat.lt_irrefl _ bad

theorem record_tall {x n m : Nat} (h : Record x n) (late : 2^m ≤ n) :
    m < width (run 1494 x (n+1)) := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨i,j,lt,le,e⟩ := pigeon (2^m) (run 1494 x) fun t ht =>
    width_le_iff.mp (Nat.le_trans
      (Nat.le_of_lt ((envelope_lt_iff _ _ _).mp h _ (Nat.le_trans ht late))) small)
  exact fresh h lt (by omega) e

/-- Take the last k ticks of a record at a sufficiently large time.
The starting width of that segment is large enough for the replay lemma. -/
theorem tail_raw {x n b : Nat} (h : Record x n)
    (late : 2^(3^(b+1) + 3*(b+1)) ≤ n) :
    ∃ r, 0 < r ∧ RawRecord r b := by
  have tall := record_tall h late
  have big : 3^(b+1) + 3*(b+1) < 2^(3^(b+1) + 3*(b+1)) := Nat.lt_two_pow_self
  have le : 3*(b+1) ≤ n := Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_of_lt big) late)
  have last : run 1494 (run 1494 x (n-b)) (b+1) = run 1494 x (n+1) := by
    rw [← run_add, show n-b+(b+1) = n+1 by omega]
  apply wide_record (x := run 1494 x (n-b))
  · apply (envelope_lt_iff _ _ _).mpr
    intro i hi
    rw [last, ← run_add]
    exact (envelope_lt_iff _ _ _).mp h _ (by omega)
  · have grow := (drop_bound (run 1494 x (n-b)) (b+1)).2
    rw [last] at grow
    omega

/-- The input and the record time can both depend on the requested delay. -/
theorem late_iff :
    (∀ b, ∃ x n, b ≤ n ∧ Record x n) ↔ ∀ b, ¬ Works (fun _ => b) := by
  constructor
  · intro late b works
    obtain ⟨x,n,le,h⟩ := late b
    have := h.required works
    omega
  · intro none b
    apply Classical.byContradiction
    intro no
    apply none b
    intro x
    apply Nat.le_of_not_gt
    intro h
    exact no ⟨x,b,Nat.le_refl _,(envelope_lt_iff _ _ _).mpr ((envelope_rises_iff x b).mp h)⟩

/-- Exact reduction. All horizons fail iff **each** requested positive
time occurs as a strict compensated record of some positive raw input. -/
theorem fixed_iff_raw :
    (∀ b, ¬ Works (fun _ => b)) ↔ ∀ b, ∃ r, 0 < r ∧ RawRecord r b := by
  constructor
  · intro none b
    let n := 2^(3^(b+1) + 3*(b+1))
    apply Classical.byContradiction
    intro fail
    apply none n
    intro x
    apply Nat.le_of_not_gt
    intro rise
    have h : Record x n := (envelope_lt_iff _ _ _).mpr ((envelope_rises_iff x n).mp rise)
    exact fail (tail_raw h (Nat.le_refl _))
  · intro all
    apply no_fixed_of_raw
    intro b
    obtain ⟨r,pos,h⟩ := all b
    exact ⟨r,b,pos,Nat.le_refl _,h⟩

/-- One missing time in the raw problem would suffice to settle eventual
cycling for the entire shifted machine. The bound is intentionally coarse. -/
theorem fixed_of_missing {b : Nat} (miss : ∀ r, 0 < r → ¬ RawRecord r b) :
    Works (fun _ => 2^(3^(b+1) + 3*(b+1))) := by
  intro x
  apply Nat.le_of_not_gt
  intro rise
  obtain ⟨r,pos,h⟩ := tail_raw ((envelope_lt_iff _ _ _).mpr
    ((envelope_rises_iff _ _).mp rise) : Record x _) (Nat.le_refl _)
  exact miss r pos h


/-! ## A finite test for each raw time -/

/-- At the cut just above the initial input, only the output above the
cut matters. Each prefix of the tuple acts on an initially empty top. -/
def Good (w : List State) (k : Nat) : Prop :=
  ∀ i < k, width (stack 1494 (w.take i) 0) + k < width (stack 1494 w 0) + i

private theorem prefix_high (x c k i : Nat) (hi : i ≤ k) :
    run 1494 x i / 2^(c+k-i) =
      stack 1494 ((column x c k).take i) (x/2^(c+k)) := by
  induction k generalizing i x with
  | zero => cases i <;> simp_all [run,column,stack]
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show i+1 = 1+i by omega, run_add, show c+(k+1)-(1+i) = c+k-i by omega,
        show 1+i = i+1 by omega, column, List.take_succ_cons, stack]
      have eq := ih (tick 1494 x) i (by omega)
      rw [high_step] at eq
      exact eq

private theorem test {x c n : Nat} (top : width x ≤ c+(n+1)) :
    Good (column x c (n+1)) (n+1) ↔
      Record x n ∧ c+(n+1) < width (run 1494 x (n+1)) := by
  have calc_top (i : Nat) (hi : i ≤ n+1) :
      width (stack 1494 ((column x c (n+1)).take i) 0) =
      width (run 1494 x i) - (c+(n+1)-i) := by
    have hh := prefix_high x c (n+1) i hi
    rw [Nat.div_eq_of_lt (width_le_iff.mp top)] at hh
    rw [← hh,width_high]
  have last := calc_top (n+1) (Nat.le_refl _)
  rw [List.take_of_length_le (by simp [column_length]), Nat.add_sub_cancel] at last
  unfold Good Record
  rw [envelope_lt_iff]
  constructor
  · intro h
    have ini := h 0 (by omega)
    rw [last] at ini
    refine ⟨?_,by omega⟩
    intro i hi
    have hh := h i (by omega)
    rw [calc_top i (by omega),last] at hh
    omega
  · rintro ⟨a,b⟩ i hi
    rw [calc_top i (by omega),last]
    have := a i (by omega)
    omega

theorem shorten (qs : List State) (s : List Bit) :
    ∃ u : List Bit, u.length < 3^qs.length ∧ walk qs u = walk qs s := by
  induction s using WellFounded.induction (measure (List.length (α := Bit))).wf with
  | h s ih =>
    by_cases h : s.length < 3^qs.length
    · exact ⟨s,h,rfl⟩
    obtain ⟨i,j,lt,le,eq⟩ := pigeon (3^qs.length)
      (fun i => code (walk qs (s.take i))) (fun i _ => by
        simpa only [walk_length] using code_bound (walk qs (s.take i)))
    have same := code_inj (by rw [walk_length,walk_length]) eq
    have small : (s.take i ++ s.drop j).length < s.length := by
      rw [List.length_append,List.length_take,List.length_drop]
      omega
    obtain ⟨u,a,b⟩ := ih (s.take i ++ s.drop j) small
    rw [walk_append, same, ← walk_append, List.take_append_drop] at b
    exact ⟨u,a,b⟩

theorem finite_test (n : Nat) :
    (∃ r, 0 < r ∧ RawRecord r n) ↔
    ∃ s : List Bit, s.length < 3^(n+1) ∧
      Good (walk (List.replicate (n+1) 0) s) (n+1) := by
  constructor
  · rintro ⟨r,pos,raw⟩
    have claim := (padded_record_iff pos).mpr raw
    have size : width (2^(n+1)*r) = width r + (n+1) := by
      have h := padded_width pos (t := 0) (n := n+1) (by omega)
      simpa [run,SmallMachineCopyRaw.orbit,Nat.add_comm] using h
    have hi := (envelope_lt_iff _ _ _).mp claim 0 (by omega)
    rw [run,size] at hi
    obtain ⟨s,_,path⟩ := column_path (2^(n+1)*r) 0 (n+1) (width r)
    rw [blank, Nat.zero_add] at path
    obtain ⟨u,hu,e⟩ := shorten (List.replicate (n+1) 0) s
    rw [List.length_replicate] at hu
    refine ⟨u,hu,?_⟩
    rw [e,path]
    exact (test (Nat.le_of_eq size)).mpr ⟨claim,hi⟩
  · rintro ⟨s,_,good⟩
    obtain ⟨r,hi,e⟩ := prepare (n+1) s 0
    rw [← e] at good
    have size : width (2^(n+1)*r) ≤ s.length+(n+1) := by
      have h := congrArg width hi
      rw [width_high,width_zero] at h
      omega
    have claim := ((test size).mp good).1
    have pos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro z
      have dead (i : Nat) : run 1494 0 i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [run,ih,SmallMachine1494Top.zero]
      have bad := (envelope_lt_iff _ _ _).mp claim 0 (by omega)
      rw [z,Nat.mul_zero,dead,dead] at bad
      exact Nat.lt_irrefl _ bad
    exact ⟨r,pos,(padded_record_iff pos).mp claim⟩

end SmallMachine1494Replay
