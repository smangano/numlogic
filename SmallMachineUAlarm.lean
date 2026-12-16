import SmallMachineUTrace
import SmallMachineUMersenne
import CollatzRecodingMath

/-!
# Monitoring strict width descent with a finite control

An alarm may be late. It only has to certify that a strict drop occurred
at some time up to the alarm. The input is one actual parity per tick.
There is no deadline or end marker. Even arbitrary seed-dependent
initialization cannot make one finite control both sound and complete.
-/

namespace SmallMachineU

open SmallMachineRegular

structure Monitor (q : Nat) where
  step : Fin q → Bool → Fin q
  ring : Fin q → Prop

namespace Monitor
variable {q : Nat} (D : Monitor q)

def read (s : Fin q) (w : List Bool) : Fin q := w.foldl D.step s

def alarms (s : Fin q) (w : List Bool) : Prop := D.ring (D.read s w)

def safe (s : Fin q) (x : Nat) : Prop :=
  ∀ t, D.alarms s (trace x t) → ∃ i ≤ t, width (orbit x i) < width x

def live (s : Fin q) (x : Nat) : Prop := ∃ t, D.alarms s (trace x t)

theorem read_append (s : Fin q) (u v : List Bool) :
    D.read s (u ++ v) = D.read (D.read s u) v := List.foldl_append

private theorem shortest {s : Fin q} {w : List Bool} (h : D.alarms s w) :
    ∃ v, D.alarms s v ∧ ∀ u, D.alarms s u → v.length ≤ u.length := by
  have pick (n : Nat) (b : ∃ u, D.alarms s u ∧ u.length = n) :
      ∃ v, D.alarms s v ∧ ∀ u, D.alarms s u → v.length ≤ u.length := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases c : ∃ u, D.alarms s u ∧ u.length < n
      · obtain ⟨u,hu,lt⟩ := c
        exact ih u.length lt ⟨u,hu,rfl⟩
      obtain ⟨u,hu,rfl⟩ := b
      exact ⟨u,hu,fun v hv => Nat.le_of_not_gt (fun lt => c ⟨v,hv,lt⟩)⟩
  exact pick w.length ⟨w,h,rfl⟩

/-- No two states visited on a shortest accepting path coincide. -/
private theorem path_inj {s : Fin q} {w : List Bool} (hit : D.alarms s w)
    (best : ∀ v, D.alarms s v → w.length ≤ v.length) :
    Function.Injective (fun i : Fin (w.length+1) => D.read s (w.take i.val)) := by
  have order (i j : Nat) (hj : j ≤ w.length)
      (e : D.read s (w.take i) = D.read s (w.take j)) : j ≤ i := by
    have accepts : D.alarms s (w.take i ++ w.drop j) := by
      unfold alarms
      rw [read_append,e,← read_append,List.take_append_drop]
      exact hit
    have le := best _ accepts
    rw [List.length_append,List.length_take,List.length_drop] at le
    omega
  intro i j h
  have a := order i j (by omega) h
  have b := order j i (by omega) h.symm
  exact Fin.ext (by omega)

theorem short_path {s : Fin q} (reachable : ∃ w, D.alarms s w) :
    ∃ v, D.alarms s v ∧ v.length < q := by
  obtain ⟨w,hw⟩ := reachable
  obtain ⟨v,hv,best⟩ := D.shortest hw
  exact ⟨v, hv, BooleanMachine.fin_le _ (D.path_inj hv best)⟩

theorem trace_length (x t : Nat) : (trace x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [trace_succ,ih]

theorem trace_take (x t i : Nat) (hi : i ≤ t) : (trace x t).take i = trace x i := by
  induction t with
  | zero => rw [show i = 0 by omega]; rfl
  | succ t ih =>
    by_cases h : i = t+1
    · rw [h,List.take_of_length_le (by rw [trace_length]; omega)]
    rw [trace_succ,List.take_append_of_le_length (by rw [trace_length]; omega)]
    exact ih (by omega)

theorem count_trace (x t : Nat) : (trace x t).count true = ones x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace_succ, List.count_append, ih, ones]
    rcases Nat.mod_two_eq_zero_or_one (orbit x t) with h|h <;> simp [h]

/-- A rise of n cannot be undone strictly by n further ticks. -/
theorem no_drop {x n : Nat} {u : List Bool} (hx : 0 < x) (short : u.length ≤ n)
    (tr : trace x (n+u.length) = List.replicate n true ++ u) :
    ∀ i ≤ n+u.length, width x ≤ width (orbit x i) := by
  intro i hi
  have c := clock hx i
  rw [← count_trace, ← trace_take x _ _ hi, tr] at c
  by_cases le : i ≤ n
  · rw [List.take_append_of_le_length (by simpa),List.take_replicate,
        List.count_replicate] at c
    simp only [beq_self_eq_true, if_true] at c
    omega
  rw [List.take_append, List.take_replicate,List.count_append,List.count_replicate] at c
  simp only [beq_self_eq_true,if_true] at c
  omega

/-- Firing on any short continuation of a long rise gives a real
counterexample to soundness, even if the monitor may certify a past drop. -/
theorem continuation {s : Fin q} (sound : ∀ x, 1 < x → D.safe s x)
    (n : Nat) (u : List Bool)
    (hit : D.alarms (D.read s (List.replicate n true)) u) : n < u.length := by
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨x,hx,eq⟩ := trace_realize (List.replicate n true ++ u)
  rw [List.length_append,List.length_replicate] at eq
  obtain ⟨i,hi,down⟩ := sound x hx (n+u.length) (by rw [eq,alarms,read_append]; exact hit)
  exact Nat.not_le_of_lt down (no_drop (by omega) le eq _ hi)

theorem silent_state {s : Fin q} (sound : ∀ x, 1 < x → D.safe s x) :
    ∀ w, ¬ D.alarms (D.read s (List.replicate q true)) w := by
  intro w hit
  obtain ⟨u,a,h⟩ := D.short_path ⟨w,hit⟩
  have := D.continuation sound q u a
  omega


/-- A shortest path of length m and one permanently silent state
require at least m+2 states. -/
private theorem spare_state {s d : Fin q} {w : List Bool} (hit : D.alarms s w)
    (best : ∀ v, D.alarms s v → w.length ≤ v.length)
    (silent : ∀ v, ¬ D.alarms d v) : w.length + 2 ≤ q := by
  let f (i : Fin (w.length+2)) := if i.val ≤ w.length then D.read s (w.take i.val) else d
  have diff (k : Nat) : D.read s (w.take k) ≠ d := by
    intro eq
    apply silent (w.drop k)
    rw [← eq, alarms, ← read_append, List.take_append_drop]
    exact hit
  apply BooleanMachine.fin_le f
  intro i j h
  unfold f at h
  split at h <;> split at h
  · have eq := D.path_inj hit best (a₁ := ⟨i.val,by omega⟩) (a₂ := ⟨j.val,by omega⟩) h
    exact Fin.ext (congrArg (fun z : Fin (w.length+1) => z.val) eq)
  · exact False.elim (diff _ h)
  · exact False.elim (diff _ h.symm)
  · exact Fin.ext (by omega)

theorem trace_rise {x n : Nat} (rise : ∀ i < n, orbit x i % 2 = 1) :
    trace x n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace_succ,ih (fun i hi => rise i (by omega)),rise n (by omega),List.replicate_succ']
    rfl

/-- Before the first drop, the current excess plus three states
are necessary. The shortest continuation need not occur on x itself.
Every such continuation *does* occur after the same prefix on another
seed, so global soundness constrains its length. -/
theorem excess_cost {s : Fin q} (sound : ∀ x, 1 < x → D.safe s x)
    {x k : Nat} (hx : 1 < x) (alive : D.live s x)
    (high : ∀ i ≤ k, width x ≤ width (orbit x i)) :
    width (orbit x k) + 3 ≤ width x + q := by
  obtain ⟨t,hit⟩ := alive
  have ht : k < t := by
    obtain ⟨i,hi,lower⟩ := sound x hx t hit
    exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt lower (high i (by omega)))
  have path : ∃ u, D.alarms (D.read s (trace x k)) u := by
    refine ⟨(trace x t).drop k, ?_⟩
    rw [alarms, ← read_append, ← trace_take x t k (by omega),List.take_append_drop]
    exact hit
  obtain ⟨u,hu⟩ := path
  obtain ⟨v,hv,best⟩ := D.shortest hu
  have budget := D.spare_state hv best (D.silent_state sound)
  obtain ⟨y,hy,eq⟩ := trace_realize (trace x k ++ v)
  rw [List.length_append,trace_length] at eq
  obtain ⟨i,hi,drop⟩ := sound y hy (k+v.length)
    (by rw [eq,alarms,read_append];exact hv)
  have same (j : Nat) (hj : j ≤ k) :
      width (orbit y j) + width x = width (orbit x j) + width y := by
    have a := clock (show 0 < y by omega) j
    have b := clock (show 0 < x by omega) j
    rw [← count_trace, ← trace_take y (k+v.length) _ (by omega),eq,
      List.take_append_of_le_length (by rw [trace_length];omega),trace_take x k _ hj,
      count_trace] at a
    omega
  have after : k ≤ i := by
    by_cases lt : i ≤ k
    · have := same i lt
      have := high i lt
      omega
    omega
  have base := same k (by omega)
  have rate (j : Nat) : width (orbit y k) ≤ width (orbit y (k+j)) + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := width_step (orbit_pos (show 0 < y by omega) (k+j))
      rw [← Nat.add_assoc k j 1,orbit]
      omega
  have diff := rate (i-k)
  rw [Nat.add_sub_of_le after] at diff
  omega

/-- Global soundness and liveness on even one n-tick initial rise
already force n+3 states. No obligation to alarm on the first drop. -/
theorem rise_cost {s : Fin q} (sound : ∀ x, 1 < x → D.safe s x)
    {x n : Nat} (hx : 1 < x) (rise : ∀ i < n, orbit x i % 2 = 1)
    (alive : D.live s x) : n+3 ≤ q := by
  have eq (i : Nat) (hi : i ≤ n) : width (orbit x i) = width x + i := by
    have c := clock (show 0 < x by omega) i
    rw [← count_trace,trace_rise (fun j hj => rise j (by omega)),List.count_replicate] at c
    simp only [beq_self_eq_true,if_true] at c
    omega
  have := D.excess_cost sound hx alive (k := n) (fun i hi => by rw [eq i hi]; omega)
  rw [eq n (by omega)] at this
  omega

theorem mersenne_cost {s : Fin q} (sound : ∀ x, 1 < x → D.safe s x)
    (n : Nat) (hn : 2 ≤ n) (hit : D.live s (2^n-1)) : n+3 ≤ q := by
  have upper := Nat.pow_le_pow_right (n := 2) (by decide) hn
  apply D.rise_cost sound _ (mersenne_odd n) hit
  omega

/-- Design anew for each N and ignore every error outside the promise
1 < x < 2^N. The number of states still grows at least linearly. -/
theorem promised_cost {s : Fin q} {N : Nat}
    (works : ∀ x : Nat, 1 < x → x < 2^N → D.safe s x ∧ D.live s x) :
    N ≤ 2*q := by
  apply Nat.le_of_not_gt
  intro small
  let x := 2^(q+1)-1
  have qpos : 0 < q := Nat.zero_lt_of_lt s.isLt
  have mx : 1 < x := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ q+1 by omega)
    unfold x
    omega
  have below : x < 2^N := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show q+1 ≤ N by omega)
    unfold x
    omega
  obtain ⟨safe,t,hit⟩ := works x mx below
  have rise (i : Nat) (hi : i < q) : orbit x i % 2 = 1 :=
    mersenne_odd (q+1) i (by omega)
  have lt : q < t := by
    obtain ⟨i,le,drop⟩ := safe t hit
    have eq : trace x (q+([] : List Bool).length) =
        List.replicate q true ++ ([] : List Bool) := by simpa using trace_rise rise
    have high := no_drop (by omega) (by simp) eq i
    simp only [List.length_nil,Nat.add_zero] at high
    omega
  have path : ∃ u, D.alarms (D.read s (List.replicate q true)) u := by
    refine ⟨(trace x t).drop q,?_⟩
    rw [← trace_rise rise,alarms,← read_append,← trace_take x t q (by omega),
        List.take_append_drop]
    exact hit
  obtain ⟨u,a,short⟩ := D.short_path path
  obtain ⟨y,hy,bound,eq⟩ := trace_realize_small (List.replicate q true ++ u)
  rw [List.length_append,List.length_replicate] at eq bound
  have sy := (works y hy (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (by omega)))).1
  obtain ⟨i,le,drop⟩ := sy (q+u.length) (by rw [eq,alarms,read_append];exact a)
  exact Nat.not_le_of_lt drop (no_drop (by omega) (by omega) eq i le)

/-- Either force an alarm while extending the word, or leave a state
from which no continuation can trigger one. -/
private theorem exhaust (states : List (Fin q)) (p : List Bool) :
    ∃ u : List Bool, u.length ≤ states.length*q ∧
      ∀ s ∈ states, (∃ v, v <+: p++u ∧ D.alarms s v) ∨
        ∀ w, ¬ D.alarms s (p++u++w) := by
  induction states generalizing p with
  | nil => exact ⟨[],by simp, by simp⟩
  | cons s l ih =>
    have first : ∃ v : List Bool, v.length ≤ q ∧
        (D.alarms s (p++v) ∨ ∀ w, ¬ D.alarms s (p++v++w)) := by
      by_cases h : ∃ w, D.alarms (D.read s p) w
      · obtain ⟨w,a,b⟩ := D.short_path h
        exact ⟨w,by omega,Or.inl (by rw [alarms,read_append];exact a)⟩
      exact ⟨[],by simp,Or.inr (by
        intro w a
        rw [List.append_nil,alarms,read_append] at a
        exact h ⟨w,a⟩)⟩
    obtain ⟨v,hv,choice⟩ := first
    obtain ⟨u,hu,rest⟩ := ih (p++v)
    refine ⟨v++u,by rw [List.length_append,List.length_cons,Nat.succ_mul]; omega,?_⟩
    intro t ht
    rw [← List.append_assoc]
    rcases List.mem_cons.mp ht with rfl|other
    · rcases choice with now | never
      · exact Or.inl ⟨_, List.prefix_append _ _, now⟩
      exact Or.inr (fun w => by rw [List.append_assoc (p++v)]; exact never (u++w))
    exact rest t other

/-- One seed defeats *all* possible starting states simultaneously.
Even an oracle picking a start state for each seed is insufficient.
The bound is on the size of a witness, not on when it must alarm. -/
theorem defeat_advice :
    ∃ x : Nat, 1 < x ∧ x < 2^(2*(q*q)+2) ∧
      ∀ s : Fin q, ¬ (D.safe s x ∧ D.live s x) := by
  let n := q*q
  let p := List.replicate n true
  obtain ⟨u,short,all⟩ := D.exhaust (List.finRange q) p
  rw [List.length_finRange] at short
  obtain ⟨x,hx,small,eq⟩ := trace_realize_small (p++u)
  have len : (p++u).length = n+u.length := by simp [p]
  rw [len] at small eq
  have size : n+u.length+2 ≤ 2*(q*q)+2 := by unfold n; omega
  refine ⟨x,hx,Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) size),?_⟩
  intro s pair
  obtain ⟨sound,t,a⟩ := pair
  have high := no_drop (by omega : 0 < x) (n := n) short eq
  have late : n+u.length < t := by
    obtain ⟨i,le,lt⟩ := sound t a
    exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt lt (high i (by omega)))
  rcases all s (List.mem_finRange s) with ⟨v,pre,early⟩ | never
  · have le := pre.length_le
    rw [len] at le
    have agree := List.prefix_iff_eq_take.mp pre
    rw [← eq, trace_take x _ _ le] at agree
    rw [agree] at early
    obtain ⟨i,hi,lt⟩ := sound v.length early
    exact Nat.not_le_of_lt lt (high _ (by omega))
  apply never ((trace x t).drop (n+u.length))
  rw [← eq, ← trace_take x t _ (Nat.le_of_lt late),List.take_append_drop]
  exact a

end Monitor
end SmallMachineU
