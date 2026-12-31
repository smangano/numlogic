import SmallMachineGrowth

/-!
# A repeated top has bounded height on every bit-keeping scanner

A three-state table **keeps its bits** when each state writes different
bits on 0 and 1. All seven open tables do.

Suppose that after t ticks a row shows the same digits as before above
some level, moved up by s places. Read upward, each new digit is then
forced: it has to make the t scans write the digit found t+s places
below. So the digits follow a fixed rule on 3^t * 2^(t+s) situations. If
there were more digits than situations, one situation would occur twice,
and the digits would repeat for ever instead of ending at the top of the
number. Hence the common part has at most 3^t * 2^(t+s) digits.

Consequence: no such table has a family u v^k w that turns into
u' v^(k+1) w after a fixed number of ticks. In 2021 exactly this shape,
with two repeated blocks, gave the first unbounded orbit of Post's tag
system 00, 1101 (Kurilenko, arXiv 2105.07529).
-/

namespace SmallMachineFront
open SmallMachineSlow SmallMachineGrowth

/-- Each state writes different bits on 0 and 1. -/
def Keeps (c : Nat) : Prop := ∀ q : State, out c q 0 ≠ out c q 1

instance (c : Nat) : Decidable (Keeps c) := by unfold Keeps; infer_instance

theorem open_seven :
    ∀ c ∈ [1494, 14031, 11286, 23643, 28724, 1611, 20358], Flushes c ∧ Keeps c := by
  decide

/-! ## The next digit is forced -/

private theorem lows {a : Nat} (h : a < 2) : (a = 0 ∧ low a = 0) ∨ (a = 1 ∧ low a = 1) := by
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem feed_inj {c : Nat} (k : Keeps c) (qs : List State) {a b : Nat} (ha : a < 2)
    (hb : b < 2) (e : (feed c qs a).2 = (feed c qs b).2) : a = b := by
  induction qs generalizing a b with
  | nil => exact e
  | cons q qs ih =>
    have o : out c q (low a) = out c q (low b) :=
      ih (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) e
    rcases lows ha with ⟨rfl,la⟩ | ⟨rfl,la⟩ <;> rcases lows hb with ⟨rfl,lb⟩ | ⟨rfl,lb⟩
    · rfl
    · rw [la,lb] at o; exact absurd o (k q)
    · rw [la,lb] at o; exact absurd o.symm (k q)
    · rfl

theorem feed_length (c : Nat) (qs : List State) (b : Nat) :
    (feed c qs b).1.length = qs.length := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih => simp [feed, ih]

/-- Dropping the lowest digit of a solution leaves a solution. -/
theorem shift {c q T : Nat} (hf : Flushes c) {qs : List State}
    (h : stack c qs (T/2^q) = T) :
    stack c (feed c qs (T/2^q%2)).1 (T/2/2^q) = T/2 := by
  have s := stack_step hf qs (T/2^q)
  have f := feed_bit c qs (T/2^q%2) (Nat.mod_lt _ (by decide))
  have e : T/2/2^q = T/2^q/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [h] at s
  rw [e]; omega

/-- The q lowest digits and the states determine the whole solution. -/
theorem unique {c q : Nat} (hf : Flushes c) (k : Keeps c) (hq : 0 < q) (n : Nat) :
    ∀ (qs : List State) (S T : Nat), S < 2^n → T < 2^n →
      stack c qs (S/2^q) = S → stack c qs (T/2^q) = T → S % 2^q = T % 2^q → S = T := by
  induction n with
  | zero => intro _ S T hS hT _ _ _; simp at hS hT; omega
  | succ n ih =>
    intro qs S T hS hT eS eT e
    have s := stack_step hf qs (S/2^q)
    have t := stack_step hf qs (T/2^q)
    rw [eS] at s; rw [eT] at t
    have fS := feed_bit c qs (S/2^q%2) (Nat.mod_lt _ (by decide))
    have fT := feed_bit c qs (T/2^q%2) (Nat.mod_lt _ (by decide))
    have par : S % 2 = T % 2 := by
      have d : 2 ∣ 2^q := by
        cases q with
        | zero => omega
        | succ q => exact ⟨2^q, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      rw [← Nat.mod_mod_of_dvd S d, ← Nat.mod_mod_of_dvd T d, e]
    have bit : S/2^q%2 = T/2^q%2 :=
      feed_inj k qs (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
    have half : S/2 = T/2 := by
      apply ih (feed c qs (S/2^q%2)).1
      · rw [Nat.pow_succ] at hS; omega
      · rw [Nat.pow_succ] at hT; omega
      · exact shift hf eS
      · rw [bit]; exact shift hf eT
      · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mul_comm 2,
          Nat.mod_mul, Nat.mod_mul, e, bit]
    omega

/-! ## Counting the situations -/

private def code : List State → Nat
  | [] => 0
  | q :: w => q.val + 3 * code w

private theorem code_lt (w : List State) : code w < 3^w.length := by
  induction w with
  | nil => decide
  | cons q w ih => simp only [code, List.length_cons, Nat.pow_succ]; omega

private theorem code_inj : ∀ {v w : List State}, v.length = w.length → code v = code w → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | p :: v, q :: w, h, e => by
    simp only [code] at e
    have a : p.val = q.val := by omega
    have b : v = w := code_inj (by simpa using h) (by omega)
    rw [b, Fin.ext a]

private theorem pigeon (n : Nat) (g : Nat → Nat) (bound : ∀ i, i ≤ n → g i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  induction n generalizing g with
  | zero => have := bound 0 (by omega); omega
  | succ n ih =>
    by_cases same : ∃ i, i ≤ n ∧ g i = g (n+1)
    · obtain ⟨i,hi,e⟩ := same
      exact ⟨i,n+1,by omega,Nat.le_refl _,e⟩
    have avoid (i : Nat) (hi : i ≤ n) : g i ≠ g (n+1) := fun eq => same ⟨i,hi,eq⟩
    let sh := fun i => if g i < g (n+1) then g i else g i - 1
    have small (i : Nat) (hi : i ≤ n) : sh i < n := by
      have := avoid i hi
      have := bound i (by omega)
      have := bound (n+1) (by omega)
      unfold sh
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih sh small
    refine ⟨i,j,lt,by omega,?_⟩
    have := avoid j le
    have := avoid i (by omega)
    unfold sh at eq
    split at eq <;> split at eq <;> omega

private def states (c q T : Nat) (qs : List State) : Nat → List State
  | 0 => qs
  | i+1 => (feed c (states c q T qs i) (T/2^i/2^q%2)).1

private theorem states_length (c q T : Nat) (qs : List State) (i : Nat) :
    (states c q T qs i).length = qs.length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [states, feed_length, ih]

private theorem states_fit {c q T : Nat} (hf : Flushes c) {qs : List State}
    (h : stack c qs (T/2^q) = T) (i : Nat) :
    stack c (states c q T qs i) (T/2^i/2^q) = T/2^i := by
  induction i with
  | zero => simpa [states] using h
  | succ i ih =>
    have := shift hf ih
    rw [states, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact this

theorem height {c q T : Nat} (hf : Flushes c) (k : Keeps c) (hq : 0 < q) {qs : List State}
    (h : stack c qs (T/2^q) = T) : T < 2^(3^qs.length * 2^q) := by
  apply Nat.lt_of_not_le
  intro big
  let g := fun i => code (states c q T qs i) * 2^q + T/2^i % 2^q
  have small : ∀ i, i ≤ 3^qs.length * 2^q → g i < 3^qs.length * 2^q := by
    intro i _
    have a := code_lt (states c q T qs i)
    rw [states_length] at a
    have b : T/2^i % 2^q < 2^q := Nat.mod_lt _ (Nat.two_pow_pos q)
    calc g i < (code (states c q T qs i) + 1) * 2^q := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b _
      _ ≤ 3^qs.length * 2^q := Nat.mul_le_mul_right _ a
  obtain ⟨i,j,lt,le,eq⟩ := pigeon _ g small
  have pos : 0 < 2^q := Nat.two_pow_pos q
  have eq' : code (states c q T qs i) * 2^q + T/2^i % 2^q
      = code (states c q T qs j) * 2^q + T/2^j % 2^q := eq
  have lowEq : T/2^i % 2^q = T/2^j % 2^q := by
    have := congrArg (· % 2^q) eq'
    simpa [Nat.mul_add_mod_self_right, Nat.add_comm, Nat.add_mul_mod_self_right] using this
  have codeEq : code (states c q T qs i) = code (states c q T qs j) := by
    rw [lowEq] at eq'
    exact Nat.eq_of_mul_eq_mul_right pos (by omega)
  have st : states c q T qs i = states c q T qs j :=
    code_inj (by rw [states_length, states_length]) codeEq
  have fi := states_fit hf h i
  have fj := states_fit hf h j
  rw [st] at fi
  have big2 : T < 2^T := Nat.lt_two_pow_self
  have same := unique hf k hq T _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) big2)
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) big2) fi fj lowEq
  have posi : 0 < T/2^i := Nat.div_pos
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) big) (Nat.two_pow_pos i)
  have split : T/2^j = T/2^i/2^(j-i) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have less : T/2^i/2^(j-i) < T/2^i := Nat.div_lt_self posi
    (Nat.one_lt_two_pow (by omega))
  omega

/-! ## Rows of an orbit -/

private theorem stack_high {c : Nat} (hf : Flushes c) (d : Nat) : ∀ (qs : List State) (y : Nat),
    ∃ rs : List State, rs.length = qs.length ∧ stack c qs y / 2^d = stack c rs (y/2^d) := by
  induction d with
  | zero => intro qs y; exact ⟨qs, rfl, by simp⟩
  | succ d ih =>
    intro qs y
    obtain ⟨rs,len,e⟩ := ih (feed c qs (y%2)).1 (y/2)
    refine ⟨rs, by rw [len, feed_length], ?_⟩
    have f := feed_bit c qs (y%2) (Nat.mod_lt _ (by decide))
    have s := stack_step hf qs y
    have half : stack c qs y / 2 = stack c (feed c qs (y%2)).1 (y/2) := by omega
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, half, e,
      Nat.div_div_eq_div_mul]

private theorem start_length (c p t : Nat) : (start c p t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [start, feed_length, ih]

theorem run_high {c : Nat} (hf : Flushes c) (x t d : Nat) :
    ∃ qs : List State, qs.length = t ∧ run c x t / 2^d = stack c qs (x/2^(t+d)) := by
  have h := start_eq hf (x % 2^t) (x / 2^t) t
  rw [Nat.mod_add_div, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos t)), Nat.zero_add] at h
  obtain ⟨rs,len,e⟩ := stack_high hf d (start c (x % 2^t) t) (x/2^t)
  exact ⟨rs, by rw [len, start_length],
    by rw [h, e, Nat.div_div_eq_div_mul, ← Nat.pow_add]⟩

/-- **A repeated top is short.** If t ticks later the digits above level h
are found again, s places higher, then they number at most 3^t * 2^(t+s). -/
theorem repeated_top {c x t h s T : Nat} (hf : Flushes c) (k : Keeps c) (ht : 0 < t)
    (now : x / 2^h = T) (later : run c x t / 2^(h+s) = T) :
    T < 2^(3^t * 2^(t+s)) := by
  obtain ⟨qs,len,e⟩ := run_high hf x t (h+s)
  have cut : x / 2^(t+(h+s)) = T / 2^(t+s) := by
    rw [← now, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  rw [later, cut] at e
  have := height hf k (q := t+s) (by omega) e.symm
  rwa [len] at this

/-- A cycle of t ticks has at most 6^t digits. -/
theorem cycle_width {c x t : Nat} (hf : Flushes c) (k : Keeps c) (ht : 0 < t)
    (e : run c x t = x) : x < 2^(3^t * 2^t) := by
  have := repeated_top (h := 0) (s := 0) hf k ht (Nat.div_one x)
    (by rw [e]; exact Nat.div_one x)
  exact this

/-- The word v^k w, low digit first, where v has m digits. -/
def rep (v m w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => v + 2^m * rep v m w k

private theorem rep_big {v m w : Nat} (hm : 0 < m) (hw : 0 < w) (k : Nat) :
    2^k ≤ rep v m w k := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    have two : 2 ≤ 2^m := by
      calc 2 = 2^1 := rfl
        _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    calc 2^(k+1) = 2 * 2^k := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2^m * rep v m w k := Nat.mul_le_mul two ih
      _ ≤ v + 2^m * rep v m w k := Nat.le_add_left _ _

/-- **No growth by one block per round.** On a bit-keeping table no family
u v^k w becomes u' v^(k+1) w after a fixed number t of ticks. Here u and
u' have a and a' digits, and the word does not get shorter. -/
theorem no_block_growth {c a a' m t u u' v w : Nat} (hf : Flushes c) (keep : Keeps c)
    (hm : 0 < m) (hw : 0 < w) (ht : 0 < t) (hu : u < 2^a) (hu' : u' < 2^a') (hv : v < 2^m)
    (longer : a ≤ a' + m) :
    ¬ ∀ k, run c (u + 2^a * rep v m w k) t = u' + 2^a' * rep v m w (k+1) := by
  intro all
  let s := a' + m - a
  let N := 3^t * 2^(t+s)
  have now : (u + 2^a * rep v m w N) / 2^a = rep v m w N := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hu, Nat.zero_add]
  have later : run c (u + 2^a * rep v m w N) t / 2^(a+s) = rep v m w N := by
    rw [all N, show a + s = a' + m by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos a'), Nat.div_eq_of_lt hu', Nat.zero_add, rep,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hv, Nat.zero_add]
  exact Nat.not_lt_of_le (rep_big hm hw N) (repeated_top hf keep ht now later)

end SmallMachineFront
